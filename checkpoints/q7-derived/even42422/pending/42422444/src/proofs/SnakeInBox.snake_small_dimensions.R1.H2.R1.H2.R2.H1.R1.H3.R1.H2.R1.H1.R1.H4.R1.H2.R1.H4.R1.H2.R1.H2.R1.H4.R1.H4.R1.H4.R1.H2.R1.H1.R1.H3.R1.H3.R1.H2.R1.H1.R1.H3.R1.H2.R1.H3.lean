import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s26798 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7305649328194964455450) (lf 2113540) (lf 2113540)) (lf 11879702697) (lf 15503777959) (lf 639585921662042120)) (node (node (lf 1207006484530167812) (lf 7748515306650433257508) (lf 1207006484530167812) (lf 1207006484530167812)) (lf 12685107381) (lf 1007699) (lf 9224281838754483224584)) (node (node (lf 50031738724379) (lf 1062940779310055462) (lf 50031738724379) (lf 50031738724379)) (lf 15638012101) (lf 3457297) (lf 8560235084195285319694)) (node (node (lf 57727112241189) (lf 8781695129655400267858) (lf 57727112241189) (lf 57727112241189)) (lf 1744981) (lf 3514795) (lf 9224281845351552991252))) (node (node (node (lf 4630683653) (lf 9224119719063502241818) (lf 4630683653) (lf 4630683653)) (lf 64325255864341) (lf 9150666052578913616040) (lf 6051207670890045292552)) (node (node (lf 7600842263877932630150) (lf 8781559996377811468324) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12819292335) (lf 2056315) (lf 6124985643284297842702)) (node (node (lf 981886983952621706) (lf 909834884653596740) (lf 981886983952621706) (lf 981886983952621706)) (lf 59928551710789) (lf 3227941) (lf 7231817312605183361044)) (node (lf 128104984289417) (lf 118211661586583) (lf 3375473) (lf 6051225692985136201750))) (node (node (node (lf 13355901063) (lf 7748542322750639390746) (lf 13355901063) (lf 13355901063)) (lf 12416639127) (lf 9298240007368016167084) (lf 7305649318299359805448)) (node (node (lf 117110136316053) (lf 9224443983734231646244) (lf 117110136316053) (lf 117110136316053)) (lf 42336097181701) (lf 16980590780) (lf 693632415725469710)) (node (node (lf 855771350710796430) (lf 1126007667170377796) (lf 855771350710796430) (lf 855771350710796430)) (lf 12322920488879339913230) (lf 3457327) (lf 8781388850795878055956)) (node (lf 7315234853) (lf 137453652033738) (lf 7379481334988652527632) (lf 738672810045767702))) (node (node (node (lf 7379454313395251101828) (lf 1062934182240288794) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16711622837) (lf 1974385) (lf 7453367386077380771848)) (node (node (lf 118209782210711) (lf 9224263840848648126502) (lf 118209782210711) (lf 118209782210711)) (lf 8486466157489772093634) (lf 3350935) (lf 8560036925811680657422)) (node (node (lf 1026919682631073957) (lf 9224444002425929318470) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1679561) (lf 3227975) (lf 8707745989688981749780)) (node (lf 97318524477583) (lf 15906709733) (lf 9298086841542593069086) (lf 9224263832052555104278)))) (node (node (node (node (lf 1138823) (lf 8707601877799440515098) (lf 1138823) (lf 1138823)) (lf 11879686289) (lf 1621357445551554600) (lf 6051198663690790535176)) (node (node (lf 43433863553039) (lf 882795694703280164) (lf 43433863553039) (lf 43433863553039)) (lf 12685058221) (lf 8389566517) (lf 945830696323792904)) (node (node (lf 1270064576834289691) (lf 1125991174495961126) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1044945627757707400) (lf 3277077) (lf 9224317870850037137422)) (node (node (lf 57727112241161) (lf 1062964968565866578) (lf 57727112241161) (lf 57727112241161)) (lf 64327403610181) (lf 3228009) (lf 945837293393559572))) (node (node (node (lf 13221568645) (lf 8560172040397571784730) (lf 13221568645) (lf 13221568645)) (lf 11363716799950966136868) (lf 16846282987) (lf 6125012661583527231496)) (node (node (lf 1187857) (lf 8707809048879858073636) (lf 1187857) (lf 1187857)) (lf 1564861) (lf 8523833403) (lf 8781316789903305113614)) (node (node (lf 51129237069845) (lf 8781596042767016542276) (lf 51129237069845) (lf 51129237069845)) (lf 13758980293) (lf 3162407) (lf 8559982885914686996500)) (node (lf 8560118005452542083208) (lf 1794139) (lf 3252619) (lf 8707556839604143472662))) (node (node (node (lf 40133315338245) (lf 909811794909413402) (lf 40133315338245) (lf 40133315338245)) (lf 12282290327) (lf 9298240007367613317292) (lf 8707601867903835865096)) (node (node (lf 810733705035423876) (lf 7748515307749944885286) (lf 810733705035423876) (lf 810733705035423876)) (lf 1459212463857246212) (lf 1056893) (lf 7305649321597894688782)) (node (node (lf 104464276177038) (lf 9224281872839343685702) (lf 104464276177038) (lf 104464276177038)) (lf 16040714439) (lf 3506491) (lf 7305658332095684329492)) (node (lf 129754184655012) (lf 6241869901) (lf 6420223625954293252120) (lf 7453232285785140805654))) (node (node (node (lf 10403045515) (lf 1125984577426194458) (lf 10403045515) (lf 10403045515)) (lf 1531963) (lf 132507192107241) (lf 8781532959386884407304)) (node (node (lf 963870386017198214) (lf 8781559997477323096102) (lf 963870386017198214) (lf 963870386017198214)) (lf 1646665) (lf 3547567) (lf 9224119712466432475150)) (node (node (lf 1368103) (lf 8781596046065551425610) (lf 1368103) (lf 1368103)) (lf 1646737) (lf 3162443) (lf 7453376399873705295892)) (node (lf 131404458745999) (lf 15906676901) (lf 945837291111456788) (lf 945838392905187350)))) (node (node (node (node (lf 73733) (lf 7231871359099246788634) (lf 73733) (lf 73733)) (lf 16174686353) (lf 136904835899593) (lf 7453151213295266594824)) (node (node (lf 1216014783430656015) (lf 8560181053094384680996) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 16980091053) (lf 16644882646) (lf 1044909888126124040)) (node (node (lf 120407060603019) (lf 8707755023276515573828) (lf 120407060603019) (lf 120407060603019)) (lf 181425459019851) (lf 3244315) (lf 1062927585170522126)) (node (node (lf 97318121824393) (lf 1126015363751772242) (lf 97318121824393) (lf 97318121824393)) (lf 14295908500) (lf 3244397) (lf 1044916485195890708))) (node (node (node (lf 9597689991) (lf 9224254827052323602458) (lf 9597689991) (lf 9597689991)) (lf 12685058197) (lf 1941613) (lf 7748326140072920563720)) (node (node (lf 9731956873) (lf 8707908128071660404772) (lf 9731956873) (lf 9731956873)) (lf 1548465) (lf 138555311341754) (lf 6051225688587089690638)) (node (node (lf 103364630364308) (lf 8781695121958818873412) (lf 103364630364308) (lf 103364630364308)) (lf 129756131049668) (lf 3309863) (lf 9224065672569438814228)) (node (lf 19998818348) (lf 50033349713947) (lf 3473789) (lf 6125057705276382412822))) (node (node (node (lf 40134926016521) (lf 8781596019677272358938) (lf 40134926016521) (lf 40134926016521)) (lf 3825639465) (lf 1648379043718479918) (lf 7231871349203642138632)) (node (node (lf 1237015) (lf 882796794214907942) (lf 1237015) (lf 1237015)) (lf 8412670170696942895236) (lf 3219847) (lf 8707601871202370748430)) (node (node (lf 1351717) (lf 9224317901636362715206) (lf 1351717) (lf 1351717)) (lf 113813078204559) (lf 3522881) (lf 8707610881700160389140)) (node (lf 3288719399) (lf 8523603999) (lf 7527172385566955733016) (lf 9224119716864478986262))) (node (node (node (lf 1946296325) (lf 7748380198661611896868) (lf 1946296325) (lf 1946296325)) (lf 16845873339) (lf 132507192074417) (lf 7748524298456525225992)) (node (node (lf 48929945346069) (lf 8707809049979369701414) (lf 48929945346069) (lf 48929945346069)) (lf 57729259970569) (lf 3326217) (lf 8781532962685419290638)) (node (node (lf 100617059377319) (lf 1044946172009840714) (lf 100617059377319) (lf 100617059377319)) (lf 6107603027) (lf 3293515) (lf 8781541973183208931348)) (node (lf 1071961176731410574) (lf 1908967) (lf 1071946878649925665) (lf 1044917584707518486)))) (node (node (node (node (lf 172037) (lf 8560036932408750424090) (lf 172037) (lf 172037)) (lf 1491124) (lf 9150666052579048063144) (lf 8781316786604770230280)) (node (node (lf 113810124955787) (lf 9224263839749136498724) (lf 113810124955787) (lf 113810124955787)) (lf 8523341855) (lf 15436791990) (lf 1071931485890396168)) (node (node (lf 837756402579759242) (lf 7748542345840383574084) (lf 837756402579759242) (lf 837756402579759242)) (lf 8634004080183119200394) (lf 3490077) (lf 5682272796012252938260)) (node (node (lf 128104984289445) (lf 1071986461471785068) (lf 128104984289445) (lf 128104984289445)) (lf 48934106587207) (lf 3244399) (lf 9224434967738883866644))) (node (node (node (lf 10134610055) (lf 8707755000186771390490) (lf 10134610055) (lf 10134610055)) (lf 12416639143) (lf 1639371844329504812) (lf 693629117190586376)) (node (node (lf 10182836931263069331460) (lf 8781713118765142343716) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1630403) (lf 68727732084845) (lf 7453178238191565750286)) (node (node (lf 1302559) (lf 1062957271984472132) (lf 1302559) (lf 1302559)) (lf 43435743043599) (lf 3244331) (lf 7453223277486374420500)) (node (lf 368677) (lf 138003407855819) (lf 6420151563962208682000) (lf 7748371183765775745046))) (node (node (node (lf 9740205152083657170948) (lf 8781695098869074690074) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12416639129) (lf 8855513644349823500462) (lf 8707610875103090622472)) (node (node (lf 118208171548823) (lf 8560181054193896308774) (lf 118208171548823) (lf 118208171548823)) (lf 1468220762757857351) (lf 3285391) (lf 7231871352502177021966)) (node (node (lf 1315079681447600132) (lf 8781713137456840015942) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 1695949) (lf 3293509) (lf 7305793440084505690132)) (node (lf 7449600047) (lf 1876163) (lf 7600842271570151194654) (lf 882787998121885718))) (node (node (node (lf 5167751173) (lf 747687705881919524) (lf 5167751173) (lf 5167751173)) (lf 1126004373065261210) (lf 16175145137) (lf 7748542312855034740744)) (node (node (lf 101165338640532) (lf 8707908129171172032550) (lf 101165338640532) (lf 101165338640532)) (lf 110514274869385) (lf 3326221) (lf 891790799330131982)) (node (node (lf 1035927981128999046) (lf 1071967769774112842) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 981902380739748034) (lf 3227987) (lf 8560199058696801173524)) (node (lf 3288719377) (lf 16040911047) (lf 6124958618387998687240) (lf 1071939182471790614))))) (node (node (node (node (node (lf 1106053) (lf 7453223280784909303834) (lf 1106053) (lf 1106053)) (lf 11879702673) (lf 1908841) (lf 9224011622776840503304)) (node (node (lf 1171471) (lf 8560172045895129923620) (lf 1171471) (lf 1171471)) (lf 12685107373) (lf 8389599349) (lf 8560235080896750436360)) (node (node (lf 1270046982769180699) (lf 9224434977634488516646) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 13490495625) (lf 3490065) (lf 8707809036785230168078)) (node (node (lf 57727649128487) (lf 1044950570056351826) (lf 57727649128487) (lf 57727649128487)) (lf 64327135158341) (lf 3539297) (lf 8560235087493820203028))) (node (node (node (lf 4630814725) (lf 7305793443383040573466) (lf 4630814725) (lf 4630814725)) (lf 64325524299813) (lf 16040960235) (lf 7231799291609604079624)) (node (node (lf 7600842271574581174410) (lf 909817292467552292) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12819292319) (lf 8389615675) (lf 7231790287708884205582)) (node (node (lf 1286173) (lf 9224281871739832057924) (lf 1286173) (lf 1286173)) (lf 5167996997) (lf 3260709) (lf 7305604288900155785236)) (node (lf 6789194545579406164104) (lf 14430134423) (lf 3457393) (lf 7231817313704694988822))) (node (node (node (lf 13356032135) (lf 8560199061995336056858) (lf 13356032135) (lf 13356032135)) (lf 12819292327) (lf 8855504637150434525356) (lf 7453223270889304653832)) (node (node (lf 99516339626117) (lf 1125990074984333348) (lf 99516339626117) (lf 99516339626117)) (lf 1459212463857270853) (lf 16980476092) (lf 9224065669270903930894)) (node (node (lf 87421510402190) (lf 8560199086184591867974) (lf 87421510402190) (lf 87421510402190)) (lf 13893198023) (lf 3391797) (lf 738671710534139924)) (node (lf 130304007577765) (lf 120410617757850) (lf 7527055287578597376016) (lf 9224110709665224228886))) (node (node (node (lf 7379454317793297612932) (lf 9224434971037418749978) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12416524441) (lf 62129856946281) (lf 7748515291257270468616)) (node (node (lf 819742003801809030) (lf 7748542329347709157414) (lf 819742003801809030) (lf 819742003801809030)) (lf 8486430125394151096454) (lf 3416479) (lf 8707610878401625505806)) (node (node (lf 1026915284316102788) (lf 1126008766682005574) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1974477) (lf 3293511) (lf 8781532965983954173972)) (node (lf 131403519221927) (lf 15638241477) (lf 7379481348182792060968) (lf 909809595886157846)))) (node (node (node (node (lf 1597575) (lf 8781388854094412939290) (lf 1597575) (lf 1597575)) (lf 16174686381) (lf 1621361843598065704) (lf 6124985639985762959368)) (node (node (lf 43433863667727) (lf 9224254832549881741348) (lf 43433863667727) (lf 43433863667727)) (lf 12685058205) (lf 7852433461) (lf 9224317867551502254088)) (node (node (lf 87421711769739) (lf 7453376426261984362564) (lf 87421711769739) (lf 87421711769739)) (lf 1663051) (lf 3326229) (lf 8707908115977032499214)) (node (node (lf 57727112224777) (lf 9224435001823744327762) (lf 57727112224777) (lf 57727112224777)) (lf 64327672045637) (lf 3309929) (lf 9224317874148572020756))) (node (node (node (lf 11074183301) (lf 8707745992987516633114) (lf 11074183301) (lf 11074183301)) (lf 12416622757) (lf 16040943819) (lf 7231817306008113594376)) (node (node (lf 1140973577) (lf 8781596025174830497828) (lf 1140973577) (lf 1140973577)) (lf 1564857) (lf 8255135803) (lf 666610817961197582)) (node (node (lf 4093878293) (lf 945863681672626244) (lf 4093878293) (lf 4093878293)) (lf 15906480331) (lf 3211559) (lf 8707556838504631844884)) (node (lf 8560118009301034123400) (lf 51133398212635) (lf 3187075) (lf 8781343815899115896854))) (node (node (node (lf 40134925950981) (lf 9224281848650087874586) (lf 40134925950981) (lf 40134925950981)) (lf 1499303) (lf 1957999) (lf 8781388844198808289288)) (node (node (lf 954848893111279748) (lf 8560172046994641551398) (lf 954848893111279748) (lf 954848893111279748)) (lf 8412670172896167502018) (lf 1056881) (lf 7453223274187839537166)) (node (node (lf 270367) (lf 8707809067571555745862) (lf 270367) (lf 270367)) (lf 13893165199) (lf 3350935) (lf 7453232284685629177876)) (node (lf 129754989985965) (lf 8389369941) (lf 6641584554839210524696) (lf 7748380190965030502422))) (node (node (node (lf 13624270987) (lf 7231871364596804927524) (lf 13624270987) (lf 13624270987)) (lf 8254873627) (lf 16175194349) (lf 882780301540491272)) (node (node (lf 963870386419851398) (lf 909818391979180070) (lf 963870386419851398) (lf 963870386419851398)) (lf 57729259987013) (lf 3178761) (lf 7453367389375915655182)) (node (node (lf 161631296618535) (lf 945866980207509578) (lf 161631296618535) (lf 161631296618535)) (lf 1974417) (lf 3195211) (lf 7748524305053594992660)) (node (lf 855780697969049742) (lf 15369543845) (lf 945837294265974804) (lf 9224317875248083648534)))) (node (node (node (node (lf 1409359877) (lf 7305658335394219212826) (lf 1409359877) (lf 1409359877)) (lf 8855234388183685070992) (lf 136904835899561) (lf 7748299118475156291592)) (node (node (lf 1216014783430770703) (lf 8707755005684329529380) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 16980091037) (lf 16644882614) (lf 9224416946743304585224)) (node (node (lf 120409073885339) (lf 8781541999571487998020) (lf 120409073885339) (lf 120409073885339)) (lf 120410282221707) (lf 3277083) (lf 9224434964440348983310)) (node (node (lf 128104984289447) (lf 1062977063193772136) (lf 128104984289447) (lf 128104984289447)) (lf 117112082825364) (lf 3309933) (lf 9224416953340374351892))) (node (node (node (lf 10134560903) (lf 7453376403172240179226) (lf 10134560903) (lf 10134560903)) (lf 12148056213) (lf 68727060930637) (lf 8559982879317617229832)) (node (node (lf 11879456911) (lf 8781695104366632828964) (lf 11879456911) (lf 11879456911)) (lf 1515697) (lf 138555311210682) (lf 6125012664882062114830)) (node (node (lf 10537353364) (lf 1044942873474957380) (lf 10537353364) (lf 10537353364)) (lf 1695823) (lf 3326247) (lf 6125057704176870785044)) (node (lf 19998916652) (lf 67626072694811) (lf 3359103) (lf 7231862349700968775702))) (node (node (node (lf 40134926082057) (lf 945840591928442906) (lf 40134926082057) (lf 40134926082057)) (lf 3825639449) (lf 1648386740299874350) (lf 7305658325498614562824)) (node (node (lf 1252030385236410391) (lf 9224254833649393369126) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 8412670172895966150788) (lf 3227907) (lf 8781388847497343172622)) (node (node (lf 1315079681447624741) (lf 8707908146763358076998) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 131405532717199) (lf 3178821) (lf 8781397857995132813332)) (node (lf 4228243495) (lf 12987084340327049003040) (lf 8855211860285916020764) (lf 7305793441184017317910))) (node (node (node (lf 3020038149) (lf 8560036937906308562980) (lf 3020038149) (lf 3020038149)) (lf 12819325083) (lf 16175194289) (lf 8707754990291166740488)) (node (node (lf 31337759285257) (lf 8781596026274342125606) (lf 31337759285257) (lf 31337759285257)) (lf 12101532535098123517960) (lf 3178765) (lf 882783600075374606)) (node (node (lf 819750800968704134) (lf 9224416983027188301898) (lf 819750800968704134) (lf 819750800968704134)) (lf 6107619411) (lf 3342667) (lf 891794097865015316)) (node (lf 1071961176664227982) (lf 15638257863) (lf 1071946879925600292) (lf 9224416954439885979670)))) (node (node (node (node (lf 303109) (lf 8707610884998695272474) (lf 303109) (lf 303109)) (lf 1523892) (lf 8855486620552901755048) (lf 666607519426314248)) (node (node (lf 113810124955783) (lf 7748542328248197529636) (lf 113810124955783) (lf 113810124955783)) (lf 12819325111) (lf 2039929) (lf 9224443968341068857352)) (node (node (lf 981871590655615114) (lf 8560199085085080240196) (lf 981871590655615114) (lf 981871590655615114)) (lf 8634058123378647646346) (lf 3408159) (lf 6124994653782087483412)) (node (node (lf 101716168319113) (lf 1126029657402933356) (lf 101716168319113) (lf 101716168319113)) (lf 48934106488855) (lf 3285391) (lf 1071938082960162836))) (node (node (node (lf 11208351879) (lf 8781541976481743814682) (lf 11208351879) (lf 11208351879)) (lf 12416639127) (lf 1639378441399271468) (lf 9224065665972369047560)) (node (node (lf 10182981046451145187332) (lf 1062939679798427684) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1663171) (lf 68727329366077) (lf 7748326143371455447054)) (node (node (lf 17044242358287) (lf 9224434994127162933316) (lf 17044242358287) (lf 17044242358287)) (lf 61028197556239) (lf 3260715) (lf 7748371182666264117268)) (node (lf 7315234853) (lf 120410684874907) (lf 7600743184681767469072) (lf 8560027923010472411158))) (node (node (node (lf 92919001391241) (lf 1044919783730774042) (lf 92919001391241) (lf 92919001391241)) (lf 16711622839) (lf 1080995317913600174) (lf 747672312719130632)) (node (node (lf 118209782161559) (lf 8707755006783841157158) (lf 118209782161559) (lf 118209782161559)) (lf 179225630408775) (lf 3293443) (lf 7305658328797149446158)) (node (node (lf 99517145063557) (lf 1062958371496099910) (lf 99517145063557) (lf 99517145063557)) (lf 1695945) (lf 3342661) (lf 7453367392674450538516)) (node (lf 7449468943) (lf 1925351) (lf 7822203200455068467230) (lf 9224254824853300346902))) (node (node (node (lf 5167751197) (lf 9224119724561060380708) (lf 5167751197) (lf 5167751197)) (lf 4094124061) (lf 1085498367919587504) (lf 8560199052099731406856)) (node (node (lf 101165338640520) (lf 1044926380800540710) (lf 101165338640520) (lf 101165338640520)) (lf 15638012103) (lf 3211535) (lf 9224263827654508593166)) (node (node (lf 1035927981531652230) (lf 9224444004624952574026) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 117661972979906) (lf 3359067) (lf 8707773011286746021908)) (node (lf 7583703087) (lf 16040911015) (lf 7231763262812585050120) (lf 1125982378402938902))))) (node (node (node (node (node (lf 1138821) (lf 7748371185964799000602) (lf 1138821) (lf 1138821)) (lf 16174686383) (lf 62129453998121) (lf 5534689829625983565832)) (node (node (lf 25840603766799) (lf 8707745998485074772004) (lf 25840603766799) (lf 25840603766799)) (lf 12685107357) (lf 8121131061) (lf 8707809033486695284744)) (node (node (lf 1270064574955225115) (lf 1071947978564812838) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 128106595131529) (lf 3178773) (lf 8781596013080202592270)) (node (node (lf 31338833174537) (lf 9224416987425234813010) (lf 31338833174537) (lf 31338833174537)) (lf 46734814781461) (lf 3178857) (lf 8707809040083765051412))) (node (node (node (lf 10000343173) (lf 7453367395972985421850) (lf 10000343173) (lf 10000343173)) (lf 64325524299797) (lf 16846266603) (lf 8781325793804024987656)) (node (node (lf 7600842271574581174406) (lf 9224281854147646013476) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12819226783) (lf 68727731871803) (lf 7453151216593801478158)) (node (node (lf 1946378261) (lf 8560235113882099269700) (lf 1946378261) (lf 1946378261)) (lf 7315497035) (lf 3309861) (lf 7453178241490100633620)) (node (lf 8560118009301034123428) (lf 14430036119) (lf 3482023) (lf 7305604289999667413014))) (node (node (node (lf 7305658333200028598407) (lf 8707773014585280905242) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819292311) (lf 9298240007368015970476) (lf 7748371176069194350600)) (node (node (lf 117108525670533) (lf 7305793449980110340134) (lf 117108525670533) (lf 117108525670533)) (lf 1459208065542299652) (lf 14093889002893577273406) (lf 6125057700878335901710)) (node (node (lf 104464276209814) (lf 8781560015069509140550) (lf 104464276209814) (lf 104464276209814)) (lf 16040714443) (lf 3359035) (lf 9224110708565712601108)) (node (lf 130304812884133) (lf 137453652033690) (lf 6420178589958019465240) (lf 7231871356900223533078))) (node (node (node (lf 7379454317793767399558) (lf 1071941381495046170) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16711622825) (lf 62129856946225) (lf 8560172030501967134728)) (node (node (lf 963857191877664902) (lf 8560199068592405823526) (lf 963857191877664902) (lf 963857191877664902)) (lf 8486466154191170060422) (lf 3482023) (lf 8781397854696597929998)) (node (node (lf 1026919682362613892) (lf 8560235117180634153034) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1679505) (lf 3342663) (lf 882786898610257940)) (node (lf 131403519221903) (lf 15638241445) (lf 9150512897748741242926) (lf 9224281846451064619030)))) (node (node (node (node (lf 106661890015364) (lf 738675009069023258) (lf 106661890015364) (lf 106661890015364)) (lf 11879653521) (lf 136905372803301) (lf 7231790284410349322248)) (node (node (lf 1215997190170869775) (lf 7453376408669798318116) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 16980091061) (lf 16711868599) (lf 8707908112678497615880)) (node (node (lf 120407194837147) (lf 7748524331441874059332) (lf 120407194837147) (lf 120407194837147)) (lf 181424653697099) (lf 3211543) (lf 1044913186661007374)) (node (node (lf 92919941079177) (lf 1071972167820623954) (lf 92919941079177) (lf 92919941079177)) (lf 64327135043605) (lf 3342697) (lf 8707908119275567382548))) (node (node (node (lf 13221666949) (lf 8781532969282489057306) (lf 13221666949) (lf 13221666949)) (lf 12416622741) (lf 16846250187) (lf 7305604282303086018568)) (node (node (lf 10035244966473436872712) (lf 945846089486581796) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 1564849) (lf 138004481663163) (lf 9224038647673139658766)) (node (node (lf 85837127663781805736280084) (lf 9224317900536851087428) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 130305886871749) (lf 3227943) (lf 8781343814799604269076)) (node (lf 8560118009301034107016) (lf 67626341195803) (lf 3219847) (lf 693636813771980822))) (node (node (node (lf 22541666230281) (lf 8560235090792355086362) (lf 22541666230281) (lf 22541666230281)) (lf 1499287) (lf 62129856700463) (lf 738665113464373256)) (node (node (lf 954862087250813060) (lf 8707745999584586399782) (lf 954862087250813060) (lf 954862087250813060)) (lf 7822338331541218279556) (lf 3162371) (lf 7748371179367729233934)) (node (node (lf 270365) (lf 8781596043866528170054) (lf 270365) (lf 270365)) (lf 16040714383) (lf 3375425) (lf 7748380189865518874644)) (node (lf 129754989961380) (lf 8389369885) (lf 7379481339386699038744) (lf 8707610882799672016918))) (node (node (node (lf 13624369291) (lf 7305658340891777351716) (lf 13624369291) (lf 13624369291)) (lf 11585104751533025091610) (lf 132507192107185) (lf 9224254817156718952456)) (node (node (lf 1253401) (lf 9224281855247157641254) (lf 1253401) (lf 1253401)) (lf 40136939708425) (lf 3211529) (lf 7748515294555805351950)) (node (node (lf 161631833489447) (lf 9224317903835385970762) (lf 161631833489447) (lf 161631833489447)) (lf 1728595) (lf 3244363) (lf 8560181044298291658772)) (node (lf 1071961176731410598) (lf 1062977070777794724) (lf 945840589646340122) (lf 8707908120375079010326)))) (node (node (node (node (lf 2483101701) (lf 7453232287984164061210) (lf 2483101701) (lf 2483101701)) (lf 12550856885) (lf 136905372803241) (lf 8559955857719852957704)) (node (node (lf 87420906365067) (lf 8781541981979301953572) (lf 87420906365067) (lf 87420906365067)) (lf 4228341807) (lf 16644751542) (lf 1062924286635638792)) (node (node (lf 102815008776331) (lf 891820486144081988) (lf 102815008776331) (lf 102815008776331)) (lf 8634058124478226456770) (lf 3293467) (lf 1071934784425279502)) (node (node (lf 128104447402121) (lf 1071984262448529512) (lf 128104447402121) (lf 128104447402121)) (lf 14295793812) (lf 3342701) (lf 8781713109969049321492))) (node (node (node (lf 11208302727) (lf 7748524308352129875994) (lf 11208302727) (lf 11208302727)) (lf 846777897163456660) (lf 62129722466349) (lf 8707556831907562078216)) (node (node (lf 11879456905) (lf 1044925281288912932) (lf 11879456905) (lf 11879456905)) (lf 104466222612656) (lf 1135045110511911098) (lf 7231817309306648477710)) (node (node (lf 12617752730) (lf 9224416979728653418564) (lf 12617752730) (lf 12617752730)) (lf 52232104534087) (lf 3162411) (lf 7231862348601457147924)) (node (lf 19998916654) (lf 67626072629275) (lf 3383707) (lf 7305649325995941199894))) (node (node (node (lf 9740205143287027277828) (lf 9224317877447106904090) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 12416639157) (lf 1080995317913796814) (lf 7453232278088559411208)) (node (node (lf 1252047979033067543) (lf 7453376409769309945894) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1630279) (lf 3252619) (lf 738668411999256590)) (node (node (lf 1315075283132653572) (lf 1044943972986585158) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 131405532684431) (lf 3195205) (lf 747678909788897300)) (node (lf 3154436111) (lf 1892581) (lf 9297933718055750565916) (lf 8560172038198548529174))) (node (node (node (lf 5167521797) (lf 8707610890496253411364) (lf 5167521797) (lf 5167521797)) (lf 16845889723) (lf 132507057856689) (lf 891787500795248648)) (node (node (lf 84122774184073) (lf 945847188998209574) (lf 84122774184073) (lf 84122774184073)) (lf 13490512069) (lf 3244301) (lf 9224254820455253835790)) (node (node (lf 1035927981531660455) (lf 1062960570519355466) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1522266157846528083) (lf 3359055) (lf 9224263830953043476500)) (node (lf 1450033) (lf 15638257831) (lf 5682236760618164142088) (lf 1062931983217033238)))) (node (node (node (node (lf 565253) (lf 8781397861293667696666) (lf 565253) (lf 565253)) (lf 1523894) (lf 9150634525732254580904) (lf 9224038644374604775432)) (node (node (lf 6420178585566483398790) (lf 8560199067492894195748) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12819325103) (lf 16712016057) (lf 1125974681821544456)) (node (node (lf 981886983952629915) (lf 8707773037675025088580) (lf 981886983952629915) (lf 981886983952629915)) (lf 8634058124478159274122) (lf 3178789) (lf 6051225691885624573972)) (node (node (lf 128105521160357) (lf 1126030756914561134) (lf 128105521160357) (lf 128105521160357)) (lf 47834326425623) (lf 3309935) (lf 9224443974938138624020))) (node (node (node (lf 13355835527) (lf 891797396399898650) (lf 13355835527) (lf 13355835527)) (lf 1515703) (lf 132507057627309) (lf 6125057697579801018376)) (node (node (lf 10182981059645284720644) (lf 9224434976534976888868) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1728707) (lf 114852675792889672658288700) (lf 8707556835206096961550)) (node (node (lf 86441664369572614550765582) (lf 1071964471239229508) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 61029271330887) (lf 3309867) (lf 8560027921910960783380)) (node (lf 499757) (lf 138003407855771) (lf 6420223621556246741008) (lf 8707601875600417259542))) (node (node (node (lf 6198790635083801870468) (lf 9224416956638909235226) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12416622761) (lf 1080995317645164718) (lf 9224119709167897591816)) (node (node (lf 100615985488007) (lf 8781541983078813581350) (lf 100615985488007) (lf 100615985488007)) (lf 179226167279687) (lf 3318163) (lf 7453232281387094294542)) (node (node (lf 99517413499013) (lf 9224434995226674561094) (lf 99517413499013) (lf 99517413499013)) (lf 1974479) (lf 3162439) (lf 7748515297854340235284)) (node (lf 61026049777679) (lf 1925315) (lf 7600869293167915466782) (lf 7453376400973216923670))) (node (node (node (lf 1206988891270283268) (lf 7305793448880598712356) (lf 1206988891270283268) (lf 1206988891270283268)) (lf 8389107771) (lf 1007733) (lf 8781559980984648679432)) (node (node (lf 101165338624136) (lf 9224416963235979001894) (lf 101165338624136) (lf 101165338624136)) (lf 13490512009) (lf 3244303) (lf 909805197839646734)) (node (node (lf 1384489) (lf 1126010965705261130) (lf 1384489) (lf 1384489)) (lf 119860996235458) (lf 3318163) (lf 8781559987581718446100)) (node (lf 7583703057) (lf 1892551) (lf 7305550239107557474312) (lf 6125057707475405668378))))) (node (node (node (node (node (lf 1597573) (lf 8560027925209495666714) (lf 1597573) (lf 1597573)) (lf 11879686313) (lf 1621361844068098120) (lf 5682263782215928414216)) (node (node (lf 43432789811215) (lf 8781532974780047196196) (lf 43432789811215) (lf 43432789811215)) (lf 16980091067) (lf 8389566549) (lf 8781596009781667708936)) (node (node (lf 1270064576834273307) (lf 9224443984833743274022) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 15638012041) (lf 3227925) (lf 945833994858676238)) (node (node (lf 57728185999399) (lf 8781713144053909782610) (lf 57728185999399) (lf 57728185999399)) (lf 64327135158293) (lf 3211625) (lf 8781596016378737475604))) (node (node (node (lf 11074084997) (lf 7748515301152875118618) (lf 11074084997) (lf 11074084997)) (lf 64324987297813) (lf 15906726091) (lf 6051225685288554807304)) (node (node (lf 7600842271574514024582) (lf 8560235096289913225252) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 96718788214909369626001440) (lf 8523833435) (lf 8559955861018387841038)) (node (node (lf 33537051025429) (lf 8707809066472044118084) (lf 33537051025429) (lf 33537051025429)) (lf 7315497029) (lf 3326245) (lf 7748326146669990330388)) (node (lf 8560081976655523119240) (lf 118211594469526) (lf 3506545) (lf 7453178242589612261398))) (node (node (node (lf 1122313) (lf 8781559990880253329434) (lf 1122313) (lf 1122313)) (lf 1564855) (lf 9298226494919463764140) (lf 8560027915313891016712)) (node (node (lf 117110136348821) (lf 7453367402570055188518) (lf 117110136348821) (lf 117110136348821)) (lf 1459212463588810756) (lf 1056895) (lf 7231862345302922264590)) (node (node (lf 104464276209806) (lf 909835984165224518) (lf 104464276209806) (lf 104464276209806)) (lf 13893197967) (lf 3473723) (lf 7231871355800711905300)) (node (lf 103365905588388) (lf 137453651968154) (lf 7600770210677578252312) (lf 7305658333195195957270))) (node (node (node (lf 7379454317793767399556) (lf 9224443978236673507354) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 16711622809) (lf 13577380161132323209264) (lf 8707745983091911983112)) (node (node (lf 963870386419859607) (lf 8707773021182350671910) (lf 963870386419859607) (lf 963870386419859607)) (lf 8486466157489704943750) (lf 3514795) (lf 747675611254013966)) (node (node (lf 1026919682631049348) (lf 8707809069770579001418) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1974473) (lf 3375433) (lf 9224254823753788719124)) (node (lf 131404458746023) (lf 15906676933) (lf 9298086850338686091310) (lf 8781596017478249103382)))) (node (node (node (node (lf 1089541) (lf 9224110711864247484442) (lf 1089541) (lf 1089541)) (lf 16174686377) (lf 132506789388489) (lf 7305577260705321746440)) (node (node (lf 1216014782356914191) (lf 7748524313849688014884) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 12684992669) (lf 15503909047) (lf 8781695088973470040072)) (node (node (lf 102814874558603) (lf 8560181070686570725444) (lf 102814874558603) (lf 102814874558603)) (lf 181425459003467) (lf 3277079) (lf 9224416950041839468558)) (node (node (lf 128104447402149) (lf 9224444009022999085138) (lf 128104447402149) (lf 128104447402149)) (lf 117112149942421) (lf 3178861) (lf 8781695095570539806740))) (node (node (node (lf 13221798021) (lf 882790197145141274) (lf 13221798021) (lf 13221798021)) (lf 12685058213) (lf 1126030764565946570) (lf 7453178234893030866952)) (node (node (lf 97316511015049) (lf 9224317882944665042980) (lf 97316511015049) (lf 97316511015049)) (lf 1548473) (lf 138555311341786) (lf 6051207674188580175886)) (node (node (lf 103914386186389) (lf 8707908145663846449220) (lf 103914386186389) (lf 103914386186389)) (lf 15906480325) (lf 3260711) (lf 693635714260353044)) (node (lf 163831125229612) (lf 67626072694859) (lf 3375485) (lf 9224065673668950442006))) (node (node (node (lf 40133852274697) (lf 8707809043382299934746) (lf 40133852274697) (lf 40133852274697)) (lf 12282290327) (lf 1648386740367253550) (lf 9224110701968642834440)) (node (node (lf 954862087519248516) (lf 8781532975879558823974) (lf 954862087519248516) (lf 954862087519248516)) (lf 8412634141899923931268) (lf 3195139) (lf 8560027918612425900046)) (node (node (lf 270353) (lf 945864781184254022) (lf 270353) (lf 270353)) (lf 131405532717255) (lf 3473729) (lf 8560036929110215540756)) (node (lf 1433647) (lf 6376087631) (lf 7600842268271616311320) (lf 747680009300525078))) (node (node (node (lf 111061010333835) (lf 7453232293481722200100) (lf 111061010333835) (lf 111061010333835)) (lf 12685107355) (lf 16175194345) (lf 7453376393276635529224)) (node (node (lf 13745439023113) (lf 8560235097389424853030) (lf 13745439023113) (lf 13745439023113)) (lf 57729259986953) (lf 3293449) (lf 8707745986390446866446)) (node (node (lf 161631833538599) (lf 8707908148962381332554) (lf 161631833538599) (lf 161631833538599)) (lf 5839167571) (lf 3260747) (lf 8707754996888236507156)) (node (lf 1071953480082833550) (lf 16040927463) (lf 945840592800858138) (lf 8781695096670051434518)))) (node (node (node (node (lf 4630585349) (lf 7748380193164053757978) (lf 4630585349) (lf 4630585349)) (lf 12483739828) (lf 9150666052579048063176) (lf 8707529810309797806088)) (node (node (lf 96217938927759) (lf 891802893958037540) (lf 96217938927759) (lf 96217938927759)) (lf 8523341879) (lf 136354878636214) (lf 9224434961141814099976)) (node (node (lf 120409073901723) (lf 9224263857341322543172) (lf 120409073901723) (lf 120409073901723)) (lf 8043708269824413548682) (lf 3326235) (lf 1125977980356427790)) (node (node (lf 97318121808009) (lf 1126027458379677800) (lf 97318121808009) (lf 97318121808009)) (lf 1761367) (lf 3211631) (lf 1062930883705405460))) (node (node (node (lf 13355786375) (lf 8560181047596826542106) (lf 13355786375) (lf 13355786375)) (lf 1499191) (lf 1639378441600868396) (lf 8781343808202534502408)) (node (node (lf 1220629) (lf 9224416962136467374116) (lf 1220629) (lf 1220629)) (lf 1614019) (lf 138004414546106) (lf 7305604285601620901902)) (node (node (lf 12617752724) (lf 8781713136357328388164) (lf 12617752724) (lf 12617752724)) (lf 61028197556295) (lf 3195179) (lf 7305649324896429572116)) (node (lf 1417261) (lf 104576584825608357357961242) (lf 5829855753602429288464) (lf 7453223278585886048278))) (node (node (node (lf 9740205152083120300036) (lf 8707908122574102265882) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 12416639145) (lf 1080995317913796782) (lf 7748380183268449107976)) (node (node (lf 1252047979033116695) (lf 7748524314949199642662) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1468220762757857351) (lf 3260675) (lf 9224110705267177717774)) (node (node (lf 1315079681179164676) (lf 9224416980828165046342) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 1071970524325265550) (lf 3227973) (lf 9224119715764967358484)) (node (lf 7449468967) (lf 1925349) (lf 7822320292945868685340) (lf 8781532967083465801750))) (node (node (node (lf 5167620101) (lf 8781397866791225835556) (lf 5167620101) (lf 5167620101)) (lf 16845856923) (lf 16175177905) (lf 9224263824355973709832)) (node (node (lf 84122707067016) (lf 9224317884044176670758) (lf 84122707067016) (lf 84122707067016)) (lf 128106595147973) (lf 3293453) (lf 8707754993589701623822)) (node (node (lf 1035923583082487942) (lf 9224434997425697816650) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 120410953392339) (lf 3195219) (lf 7748542319452104507412)) (node (lf 3288719401) (lf 1958119) (lf 6051171642093026263048) (lf 9224434968838395494422)))) (node (node (node (node (lf 2483200005) (lf 747682208323780634) (lf 2483200005) (lf 2483200005)) (lf 1482805) (lf 9150666052579047833768) (lf 5682272789415183171592)) (node (node (lf 7600770206283894702214) (lf 8707773020082839044132) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12819325087) (lf 16712007864) (lf 6051198666989325418510)) (node (node (lf 981886983818403978) (lf 8781560013969997512772) (lf 981886983818403978) (lf 981886983818403978)) (lf 1679437) (lf 3195173) (lf 6125012668180596998164)) (node (lf 128104447385737) (lf 14430134471) (lf 3342703) (lf 1125981278891311124))) (node (node (node (lf 11208417415) (lf 9224263834251578359834) (lf 11208417415) (lf 11208417415)) (lf 12416639143) (lf 9298240007368016167116) (lf 7231862342004387381256)) (node (node (lf 10182981059645553156100) (lf 1071946879053185060) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1613893) (lf 139105067180221) (lf 8781343811501069385742)) (node (node (lf 87421577519247) (lf 9224444001326417690692) (lf 87421577519247) (lf 87421577519247)) (lf 61028197523471) (lf 3326251) (lf 8707601874500905631764)) (node (lf 892973) (lf 138003407790235) (lf 6420241635954756255760) (lf 8781388851895389683734))) (node (node (node (lf 7379382255801213173892) (lf 8781713113267584204826) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416622745) (lf 1076488969238724782) (lf 7305793433487435923464)) (node (node (lf 118208171532423) (lf 891803993469665318) (lf 118208171532423) (lf 118208171532423)) (lf 179226167328839) (lf 3326211) (lf 7748380186566983991310)) (node (node (lf 810742502202318980) (lf 1071965570750857286) (lf 810742502202318980) (lf 810742502202318980)) (lf 1695889) (lf 3211591) (lf 8560172037099036901396)) (node (lf 91277957943850287122137102) (lf 128658297356482) (lf 9150512888952648220702) (lf 891795197376643094))) (node (node (node (lf 1207006484530069508) (lf 7453367401470543560740) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 8389107741) (lf 958547) (lf 909801899304763400)) (node (node (lf 1269787) (lf 8781713119864653971494) (lf 1269787) (lf 1269787)) (lf 128106595147913) (lf 3293455) (lf 9224281842053018107918)) (node (node (lf 22542605918217) (lf 8707908153360427843666) (lf 22542605918217) (lf 22542605918217)) (lf 119861130453186) (lf 3375457) (lf 909808496374530068)) (node (lf 11879702701) (lf 1892519) (lf 7748272096877392019464) (lf 7231862351899992031258))))))
set_option maxRecDepth 524288 in
private def p26798 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152c28b450b8a96142a27cc54b09f113c62a584f08a2b15f428a44f78afa13da277c57d09dd15062d285408a27166c28945098b3614222c3c5a90b2113d62d484f48b0b16b42c344ed8b5a13b2266c5ab0b090006266800089bf137c00044cf899e0002056c14f015904f60a5813c85a300bc1684a99856e2ac254bc28314d129e60138aac94e30adc54c4a5d808229e22a8c2b714e1150e15b8a5c859f0adc167431985760c62166c2b705990b4e15b82d286f70af41bd4379857a0de2165c2b705950b9615c82e485c70ae4171437d857a0df21bfc2bd06fd0c5615d8314863b0aec18e431785760c5a18dc2bb063513a615b854287a700cc54b42a7854e0f4c27485508a9b0a9c13685450a992a0609f809e83e704fc54041ef83de0ab40f94af582761762579c9b30a3d2bc6016800c954b00fc5524aef85be0ea45754aed95160b72575c9cf0621135e26b800095d306040a94ae7951a0b6a572c023058d2b8e0b6823704312b861778aa885870bac1614adf846e0e5c55f44ff8afa13fa56ec02513fd2b6e0c4816c95b30b7c56bc9b30a6d2b5616f84510b321582569c33315852b46504816e8b3316a42cc4acf934e1552566c3b506212b2e0b784db8002136c2984ac980360552562c03915892b1e1ce8ac2958b04fc0754ac385be157e000855f0b5a133a560c02913fd165e2d68596957f28440b74abd872e0b7a55dc2eb058928c60c6816293eb28c40d949ed846627d227ec13b0126019e00089ed09f90196033800300c92ae6228830d156f27742ce44cb848a087414f80e288cf132c2334ab58412072a559c2b50456071a2a1c02907c6150a558c3e7059d2abe01c809c8b8b00ac2e24a1f8002287c0814aad806202bc0cb8060955700940064aa98a6605b2553c2490431112622482c6954b093c07545a787de10622c0c5a70a0716042814aa384d606ca550c3f908a9276603489d8953f0f9454ec3f107bd0b461f582d0952b01ac54a450181b603ea272c4e50a012a6e15b83e7153300b41694a71805a29c254bc0f501d1150e18282ce89c7286c0ab422989c6150c1144a95807600322d1c2c50893286c0aa444589ca168a210c44907ae111220fc42107aa107a549c19f02c52a46036800c951f0b74546c2c71517154c2ae4a8987aa124a543c0230592156c5038158950b288c0b64a1b8a4a15662be85588a4f008c2938a1b059111761ed849288b711741ed845a950709dc10e4a8180d2048253fc3f708a929f61fc82e694f704fc08d4a0f87ee1242275c5ab09d514ce2998a0f05b929e61d082e694ef01a400649b5844e26d253ac1110269045614f8115028d0b9e15c82e6821f043c0064a7384be0862538c3e305a515fe1e984c50b6615fa2c1c28b0b0529be142829b056929b612f8259043129ae1f581648b8b0f940b240878112021c2e24a6983fe072a2e7c1d502d626a451345c78b8e02142e74a6785420872532c46308a114fe29f8a0f05b5298e15b82d08b6b16d4153451985460a7c10e44e78a3209b427385488b07031c09b44e989d2160a530c25d04ae086252fc42b07bd16d62a685b38b6a16ca286c5ad0a1914462d4851094bb0f8c1684a5b88020f7a121c2750486087252cc4250885295e1f083de94ab10941ef4a538852291a29dc5130b3614ea528c30d13be06ca27dc4fb0b5a15aa527c093149b290c2b04a4b88522912524c9a70ad5291e1fc83de948b0fdc1ef4a438b5213f2520c42b05760fdc1f583de947f08cc10c44d185b6157c268856b061928f61fb849894770ae41cf837e9473011400645458b6a151251ac2bd146928de21483de85c30ae41704a2d846e28b22a7c4cb08ce0a9c2d185a50a9d28d61c7837c89b3042428984d90ade0c422bdc3d30af616d42bf45a1856e0bdc17045758b4216d42ba4a338a6a163e2d5858e9463277c1874a2f83aa14ac29b81b0945b09a410e452f8a5e143e2cd850e9413282416d45638afa158a515c9ef062128a650c81b489a7134c0004a2783aa06d2512c16b02ae288e28e8528944300640838001143f27b42884a1d82720422270c4e10a7d286e270855a943314f426ec00109b7137426d4a17862228564ef81b4942713842994a118a660b7c507c4e10ac928362d684fa9417009c0b14a098ac615f429849b9805226e22b6c5a90ad914e6011815889ab14e40aa84d50a41281e2708526940b0564501c51d0a6928060928019010126f600089bd02b114162d58504820f049408349ff806600324fec1d7036127ee0ee816e93f30bac16d49f7824a006405f49f58056033a28ec5ab0a3913ce2d584f293e700b41c780ce93e30c3c4f7c0010ada27b62d484d293d706fc2b8c1b30a7a13742b889e9864a0c3a4f3c02302a927964ee831093c70c3c4f0c9cb0589277e29e89dd8afa15c24edc321061d14ae268852b02d5276601e800c93af134429589c7938e08724eac33713a70c444e8c2df139f26cc2b549cd861e0b244e5c5690aa716ac2a949c980420b224e3c23702dd27160df81b0938700e400649c182ae26fe00089bd8a3a16ac26649bb803e07041928125010126e6018800c936f0c8416449b5803e05624d9c5ad0abd26c62d48538935f1344295816e935b268c4d5c16f135314dc4d3c5ad0a55269619b82de9347075c0da49a183ae05ba4cfc3ff0925) (q (ReplayFast.packedGroup 6 0xe040674a7b800a29ea651c36105a132861dd837e993f086c12a821c993b10b45b74c9b88560c72168c2b705a1326613a8c97848e087264ac1b913ee0564649c5090a4532461f88b36991f0fcc17b83e3083532360e08ac899170ba40be841c9447288c0aa4c89894610ea13fc27f0979321e27684ce990b09c425845c584ba09540bc40a584661712051c0a300120292641c1370231320617f803705c531fe10c81cd850208720e4c1c90562073263ec3e1174931ee15982af04aa05940af83e9039531e6031836900b927e619f89f898ef07f4233417184ae08040b881aa98eb00cc07542a38546087414f814685470a8c0a341c5838a070c15a4c7386422ae261bcc3705cd31c62138bcc98df01ac1a8831898db0ffc1ef4c6b88560d4c18c450b8a16156a600cc010b3931a61f5835b1785319e231843898cb0c8c1624b3386462ccc1644c6382ce09740b1419b804e066c0b24c6185e20b1228bc5170ae5317e055805688830a342204c5d82c60a240b24c5b874a03a262cc18f07ea058c0018178946328c40c683d502f1315e24f849298ab13c42ad4c5385da0b12628c0ef00b1111e223840a989f0ee41bf4c4d86760c42625c25b093d038615180e1029113ee19d831109f6024a624c33301520282623c20705060ad2622c38d058d310e14684c0888f158c2c5444187b60f5422383630881310601283e7187f0e3c538836114c530f61dc831a98770c8418644498046112261cc3a306f530de05280a101c20a8c034814497930cb45e44c3584ce03f2619c18908162fa40b64afd837e2e0457e81b082c30f940b04c3187720df2617c3ef08d21162616c0cf0196097c07d4c2b88d2110a52bc42514ad30a659782c6984f0c7c199831889c7008c27182c6984b102459284388aff0f4414c857e9847143c06945d3837e29421e1c377078510ce21985d2984300bc0b14c1f84d606d260ec01515f1306e5838c19802a26fa540c0691501305e0dd8b02982b0ed41358a1698270e441664c118b1e15a2607c1bf169d2fd600f8bf4981b008c1624c0b87060b1a5f6c1cf17d930261d48314980f161c21c4c05849a124a5cfc031173d300e0bf8aa8980313fc0494b5196a2024a5ffc33909a10b5e4d982d697fb00b41674a31804e28c25fdc029059d285650a830c97f306040b54bf7802228625fac22702ad2fce2b082da97e30b145f7c5530a69168e01185a297db0ccc50b4beb857a2f325f4ca130b192f9e11b821f04312f9621183de969f2d3c1864be38276024a5f0c18102d92f7e0ee816a97bb00dc1724bdb93ca14f25ecc4db02d92f5e19b84d097ab004426f4bd389e215925e8c01d179f0bac1628a8b05b52f361f483de9797108c22a4bc9884e0c62099c133026a0a2c0664bc7850a04d25e2c06b00192f0e01782ce97830a3c0e54bbf877a0df25dec55f05b52eee174841a935b086c10c8269046e26b25dcc337061913e627c8572886b16642b689b10676076c21a81b0976f0c845dac2c9061e2ece1c083a906f92ec650c81b2975f04940408bad89ea134a5d5c23304352ea61cb8ba787020dea5d2c3ef07bd2e8e1de837e964b06dc5924ba1840e072a5cfc2bd14ed2e76034811e97370a240ff82b497330fe41714b9796da12c25caca1903612e4e1c18754972308bc58d45f58002154c4db457b8d6a0bb42fa43b78af60eda5c7c36500c12e3611b816c97170bb43194b8985e22c4a5c3c56d061d2e1612e81aa9393008459789c8970700841c689b6970306fc03f4b7f87ca067c17f841a969f2d3c2b94435861a10d42284b7d87aa0b8a5bdc4e10b3d2de61f982e28a870c142a14b7787520dfa1d0c3a114ba0d6c1724b7589a62d642b68b0a96e72dcc00b80130e692dce31f80210c112dc64df815496df12dc257828709852db614684c296d70bec17145ab867216aa5b4c52116cf26c40d945ab8b560b6a5b2c269096d2d8e1f182f7059d2d8659782c896170ba45854b5f87522d761cb837e96b7007c3a34b59965e0b125abc56305bd2d5600984d696a7118c2044b5189fe14f24f0c9e106192d3e27081b0969b00a417c8a6296970bd41714b4987e60bdc1714b0782fe2c1a5a3c1db0361150e0148542968b0d641674b43866e0b5a5a0c01509b92cfe1d48310967b07540b74b3b935606c259cca0303612cde15b83e307bd2cd607a802500c52cce4e5830c9663081c0d14b2f8aa60002596c01909b92cae1d4830e965307540d84b2785de0b72591c02f07d606dc5918b2582fa058a591c31f086a0b3c174840896430bc431649d1867227441864b1f81de004c06ac0d50a1e135a58ec01309bd2c6e138821a96330fac2e34293852604da58bc2a302912c5600984dc96270c8400b82c4962302ac03f4b0f83762c22586c621002e1eca585cab105c52726190838513912c260c58b07802a0552582c23715052c0e269800113621474580c1b302b22bfe134857c95fb13dc29e4afb8522130a57cc17b02f2073c0be84d5036105de0d8817d039e05da57bc3eb005e0b4a559c1bf064a10ea558c33306192ab613b821a8b8f00bc0b345ad80d2270a2d5c30d0b530ba418f82ce8b4b133c2cdc9b305b91646192830c8afb087c10d454b86720b7a264c2891565021e04385c6825b053409644c5898e131225ec4c90979137e2a584de8a2f) (ReplayFast.packedGroup 6 0x35a612c4631849380e240880e9bf3075c26e85310a7a37e2637c36118dd315601082f10312338462a8c509c0312046ffc47f0f3d37f623f879a87070e0c6bfc01d1afd37ee0eb8df983622c940b54df7890223026fac26b1bdd37ce1da830e995f10ac6574d279a521e2a4c7c58f00011fae693898e8fd31fac23e87e892db25b423e896a9be30cec27e4def9432268a6f6c89707ca25526f5c3b1139937a619089cc9bcf0e146708b1d0ab537961ea83a5092d378e50c8a269bc311f44a849af8ad6073c4d74ddf86662ae26eec0171bb70bc45ac4dd9871a347a6ebca33087105de58581769bab06ec0d849cb9876272c4db44fd83b613f2585c3211615374e0ed81b4961715644ee8b0b1819374618785170211373e23f88609b9b301c1644dcb852212c26e4c47f0d55371e0ee8c009b8b076c5ca4c01980229926e1c5130211370615081ea9b7f0bbc077818900b136f60c4816a9b7711fc3b249db8762276a4ddc2eb07620c844dd4db9804230a26dbc32519dd36d600e8cee9b67352c4024db19a92226a6cec47f1b3936be23d83670422083c0304dad86423476010838d16c126ee18789cf1a3913e619289bb09f20c3a6d5c339145536a623f88489b4f11fc42d4da58932312c2484da3853e05125b8c18116e136865758d2093a70ce44e94d579aae220248ec91d07d60f9c44f4d7786ce3392458c8b107ca35da48ec91d07d221fa6b0cd6107c60f9c4c94d9b9b360fa41f088b49b3f20341f2885a9b3b228c1f289709b3722ec1f2899292df25bc1f48d9a92df25bc1f2889e9b370f8444e4d998ae62ee2285c32713ee142c1644d9789be15944fc4d95803a0bac5ac47619b2a0fa43b04d958ffe0f9c4044d9391760f9c4444d91837e02026c7c1bf0365363645683e91311362e45683e51305362600f8d5e9b0f122421b4abd86662af26c2c7d907d61f023b0c3eb10551cfe39f83eb0ec1360e40683eb105d2fe600d80190e69288e0c08a2317f136060dc89b49aff0c9c5b04d7d838226d26bdc01d00321d826bcc01d00321d9a6bbc8b107d20fac4974d5d9aba22d2506c3271575023e506808e949f293c16d4d758356057a6b9c02300421cca6b8c02300421d0a6b7c47d0f1535b619f81db02762d426b5c3bf06392c3e00a8b0e9ad306ec50241778376149429e817713cd359e26e853d1651359619f8ac29ac7126c2054d6192720f844994d5f844e26f26aec3eb1265356e07680bc9ab311fc43c4d5787ce22a2458cd5707c60f9c4584d5791060f844424d558c7e0f9c3244d53910e0f9c45c45218a4210e26a8c36d1a35324e6498bf49a9f11fc44b4d4d80260bb46224a8b85da0e145454d4b88fe20326a4c47f1145351e17682da9a8b11fc3bf4d4388fe186a6a0c3b1145534fe23f86389a7b11fc3e04d3b88fe1d0a69cc47f116934de23f888884c7098c0304d35873a1692699c0f900b934c64a8847d129d301e60385569a5f09ac5d84d15844e3452696c2ed15cd33662288cd917f134ae23e892a9a5311f43c44d2788fa2632587c9bf161d3496011818b01de0bc46708c5500b1348e00a801f0c1934861ce82de9a3f2cbc67042a5854a05125c3c321170e155a545c2c7151634761ce82dc8ddb1bcc23f86ec9a371b5423f86cc9a331b7c23f86e69a2f0bac2d24d15837626f2271c2f10316138a689c24b02e914862c385209a2309345414d0f85da2d62686c03502f1342e1eb83d508da1152684c25901f1341e1ca837a9a0b0ec41874caf869e32bc18c426584ca127a681c24b043134060eb8bf899ff03bc05d4cfd84d6268a67dc3d707aa103c22a4cf985d60b7267bc0ed00b132ae1dc8cab187933d659f837e99e7126c5074cf1806e0bfc1724cef876227c2676c3a500820b92067c0cf0432086c11e8a6e99d72b3c163440d87ae0f5422a840d092533a6176817f09c5339e0e7845e99ab03ec0644cb98b0e155a64ac31f05d22d624d6c1d7135931ee00c8c948aff0ff462b414b829615fa61bc03d186d31a6634831898270d6460941fb83f63352588c01b19710f3612b8c7a84ff004458841a9879a09fa0d3c1a90566069a672c42914fd30be2118c2e987b10b461e4a31806a28c262cc3e518b12dfe1f98b7e99030fcc6404ce384ce127a5e1c3eb1785338600b82f1058d098e13180f894b70ae452d4cdf843a3376140823498270d6c6094cdb867e077455f4115801203d408a80e299b316642964cd7849a0862233c1fb08cd3356226846699a70fc452b4cd188462912667c3ef166d3336211846907de115a63ec42318f9332e1a98c9a8a8b151413649ef93de0c32664c33b03b62d3a663c429096d331621683de842f092c10c824b0852085c1fd849304c2330c13a8cc504c20fec0ba81e3056933161fd824b0926127c2148cc304ea085c0c982b49987092c10e421784e232141468216998333043a18385111133061c183870e6932fe137821a997b191465dc47f0c9932e60dc8154996f00c453b414f829a053c03e4cb584be030407e4cb383b61142086c10d026932c6130849e995f0d845cc42e785ca0d6c1734a05940a06ca069c13b01a532b621284b6951b2a3416c4b5196a206d218dc31b19570d6418e428789820a1c117821a995300a41664a7187d60e3c5384bdd85f22f72629c01718a5329e2b98310994b))) (q (q (ReplayFast.packedGroup 6 0x6c0e0832508c614825e5c46917953cae5e4835b1d6912960df8ab3094a06ca794c33703ae285a710c3ef07c2388252ec3f914b93c9e0bf80150a5533066608881115a0e3439d4f25804626da791c921076220ba790c1bb10c107f60fe80ac987f00b461f4f1f877a2a0c73d8aac887f1004173428f800a03d4064828f087d09661ad8b4481cb039412c80ea8a5f00e409f80e4822f31d41d18e81022e0dfa1d0c0410741035e0b7852f01ad3c7607a80e49e370d6418082ce9e330f1c1bf44d589aa06ca78bc2bd14ad0bfe17f803700c13c560ea8b509e2728440b54f1186b635da787c00707bd34b600b8d2c95d70bac57582da9e1b338400b8b2e9e170f541734f0999c6127c12080e896fb0ca45be800506312df617a832906320b3c0048b7c9e0f007474a4e81849a0872665c06b199510f60178e8107ca2f0c21e8ea29c2f070c1078e808b3316644d8833f03b632cc0d884611c2d096612c80fc95630c7c5584f05875227c2781c39105a516861f985a09e030ff42484c2187d630825f2c3e717c93bfe1f3832d179200141674efd80522f1277dc33906193be61f98a569def002402f4ef587ce130a779c1cf14512b3619b8acc9de30fdc52f4eef875e0c3a776c33b06193bae4ee8bb89dd303bc5aa850901712a4e0138a929dcf0f842138ee585762a724ebcdef03ae133c13489d69dc709a45144cc384d2330a770c3f514ad3b7e1ff8ea89dbb0c8c1878e290ae531ae0358c6a9db700945e241ad835a344a76cc3e919a12da61cb8e52962306e45b48b109daf0bb45de4ed5803a28a2769c1db1451291e2118a469da3008c767c1b9160527361c089cc991314f42c98c8903653b360dc81b09d9709a4502406780ce0242764c01b137938c600e8e309d8f0ba41684ca789be0ea46534ec588c60c9455c4129871e0dea093c129024e0a9a761c31f1785015e64380568bc708dc5ec45338a6605ba2e4c0131bf116f61f78a36809f178c2de804f0b913b0650c8c1e8b7f02ac0dc85be9d7f15ac2b989a71d7b1384513cb3d145a289a75dc02109bd3ab67568a269d73008c0ab4eb7803e2b0a75ac32d153117561fa8b36886710cc2ea4eb386463472758c3f709253a261258e889d5f006426f4c0f864a0754607418f88c6375a0bac18f07ea05d2756c9a91679014e02980510b71294e15c8a529d570ae47554bcd88462f32755c42507fa2f32754c42517992f6e5ed81b09d4f26c4733ce670365288e0ea8a22936b09a45d84527936a0e342934ea5867e0b7a751c3f108353a861fe83de978b0aec5e24e9f870a2d8274ec2ed09a13a6e0eb8b39160d3a660eb8337169d316e0208c5a98df0f9463741ab840e06aa20ec19f08392f160188bc49cb303f472c4e978456086273fc3eb005e065c73f80649d2b0bac5474e938646273220cc48d08313a461f281991cfd073612581cd1a05344e1ff8d129d1f0ffc12581789d1b01ac0534e8b867e114a0bcc179040205ea744ccb1133d3a1e36e86e5066e1b6a549c3e515253a1601c80e89d0700cc0714a9185762a422d7c20308b5042e0858146887f04c40128e6884130f541ed843e838f08240e345458a8a16ba740c3eb02c5043e0878bc68a0f13d42834bc1840e2f0273fc20902c539f6104820d02bd39ee10a837f06fa031c08e811f00d2038273cc11d1cef0a2c09b450184b2140273ac0231ce70bac5de4e718032133a737c1d702d539b611e822d0431375e6eb81b0819b13bc2ac8059058e03b41c080cc9cd7093c01f81789cd304d40644e6784d2086a732c47f12f9398e0e28a969cc30fcc1ef4e5f963e2d5411b85090432087c2604a2587c60c0420d41e3802a05fc512419383c6064c0ba4e5d816a068418380649cb7030407c4e59807e038a72bc39506f929ae0178a6a9cab08ac11e821898eb30e41d1824d19ae31d4073ccb501cd392e11c803f1c960862729c24b07fe1262728cb970435393e36a87c1027620325c9cb93119223441c387469727393c5c9874c9c9f0e341c288f49c9b0ccc5e44e4b8476097c07142a18542081415a44c181de004c05e4291888610fc14884c084b7283c5258a3d04b60f8c24f4e4987b60c6a257c429095d391e1778bbc9c87390c5314e4586460c3a721c36105a539060ea81db11e50ece1d98dc29c7f120438b4e3d8372359a6dfc19f0149026e04d81208187030c09b4c0385da300a285c01d0a152a2e0098dbe941b007450644c780422a2a0a5c4c70295331615d8cc498a3004c6284cab885a32aa651cca315ed38ee00e8bf89ad701b46b54cf187e633c2676c3fd19d938e60eb87149c6f2b3c6704e358a1202ea53ec34f14f934361fa81951a1931be0cf802702c90d461a8803d18dd2a5615d8a949c3338645dd4e33866e35025ddc9b3134e0b6c5dd816a9c630c8c5b04d6b885a35aa717c13b03ba293a716c2eb03022aa2715c17d02d938a600e84de9c4f08dc7044e2586763502295c52b099d388e1d883109c4311a420d4e1f870227da5ddc17d177538760ea87049c37018c02f820d0349386623084509c2f06dc22149fb89b627ea70ac01709b9384e09d81089c230c8c0dc89f49c1f2a140aa45218a420552706c1d71ba9382e1358a269c1304ec287c50f09ad31be63782e29b8704ec6e184d69c0f23ac21589049c0b007426e450f8a1e) (ReplayFast.packedGroup 6 0xf944a94a178676076c50b450f8752384a045c50f09be159416f808b159540160df8dd696df0f5c5b7500387aa3f5a800ccb1092536461928125003236427ffc21d096a086c146825505693ff60d082b49ff706247374ff988fa22ba7fbc47f117d3fd60c08a2e9fe711fc40f4ff1931211f44c547098e0e11f43844fef8032135a7f6c3d707aa117a7f5c8c908fe23427f4cb9906aa35da7f3cd9307d224e25b8c1b916e13f9643e83e912213f8e23f8d8299df0c9400c8cee9fc3246423f89209fbf0cec5bd4c1998323c724dfc9bf17e9383668089a91c193b260e08ec89fbb09a41d48cc68b9b2d5428484c08b8304ec2ed405388fe24f2027c363082d013602780530b8201342e64fc59fba3f1436c4fdd83aa076c4674fdb864e2d627ecc3fd1faf010c7eacd0304963cba7e9c01502fe2a127e8c4710b4d3f3e0cc82b4813302640a34f819f02086a2c0c02b07ca08cc5d580a5043216040b34fcd98262d2a7e5c3231bb90b0e17582c31f932ea416e4f1d831600540ab4aaf80722aba12dc2b704b5039e07382189a1f005c687408f8022023a578caf1163138ae17c8e2a887f010c21f4e63803a2cca1e8c29d1cc50a661e8829896930f8c5a44f1b87c63c6a778c0331e39385e0178e16990f0aec778419387ea064a2c0c2570b012e661aa8b98983b06ec60e4b8b87fa0fc41844af19786310c1b384208a9b0bbc0c48b8b164d039e019803906f60a8c0734251804203bc6434223856e2bc20fbc0230376149429e89e702b206cc0d8825103ee088c14a854c86f30fcc1bc45bb906211f4417409f869a16ec04f4afd864e2bf27e3c35d08bd3f160eb86f0813f0d3404f41c7897e071a7e1c1b91f493c9e0ea8f268b770dac22a45b98062018a2dbc29d1735021e04385bb0b6e022c2dc46659f3619940c0865084ff06fc13f4fc187fa0e7c1704fbf8ae613842b4851d03762c027dec24d07463d3a7ddcd0304960ffc7974f4f8432125424c83f1196134261268f4e83c30bb416e412f849200fc034813f1c96046410e8273056a34240f0820d01390466097826f02313ee60128b9e9f6f005c7dac2ed1e7f137c2d2855b1e7d3ece21683b90629396e035803d195d2ae612f8e5a8b1316245918ab89f6306dc5494faf85da35ce19b8bbc96b735cc5ad886a9f5b16440088325015615a42798b80973300f45cc4fab8ab6281c2aa89a71f5305b45f3cbe71d713e9e1758b529437353450d8bf49dd3004c774443d833e0c1421e4fa59cde26a44fe4bf38026391a1bcc2f706f1166619f8005084e3ad419682e90b322fca761c2e91d85129e29b8597094e114a7d1c0f51ded0a9604f82a501413e8615e8cd096f7076c5a38b7b14c93296279855301020b240918ca48a07140c0564ef7800a3bda7cfc8811f3b1204445420f841e06927cdc63f110606244354f9990d621cc175886c9f2f19a430c838d0d310a6614c84c481870a2c0614f95807e09247c74f9385d631127c1cf8317553e460c08a849ee30af45078cd10b8a28f2020c0411ee13e3e797821898973cdc61f4bcb87de2f2a5bec34316f917161f08c4a82f305e40bd85c505013e361f18c3e9f1708c458d4f8987ca00ac6234f8780d632aa7c2c02d07d63e0e1198f81988e08627bfc24b15053df600f84de824303840904f7b85d63cfc67c4f79868e0c621bcc3e31e360b8a16cc2ed002e0b64188839707520b1c1c083789eef03d47414d6394f607cc1428136990f321c02a44979ac6125a715c0371c560b8a6e0cc5d039508162148ce508be08146e04f758436086413482371d593dce1198cd69ee30e9453e4f6f8c9e11f43264f6d8cee11f433a4f6b8c3a11f430d4f6988fa18727b3c19902c53d9612382b49ec70af42de4f61803a0064008860c9ebf3d7c33180130eb93d7e01080170c253d767ae8941090224aa7aec47d08fe24b27adc91708fa24527acc47f12f13d5e23f882e9d2f0cfc27e423984723a5a763c56313ba137400785aa832b0654763408f8156023c2674f5582720e5c0754e8f9cda00d468183ff04963a3c10e828102f53d4e0018f5187fa0e7c1734f4f87fa1262640c39f1a0d110615a83d5038a11040b342e587c600a478d8c8084b30bdc1f983e3073e0b94170800304b1398615c8e60988f0a6c0b3816504ae311a763c035060a00a45c784e89a1307840b94a7381f2342453941eb85520ac40f5434187ee0d02628c327037e10ea622c0211889171e01783eb0b8e058c10f817d098231441c08ec696932d2417b8e2a8a7f2d1c19f853e9e9b0c9c6294f4b8402068c15581ea9e930cec7a3c32306193d161b18ce49c5700b45a24bd3846e38aa5c5cbd300b12abe557835f014d2c8659082eb17152c865908836966b00cc59a4f438066009407a8c78950b2a140ab4f4182360a7c08f4f3f872e2e9c16349cd86f60ea44e64bff86422ffa79ec13902353cee0c08eb89e73158c2ac82db184e0b12099c13301953cde1eb8f35877601b418d4c7585d62bb45064b17822e0a8c63a4575841e095c15a43418852115a06ec0dd162d07ee22681fb0aea0d022d7c275096d160614d8c4683fb31dc2c081fc842308442d74f33837206fc404426784ce03ea14fc29f029129ee53d85ac9e6306e40df88928dbf390436f4f2f82f605e42e2821d05030a0414e82b49e5b)) (q (ReplayFast.packedGroup 6 0x326415f8cf907da15742b085530ada3e4c38e8e6d1f160ad482e837d18620ea477b8803062211dc405833314fd41761c08f0695d7100c626862720b6200415e8a4b10162bac1cb8ef706fa0e0482e905f100632bc78387fea0bf313431383970702417419b89cf063e2edc73187fea0bb003c0148e950ffd3bde1d483b913aa200a575c2bd1496202c1bf8c4f07523ef4401833715d61ffc61f802914e6003418182cf06ca3bda82dc3fd20a70e7c6d24db3989a32dc3134c4d9b66414c3fe8c4d072e0dfc24b837a989b414c3fe8c4d10022c9c2b089b120aa4166407905788fa203282ac24b043a09a47dd803b0d62085c6e9880aa0a7313440082ef20a60e5c593855d0aca133450984091b7a11840e7880d08fa203c1a08ffb1015414e62688010806203423e880f189e200c8288ceb101541461fb8da499d70cdc0eb8a08989b100c53e83fd073e28ec3fe82e7075200f4358880d08fa203c62788031eea3afc6588c4d141e202a502c1b900362812131c16d05d633aa02fc26300bd413e0dc801b17612b260dc89aa942328440b64a0985de28246de44d5864a06fc564801b0a4a135427b89dd1e5f0204080830e954f104c658403f84960ffc01f8f2f154d41361f38a5915e1412e32b868303021912724ce49055a09e218ac42b068a0c5277fc35d06ce3bfa822c02d071e0d6c166429187ce109c148504383b6075c36e503f88560d1418c503580720392540c03915013e6e0148b9e9ef3028405180391d7b14640a2439188c60e4272dc46303ae4012724c2890395386e1a18b7d07ae0ca45be83db05ea386c5a54e3f837e06e445440b1805200c418180b100bd386e00182ce9c2706ec51743919b7a2fa420442cb87220b2a704c1bb09a9021e39286b9010e18ba165c2f514c60b2c0018359169534ae2168b7c995f0ca47d9835b059d021e0778086831f075c0c7453b84d6307c29d8e12993701ac7bc4c95865e0c0c0148a98976f0c0c16743718ae6156c1878371136d273e5dc89cf13492d362b98bb6939b0e7c4e68a3a818300b401b82f9169a030470d4a7d873e10fa3eaca131d7909fe03683bb1c910106020827e8ccb1f543324a478a6236f23eacf9b206a062c4654609890220c21a7c01900360044304427f84fe325481f8a47069d188e3e2862303121f52523c42b16f90d3e1b68f5c84ff396c81f8c9504fe0a8623f8e3e84ff0074523834f08560a840368319063e32bc01b8c95207e0fe415d800109e611fc2408bcd133609fc34e4a47992a120400e8c95207e11fc76788c28543325481f82a1148e21a623f8868948f120464a42a1803a0a821e2c47f0e2d0a8664a903f069e0fe42158e5b05760f1418c800905c629f4174839708fe120464d8a470ff61c5c70482370541326e240847f1fb6266a1e2cc9506da40fc1a78d2b078a326a695c34f07f2410a1d9c26b07653256695834f208a326c00e842b062a0fe40048c9505c5412600e832717e10a8663f82a0a08b40fc824806d208a0f127f6c01d1152412c0df8c0685430fe41ef8be7154208f41508feca0970c9c4545049869e10ac18c83631541301e60382c4a08f1a2c23e868898c3005c5678c609a5734ac822c34f0856411418c8009073e29f2822c34f07f20e7c1b082e0a08700241b082e29a5710ac5be903f1a5624b26ddcdbb0eb9410600d8732a07f0d3c81f800908563d1418c503f869e0fe46bb82e2a07b11fc335503b837e06e445d4bf197e2271281cc01b002218fa81bc023002e191281ac17f1f3510260c484089ecf3d9c15a4b3982fe3ae20a9c1bb1672054a523c3e10576291a781ca690396082c22c4ea783aa36f20fec53d0a6a13dc2c7807f03fa10e24d5c1d7135627f2606c32d1e0505560dc832302aa3b32543c2c9150e155c10f8ea682ab006c29e853509ee156428e807f181a01440aa50338722298a06bc13b03aa035a818c3d7172d40be1eb82751ca140b6208849e82a706ec0a9502b87aa2f9e8008218940f281c5098a6d83022f9c5f042fd87aa00dc17e82e306be01940308a6d004a03e2814c24d18b5409e01b8f0a897f12fc6424e0f9e3a37965798b26996f00d47dd4485890a102a24bc3771ca5042e1cb8496812b009465b406381ea00cc7d18063041a02540d282ab04ba042c0644ce3846e383a62dcc5b19c637927d5c18100463ea67d48fab204b15947bd501b83762f844d481b29637130c146c28d1635331e66384af04e2130a061c00504ee2ab41df80c3023d2b161cb8ac4896b09dc25a80692035408e1188cbe9cf7087410d811f1cf639da25acf1f04ee0ef425a8293023d408679b8c86a03f0cfc56c8dd2a03b0e5c1ecc3a913a5043e004800507b208cc10d810f019132de1ec8cb6a0370dfc73cc21d0436038473d8e78a0330ee451d4f0b873e3c2a6cdc47d1ac111ae2358ce48afb137c2b9831116be2b0a0abc4dd14521494134857d02ad35866cd8ed11ac1405e1d48a20a02b0754809c4dd0a623b8e0b782371dc608727d4ca13140e3ea2804c03f04924022808c4811335399e0dc8539043e399a0bcc03b02f1403e1ea8cd7049a4002806c0232017134c26f856d176f156c5db500987aa3e3a140c25d050130be1ed849d09252ac66178ab11857108c1f08c2aa00f0bc462f4acb83aa14aa4a9c95311220f84449495387d2) (ReplayFast.packedGroup 6 0x10362068841010e341a206c307016a021c07383d51b490c1e05a88410132021c1bd8dbf060e29cc1ca8173833e13a41828172860f067c0138033060e13a41828b8e860f0c1c20640999082021c1bd838106fe0264419862f1f7a3d3c24b87a7046e205420e8843171a2b6c4128531071e13bc5458724883b21040438fbd0f4e02d4317837b0b021c941ca80b507ca2104043837b070200bc7c081a7843e1732073c02b1f0502d64018087013220cc420837b06fe0e0424b881510923d3c11b80b5108606045f085290a3a2fd4392838f083a209205ac841010e3d3c11b880310923ef4073837b06fe125c40a80b5104a0e3c27483050e4a29cc00f8227150a05f40b9c36500c902d64208087057e341c42080871e9e08f412382371092039c1bd837f092e20540b9821f043609a423e884b060e3e2c7fe80251f160ad405a8ead034d05ce07383071082021c7a782371006008c1bd837f092e20544248a8502fa039c012823d048e3ef423e884b1f160ad472e80b5157201840188f750d71039e420808706f60dfc24b88030c5e039c3d38841010e0dec1c08099106620540bf884902e620941c78725044e324c260417382fe06346748555043e269c57140e786f6335c12680e702e510760118262881b2cd4683418d85da2b920b9ccb501d1021e043824b010e0e5c04c88331082086410e821f081a08e411988490e4a05d4421841f104a0fac0178e43070205cc3178b270aba1414260841c82e7063401a8a310b6e05ca20fc09910660e5c1758aed1f2505d60ba85b718b110364018219043e021c1cb8099106610344218e0f196e18ba206c849043a09a410c808707ea05e435c8449010e0e5c04c8833042e407c42340f787022a3a045c37d095a0f1a043c0f7010e210c04c8833102a0e5c42083a30f4e107c401840d104a0fac61f872514e6105c31780b10d720064045440d813220cc206884905d633e42ae8553188a1c941198f8107d231d4422441f90820e5c40a8087108603dc04c8833030238b45f08aa9104a14a4177851d0c5e21245fa872518823234422440d804e00bc317882505e2062455440f7810e210c04c8833102a0e5c42082370432087413480f7104a10341198cb10e4a0e8c3d38a7309260fdc42384170c5e02c480f86b8882f004c077854c881b02644198397102a021c42182371082086407b882510060604424840d07ee0f544238c3f0e4a2fd428f89a71a0110360438281846e2f9a07bc21f19f2157428e85531e76200c11988491f261c92043c81501ee20941f8884107c630fc3928087013220cc1cb8281100600bc7c0822f04560e8c3d38f1b06022f0c1b18365144a105c00c8199091a022c15a821d0d72146414e80a285030f8c61f87251092007c1138fd3150a18bc0be84e9060a0d8c20d408787c6210411b8c3f043231fc10e83a307e21e9c5398da30926127411a802f1e360c045e1836306ca28940cf81990502028c04340f7902a103407b441d87461e9a206c3f1083e0f944248397013220cc206848d0b021c9429c85551a9a311431782e9083914e64d989a705ba322c0b6441f846e10364248841043208cc392838d004208ac63f809910660e5c1d18a7308fa2a3c42582e905da326431782b5004e067c748806481ef0fc442082bd072e20544248803081a2b244238c7d013220cc601862f01ee123411e824708fa212c2148b1b190a3ff4183846f083d112623e884a881b200c11b8219043a087c1348a0481ef210410c821f1006212404c8833057a03dc63e884508fa212c525840d066606ec16f8af30a7103de04c8833102a200c10c821f01ee18bc10e826918fe21244238493093a08d4012847d1096326415a8307016a068480f81a780c200c435c40f783c22bcc59c409994ba0ff44208449159e209404c802f07d60e7c7c08cb11e0102662248841159e209440a839f17ba200c0d38841159e2094224839f1092210c5ee862f03120dec1d08381071e0b9c3d3872501ee000c07782270132172a567cacf14bb297421f4acf8892210440a8a5d07fa2b3a5c6ce3715b52b3e421837b07020b9c01b803d0c5e1ae4531c1d5143529761cf8840943733845678dbc88932104224825910491126420844914fa2052224c2bf1082112440185238b023202224c84107e60e7c678837b0c5e0e04173817f007a1ae4224884717be14a428e8b39043e3dd2224c2bd18fa0d244228fc105d206ec22440998e4a05fc023821f196a02643d384c10a12148c5fa884881332124392817f10820af45fa851f1366269c531800d09962e3404c8e6f108e29744198a1b02da209411b847d01d2212c1cb8429164e333c4214b8d971a038a531c039162d1d86178839088ef10c43b082eb101a11fc626847d100a189c6d9880f1ee21ff41cb847705ba00c42b085650d6226c45098a2687870c2c201880d07da0afc23e880f198e298c1e19050a0c73134313506185d63f6e00e8fdaa0bf0bac5ff505d864227327f1c47d101d360e15f83e31b06201c23f8c4d100a409c3134a639b0611fc62688050c4e298c1bd4ef780621ac2531ca631fc62012531cef70ffe0e5c4078a6308fa360a531c029187e298c38e82e90032169277bc7ff00520df41d483b91c86200c1eb876107ce2c6c4f58269096111de1cb8aeb07ae100c82d8801101a)))) (q (q (q (ReplayFast.packedGroup 6 0x3cb23d3c805100e414c400880d0f4e3f8a40acb5f0a951e9e15b808709561e9c4058f33156d1e9e1e18a4a882306e460d416f82de054c043841110550de601e83788b730cdc75b44118956352c20884ab07c60adc525847f107a21947908a0288230b9423f87a6881b0c14206416f82a62054208884b074a021c1f18c3f1f7a095c11b823d01f205bc2a6801f160606ec790847d10c51536398847d0e5d05be1f188470a9a007c26e85310a7a289c0b7816d03ae05f40bf86bf0c6e00a418285b8909709641d24815a0b210461f182b7010e292c2558411102a212c1f18c3f010e153400f8f331605095e1f18c3f043231fc12b454d8e461534396484b90a2213c5188834902b0b9412c863110a2213c0bf8814882312ac1f182b714962014405880904b220040fb83370ad616420a9c41102a620ae24088688c5f09a44e344118822054c2dd441182a60e9420881530c5e4162412c4df1b3118be0118087201617b22f7c63b08fa18e22f6c86308fa218223bd00d107110460a9905908ee10441d28023086217b47d085210bde06047d445ef9b3621722f6c0870b8a168c2b845c590ba2164253883688ef054c20883e108ee3e841d24477810e11dc04385210a9a15c6433847d10c915360eb81f7066e14dc2b58311036a0ea4134837f15be0872290c83f08fa20f223bc85510a2129c41a441182aa0e9642a847d10a505561cf8f1882a7054c0aa8f5686e3087c66b415582aa054c1b88d4a84830e946768c5b141e0904816437188fe008c42d84cf0002269c28e8a6c82ab054c6a5808702aa0dc46e74281875212ba0fbc1d7066e02d20aac42507c23984043847f107a15c4208886482a7054c0aa8827100a07dc41a884d10a60a04131c1810046098c2458f9083ef21340c0808703ee213c0dd89e7145e15320fbc2b9084a0f7c429884d0302008c2d1885103ee26fc39341f7909a39b47c5857f046e091c7c882b5043e342c7ba83550d7505560a9808703ee055423b852110520fb40c088230b8a16bc41645c59ee211ac1cb83331e260d740e783408b5f06040eb83371a023c4c298839713ba33d2290c08702a607dc0aa85210b5e40347d588388b5f403442b4521810e14847b8839708d60ccc2d78a070ae63d1a2d7c83705be15842b68f468a4314840c080230b463ea441d45a383ae060401181568a43021c42c883703722ada23bc2bd146e0f7c21284771056208c4148825105911de0118477064214e40c081bb0b4614841758463107514e642c8539106d11de42b885f10720b9e19b8e7482ab021c0a981f7073e055417381f707da0552173cf4f0b8a12420aac2bd146e0f7c2128155105620a4706882c82ab0e7c5678155006e0b9a0fbc7ff100e07dc404832108ee200417583ed057a28dc5eb880a88ef0e7c1bd838105ce00dc786862683ef0af421283df03ee2004175847710160ede0eb833705b62b442b082370c5d07de813906282a712840438153104e20142f685ef10a60edc41a81f70ae21044428457187c211a45e58ccd0666073c5dd85370ad606d47ee831088230f8421281d7066e02d429b856b036a27f4186831104d206dc18f83a914b216bc23a8ffe876f17bc2f684a1010e0ae452b81f783ee213a1c4c3a519da104450741f7864207dc2ac89dd1e4a30ec187838907160f3c1db4153810e3c5c54281531096281404383d7201a208c0dd808716362adc4168cc709620ea41348570956f075c4fe8b3b0a6e08dc4d98f4f14ab0e5c4d24a0590560f5c0438b1b140a12bc1d484b104d23842502c839010e217c1918ab690970af451b884b201a2952501c33703ae28144fe484b9e2e0af451b884a82a7021c542839f19e2054c785803d15c62b3c31586b5037607545018dd495c73c2c01e839f19e23c5c0aa8a3d069208120a9c39f19e23c5c54282bd146e0554567882d0376075c59d823702a52b3e011905c82ab20ac42f863503ae0552542cf170ffe2a141eb880916362dbc564c4b107522ae613489ea956f3ccc74c4a859e2e202419082bd146e202c0eb8a8510020cdc5dc80b50ad52a16190839f19e2273400b86269407280c5834a5d8376306a425c82b1072217c011884a94ab20b44118a3183ae0cdc6ea8a05816a14da425c33703ae133c05ac5971c31018e05a80631eed21263918bf51079211e15b8be4908b00a401b82f9168a0b8a421cf211083006c419cce30a312096231833703ae336240ac1d71cde26a46ea4803940627f23d3cf21183618e2255c2b707ce2952253c1d7066e129c25484ab08a62adc18844a7866e075c79484a70369136e26d8e6e8e4b0c8477d46b9879e07ea317c21d0b9726c413481b48a9b1aec292803d1615150e1918d9486e30c8401184df06e113be1908bb9139e15a41cb855309de0dea29cc1bb1d31112618f84488a33086410e821f1d9513be1c08f2482a718ac3ff8811105605fc0eb8219043e054a043cda9010d12b6074817d19ed11260db8c2a883f3e145d5441d80520ff401b8fcc881b00a459a9032860f0e7420b425787e2095c24942ff874a342212bc49d046905ce013819f16fe0dac17f40b59f462cd41068257034902666378543157205ca043c0b5010e21041bd837f0132009c1838e551e9e125c11b8247102a10341f58f81045e0ad40cb8c211b4a06dc1fb89ab108d) (ReplayFast.packedGroup 6 0x5ae0b5805f07fe05bc173805f07ee0ff4131816b010e14842d78570876f11f439842e782d64162131c25710d205ae1db825700be0f54043848507fe0fdc0b5826305ce204440e8c3f066e168c38f42e787aa16bc4168c3f0e5a007c76742639052216461f83370b461ca20b5c08700be0fdc1ff8485076e008c2d5816b010e008c1fb82e710ca098c11b81b90a3105ae40e833702d516ae1db8023010e017c1fb848504ae147c42c45a3803e15f22bdc02303720c8c5434485876e095c02f83d507fe0ff41fb8813106e20ec0c085a31a02208c2948c3f0a3a21221dbc05f076e0ffc3fe43b7810e095c403805f07aa0ff440083f710160edc67582e905d6189c3ff8029059e0c7c5dc8aeb1d7e3bda23bc3371cc60e040bd425787e2017a0d6c7d510c615942bd417b86f6095c1be408b8ac627742d5405f82f620ac0bd808b00be06b41d242fd871e0dec51a8257872e0ea44ea4195875228d20bdc087011611dc17e805f04ae12ac12582171fae065430484850c3e0e7431480351d1e05ec0e785b90376375457c8537003e26cc4d2872c8b73217c2dc872a8c5318d431b8325139d187e12587a90c3e06ec01a8e8f15f2007c38c4485802a18a42428d3505de215a304c24b107206ec30480351d1e2be400f8722832b12ac0ca86091a7e085c00a8629073a133c4d989a508fe2192314c4850f51182641c84850c59095e043808b095611dc02f8257109e092c10b8fd7090a18c401a817b039e1822242c015182d095e045805f0496340c12b8e8888ef017c0458477101e06b42408804835b092c12b81ac88ef12144028fd708ee2002242c24b04ae1212304c835109e21446ea8c1d066e14dc3188597032a299442642fd807e017a16bc2270b9905de6f28b088117021c16b808b00be05dc41187ff0c123e5410b87a3105a0e7419b8fd5158600d417e42d785ae017c01185c58496086410e821f04d227040be8ef31a250b5e0458e0305ae022c02f847784963e5410b8fd5043a1e84405803b04d20e7480f86b085af017c04582d71fae1e9a16bc2d70046017c23b8fd50086305c41c447780be0b5c1258fd50432002c01a8043043e295c3168c19106d0b5e40081779fae017a045c08b104e017c40282d7109a021c0bb883505d6008c1d282171ae621420bbc80502ee213c1d284250827400c52d42d7874a021c1258d0d0c62085c428802305ae3ebc41a42d7857205dc52b884e81170b5c2dd82d70116017c0d6c24b1f76073410e803504f20aac156829d0359022e16b805f14fa022c23b84128af72d7c4d2451f866e15f223bc0870496340c7dd81cd1e9e0874686821f00760e5c13c829d1a2605f475c851f1366152c2bd82dc8117022c4004413810e008c15e824b1f7611dc10e803b18fa09a435b8ed31075022e02f82bd010e092c7dd81cd1e9e0874686803b072e09e4313801d0d62124c14e82ed0672344c20983df151a0e0404542d780be0b5c12582171f763d3c10e882d14fa00ec1cb82691046407c35a42d780be0b5c1e1ce891a050b5e043805f078629f415e8a5705ad162e19b8539934a13be5af831085af021c12582171f7611dc7a7821d05ae00ec1cb826909de407c35e43c3878612166d9880687870af452b880920aa138400e8b4c8317062c292858b090a3c720bbc04302ed0bf600a862a85af403442f416b84ca021a02fc05f02d605be410847d103d05ae0b5805f1fe505ae02f87fd02d6205c0b784ab1036205c0dd82d71026207c0438c991f7a362438f838f146a39b47c5837b07520ad41cb89d3028a275435980b3103a07941a680a285af12ac40d839f17ba2c3c314416f80be1ff40b58811010e403440d8023010e05bc409826506660cdc235881c84cb0bac100c2db15ce15841c0856d167e0df20b7c087064627320b5c05f103205ac7f9881682d7017c3fe8087057a05bc314816b10220f8c12c8f8d09d2292c409871f063e207400f882482df3c5c40d87fd002a05ac4088f8d103e345438f416b9e2e403440d4153934e26cc214816d02d608dc0e78a3d157a117a02fc5c502de054c04386bb00be20ac25582011b4e099416b83c31001099616b8265100d08062558029056e292c100826505af060423f884284cb2004404880b08c6075c19b845115aa1674106c37313c90806403883710ae216429c81bb03ae0cdc18f89fd17b60b3c29b837305d20b5a02fc5c510561aec01b815305f200a4422816f2052171404382fd04ca080402f820d034a08f454442019b060f9c6d381811cda083c0d28201068211fc4308f2d10c91aee2e2816f0d76054a3d3c481107d1aee35d882b1b4e12ac69f847f161e218235dd063100d17be1e38a348bdb0e5c09445c582de054c3d386bb0b8a21341d281810956210442745c582de054c42585c510d232540c085ed17ce08dc0b685290376406c28e8aff15d117160438153109605bc43485c50ae2211c2f68b0f0bdd21a642e847d10b5171622585c50b5e1482425c16f02a6021c255884b10d226fc0c08841837621024dfcb1b10b2331c2148ac890d32c6c42b885f030210a425882691621218e19c88559d7e0c42425c4ab010e212c42b85af1071212e4258087106e06ec55b46bb82a605bc3d3808720a60e9442681810956213c42a88511fd2384c35d48558956213c426884b8302)) (q (ReplayFast.packedGroup 6 0x164655806d0e32026c40083b906fa0e041bf83971d2a1c6402c8cab00da201c1dc837f072e0aec26d88031015018e0618063038e016440c83b90e320dfc1cb88091f660c5419989bd0531071e02c806301860ee4501837e80c7030c02c83b90e3205a422182f31c760dfc6558397139a007481c84db110e018c3d981c701ad273602c83b90e32110c1bf839705e6030c15d8a05003a110e38c80c30886016436383b906fe0e5c0ea84dd158614f419989c5139a2212221c44300b1281626d8803110d27061dc8cc6937b2d5c31740c38186386c02c80c310321c643648a050e6d030e38c809b10fa1c644e0409ba0320162039c01d1379016603987190186016404d8804940f007468b40738e32030c03984b71009280e1cb880915a63eca4f3c3a306fd27361958fb289b7336c516901e877f10b477240c3896e136c38c8d4a81370efc6b5806b0576030c13b809b14ed06860d08b348e570ca427444b7877e10b413b84b68b67405436044db86da01621ccc33f203e3d5478a42f3803a1b1a0fec39719f106be1fe8cc480b31c6402c807303fa220477e86450022275c31888aa80b301cc0d78058853300643a041af801e1c645e280111975016603981af03fa000427584dd0a62137c2b282990e3218bc26d82f31dfa18c4325818905de2c9c56d80591a6a0e5c11b80ed1d0a1efa179c631110d0a6621682990e5610b438c84dd0c5e16cc1cc4299885a1c6403582bb1dfa18245fc84dd0c5e221c17983ef06a6339a0fec299035e01cc0358719085a00740fe88a7137b0bac4de8d9483fb0a6438c801d035e01cc041842d0576100c2e188ab07de31ac1a98c7d063e22a471f846f08b2073c5f889c505da07f24d1c2ed1e71136e31888b2853306bc039806b0e3210b415d801d09be137431782990c12268c65d42998ab60afc7fb8c6b063e330416441af80e61c6426d81af111e34ac44041af80e6136c14c84db0e32280c38c81af0c6222520d7c71909b621f444887191dfa190400881ae85331c642168299139a21f444a8efd0c82279600889d69163075c77144db8e32136c4478629885a082226dc4db0e32170c31480411fed18a6314806b0576225400e8c6b063e376c32086091d3e1cda314c891008222ca2e1c01d13ad136e38c842d0532223c38c842d0532100c15d8a9d08fe37b214cc3f306a1071e11b88b0835f062426d40738e32279c14c89e500e6229c36681d5035e004451886451156071c0df8b3b1eea08dc41c41c79102325445441af8e32229c0d781bf1acd06be38c8881115207540d78eb5159606241818644835f00140148bc90c8a0ccc5044103867e371a039c0730e32346a039c9e713ca0a6480a80190e32281c51881d514b634ec03981bf1eea2cec23f8237107222fa039d0150022003c38c82bb00e6040c0d7864b1aaa292a081c51509fe07541ce813b01ae023411b8071043a09a408141af857606bc45c85670f7906be2558f2b07ee18a43df407383aa05a421685310a7a2cf411b821d043209a441c81af03de354c45c807900e6331419681c70b85296e4588237049a1ecc1ce80d6946318bc2cbc33f03aa158c27f82db012201cc7d289fd080a14dc2cb8cb2940f1c6469c48b19086221a2b3d00f14950e0e4fc85630c5d0a664f3871905760e0c14c88810d9a0f8c0ea85bd140e22ac2b184ff165a0cfc42c873b05be024404987b9072e02ac09c8ef10c890a661c189e70e3210b414c8c910d8d0a6621687190806128414c85670b67333c69b4567885a1c641cccc91110d0bce2018719085a0aec26e853d138a22c454e429983aa0cfc317856309fe137416f82db0122024c1cc804905e6159c2d9829908a6288e3ea859e87071c6415d83830d9a07547028a078e320aec29e89c5115231f431788aa870726fc702862f0da631f436a83830da1279e38c842d13ca279c4408b7d111d281659686ba93cf27944f38719140734ac69b49e78e32353a4f2c719003a405468d49cd885a01041f78b3710f9271e00c873693831b244dfce050d7526f66138bbc93473b5c199831910d30c7c687486393ae1a1a42cc1d50c5e0cfc42bc4ff17c5212e679840a82a70fdc0a984ce9093008c6914845846e210e41c8218908309d410e462f8a7a14c40eb862f134502860e780a090730fdc800406581da01f40548064904b006c5b84819877228d2404c32d0f45200e63e8cc68f530cfc56c89fc8f4f093408a47a387723272398c2e915311cae64890388e33006c767436b86d626f235ec39707023a52314c24d0c511aee29e8531144d110e1dc837d07020dfc1cb8ac316c20ccc18f8fb286d7087c652420987fa0d420e3c3d506d6110c0e382088d6f11fc386463588fe2652318cc6b06a63d12314c115043918260188aaa8b7318242dc4063800a018c1b083148c3f0ee4216831b000a32ba304c21f135916e600d81b91006056228cc01b1c79121600d82638372288a106c16b00be0834131847f07ee2192131c3f710a108360b5825700be121423f820d07fe207a106c08700be095c131816b090a083428c45af866e16ae56183731455083623f833710b606040eb8d011e260834298451980be095c0b58d4b090b201424283ff102d121642682e783023f0a131c05f04c611fc1fe883c84c705ac02f83fd106905be00d81b91601) (ReplayFast.packedGroup 6 0x246e1da826b1441171e1da826b13d516fe1da826b020d0d7e00e835e8a47318456d44e3801e003225ac33305d22de2248c01d15cd10fe0db85c688032b6c70a853087430074749439f832e282a1a5c03d06950d7e19189e286872eb46c842fb87ca3982170c92308fa2482026c523009909665be83db0969013612c804c84c709ac6e94157803a222a026c04d20b60d0c570415584d63b4a026cb11009a055436581571fb221bc43f889d073e3d441bd80370702298c321415596223064588804d1fb205540abc39f06920b820aaca8d07f20e8417d802302aa0d7c0ea82631ea200dc33d817f02ad0d7e3e488e5073e3d4c7a88a3b06f600dc1c0865509c6349410f874b043639b45e042fb918e246c6138262809b2c5c588840104aa0134133c8a503c711f4451404d880209545888c2f162201347a880370cfa3f6479388e8809b100412a8fd903c62c440268f51006e3c9c23e867e809b2c447ec83fd073e3d4401b86551b4a0b8417d8c8109220d7c736826703de410c0268b310b7d078e58888ed1ea63d4451d81dd006e1a040f1821f0432086c640823d17811006588816b0e32228436587b710fe1004437839f1ea23d3c01b82370c86005c4fd44018802309c21f4c2f8dfe11f437e4c2b83aa3b02613c01d003621fa60ec7190f6d306638c86ca97fb00645fe460580321812588c2591621038610e80e102392c462918b1118322d2260dc21918fe08d41558278951b0e7c5469050983300dc7a84c03910e005c3254bfd802218625fcc2af01f52fd600c874697e3221c010874097d3006c4354b73803a1944009874684b30ff41cf8258909321245b94be7911600543364be5803a00443284bdf803a006435142f380360bca2fdcbdf0bee008c2fd4bdf802a005c3634605802218125eec0110cb92f4e1da853a97970fac61f4bc98a6214f46fd4523873e0ff4291825984b23692291c52320b506ae0b281ab02cd2f060898cd4964b0e342e64acb9ace2c945654b4d82ca2f040b34a8d87f22d341a48a8c977711f436a4bb78dea11f43794b119622416a5d9c88908fa222a5d3c93d08fa24fa5c7c6d508fa1b5a25ac3bd09692dfe2318c7296fb09547548b6089f7076c27d4b758702069a5b8c591064a27140448b8096c30ef413b8b1b096510fe021843f1f1e0e5c7134b5780522eda1c4c01d200d0dae0a8836a84830e241204291865a0a4211fc23f185d187e1f3861e96a720ac1d24b4d857a28da5a5c2bd00192d2600e9038968b0ddc1d34b3f87fe39aa0a6c01d1949033600b80cc824f0534093420587ee08122ccc3e70b312cf600b8fae963f0e3405f4b1195c20ccc1cf8ca706fd2b861cf82e187e60bec17042718cd21d8c58f87d68183062457040758e322c4445580c10d9a0cec0ee8b3d0d7613fc4ee809100ea3bb2060cb3d0e322c444558271080605a401e801d03ae26b400c801111021cec32282f901820f546ab82e308c60c946ef4b3d8e322c444eb88aa967300443224b119622007438c8b39202a1b3259ccfe904e12c4613883f90852100c38c8881108e3fa472886cd10733dd410a883884e31c641388881003a2c4259ac2b503ca11b41a04b118e32223c138888116130bac574c32316b1054e0c4815284e31c64447827111560cdc15f871913ae075c5748ec51aad2ba638c8337003218bc4e68ae90e7509c621482bf056e1c64447840300b2292c1fb85671aae0f9c3dc8e5104d209dc13a8271041a2c1c58486cd00321cec73682b5161707941a6845e961304ec19c8f14960f137429e8d8e86970d2c5a5422d9cde2fa45a940e9874630e407483811ab5030611680c0818b03146b14b01872e41424dac9b51d0126e603489b88e630c7c3984af98cfe11fc33c40c58b5a031453d4af393ae2b92576c32316e92bae1cb8237157f0cdc0eb8abe95d3158c18f82db05d22ff24e6c9cd177114e619b862f0ac6277429c457b9d92122c6bf43d397722f5c4e7856b05d20e5c4d383d2881f103c529451d8af62ecc28e4ae789be15cc1918e4517662d82458c4dd0a6222c44a64833837620ca4dcc2b71371277e0dc89df13f92b9623f869895c711c41a04adf83ca0ad2207c40f19c91476722816f8ad215cc28e84e102dd2b6601e8b4895ab0f8c2de40c383820c9c0614ad18c1e30fc3384acf929a3e343b84ac987523cf21e9cb3517a60f4a560c39d13a111a62148dcb0961112619c846907de0f840ea8bbb0a6e15ac0d8844906192af6214828d84ee2e5c5564255877a2ab454182771e3e12cc12a828d04692ade19b8e22831b0bb400a84df0b4a156c1cb8ba70319080619b820095573c4416683591e892a3667d8fc0950b0f9c61f4a7d885229de1fb8fc70681283e01983a31e12283a536c2690961296e1c78a35203a0dea06bc0d7046e40aa518c3390af92816818821a94070fc478b4803866e200c31749cd93ba18ba4dec2e5129d1e9e15b8e810f4e2b02258c429098612c2404c47f1331200e4ee8e228f5310a46674443866616421b5c16902fe412a18ac3fd0955071e20e83fd1c55030e1b5800081370ae477c40638e6e008443e405980b23e1c02c871900c6026c655806d003a00643ff88190e39026e031805907721c641bf8cab072e001403686b10136200406187ff10123ecc18a835b10163ad479987a88187))) (q (q (ReplayFast.packedGroup 6 0xf0c038438380da0eec0818382893f0cfc0088ac688db0cfc659441787fe092c681849318fe0fb61308234832b3eec0ca81e3801232aa0cac24b18360872047c37d0d7a0dfa038c071111a1cf44364071811e01c46d88195113a21fc17582bd10de0fdc0f18e6d114611f44528c9920a2292c7c582b518ae0e5c1f6846d05e708dc1a081cf0a65078e44e887f05d61ce40108f3e832b21bc1fb8195187e39b442388a308fa127c4528a8904aa3e2c2588215026a27ca0cac89d1f7a1edc1fb82bd0e72078c452842907be12ac8288e51072e40ac10a841714e63dd432180b10d9501c60ca8d5900e106562c1807180e22eec439407180e221c40ca8f9910d63cfc00e886a832b21e423e887b077212bc30f8b1a80e301c417980590329173e02c8bb2832b2ecc1758807176502361cb8bc080e3230c02c820f0b9e3bf43e0880f0dae1aec0ea8b1709fe14543e1813b09ba023400c80710e8a065408247c188fa203436a826b03aa2c5c75687c1046e14ec10e81951835173e02c85cf0c9e28244fc86d69413016435d8563164e0e5c1bd838f165a1d122e7c47d0c9a0624626826b0b9e1b544fcc32918d524760078b4a918701642158f35041d023e031808f1a91220e19f8bbc8ccb2cb429e89c4811f023c031858380b2138e23f84811185077602c807280ef120436b40738902193a031c08f00ee01cc03181dc83fb075c50d8ffb070214c41bd856303f9077612a826680c701dc047807307760df41c081dd112222540eb84e3020621f450d86411f72018c4eb44e3877601b408b837d0d923d042c18f7483bb0eec1bf839700b2077427186651166136c3674665971e136c4438be719f1138e03683bb18960e0e73d826f026e2c5c7a041dd87760dfc1cb837d0702040c1c188831166077432382ed002e2a3a1c1c10307760dfc1cb837d07020e0c4438e95001e2f146014383820601b41dd831b084e0df41c0805903ba075c1c18a1b1edd0e0e31f82ef0cc9077603682bd0062138c4eb4103877601b41948b3080e7223c44d88a7115601cc366810307062202081c6cd067e0774504864500da00a479588a914462992039c8a702062204175806d03ae4124454842700e5040e0368efd0c8a062417781d7045a282472688a880ef023c081888d1142226c04380770d96216458b87b680ef223444e807714c221fa03bc2bf1142227403b864305de0624317822d162a247461f873880ef0afc450889d006200a445181d70c5e11f459688a50e7230fc7c58c41123a3bd409a8daf039206fc50589d700ee10ca081c08f02061cf602c8597913214ae23e88968207023c08182f380b2083e45781a588fa22b2081c08f00b20b0c10782f300b2416408181a5041e016429580291696165c1c78a3506260c0c65445978b2e10243a2459793ae18bc23e85970da914ae10781a500b214ac0eb86d70c9e0cfc504452b8a560e3c1bd83a313f114ae1a78df4841f069408182bb00d63bf4006800f041e22cc32582ef03122ef402b852b01430ccc05480a0841f040c03581a50446083c39e8409965a18ba107c2bb020601ac00681a51dfa083a0d2c409034a221c4598a6185d6201e00e8f3e834b0694179c8070d9e216458b87ba834b01640d2888b02ae32020d2ca6105e6069458b8206834b0bac0d28c3b1e8638ec79f4c3b87061aba179c0d1040e0bac17983830d612f9e2b186ba85e737d464282f294c3418c58b820714c20bac64282f31e7d29863578c610c41102608182bb00d61024459888705d62982204c4091777016462d440980b2102444582eb0576040c0358a61801a003c79f44098576040c035800d001e37d482b420f801e102461d410380b20024001820f14c23cac161805918b60164632803313f21b5c40787c3117a04ec08149f993f211f436a88591019298602c82c300b2316c01880591ede293e008840893f311f43e0420f97ce31cc1078647100e22cc367803310b21eea107c20f00b20b0e460847d117d083e6328033149e081e3ff87b310b21b1a0d2c05902fa29840d2820f055a0ac410382790436087411b816d0a6214a42b18559099a0b0c4fc8fa718860c7c21086d0949f0bac02c8c650066293c36b880f190a1f0a527c03317760bac19f81dd149e11f47274c85867e38ba640c2eb1e7d31ce0238c65962e0112630c33f03ba28225f3c05917ce316e45b847d11692f9e0188be70c96221c6018c5985de3cfa5f3c03117ce30ee02c8f6e97cf00c402c8409002e2f9c5bcc47d111110260c482ef09be2ef4295858d089a1022047c86f16f2023a600c48110e12de625b8b1e96630d1c18b408f811e2cc45bc4bc185de1692598cf87163d023e0478b3116f335644384b31801232ac58fc87b162311f443c408f90da21dc362833f0ffa21cc047887116222c7c31e8b310f622dc669085611486076c5f14b318d8a1e9c740873304d200647694b1f8022391a047c86d0d8a0cfc4398b170f6204ec588808f0c7a00a45a581db1802166443a4b1190da3e64435801d1779101619381d5037e41246eb8405145d2b8626f84dd000215cc29e84f316e12a3643c83e91201298e0928b1e94773bb44ee8bc8942b01d438c88a69417118c80249fb803a31924f1c33314291d860eb87608ccb19944418885045a221a026c04d007a3d42491c1251dd1) (ReplayFast.packedGroup 6 0x1261cb8aa4801b01e4024800d00e6029c44d8643025e1eda053c0a70c8a40dc40282ed11061b3427f887100b237d445740a783ba029c00b8b0d0bf6227431340a7814e074469a889d03db0bb42fb40a7814e189a0eec4ff03ba005c1768d3513e5029e1768d350f4101ce43f888100e621ac02c8f9c80e7220427f80a6801b012403c800d10fe190c00b82ed1106169426786cb072e13b401c822513ae21ba006c00d00e607b4039824f007e07760ee863c849f0bb400b803f177a0cfc4eb86c480e73e7c02c8220801b0aec0358039001a003c0398627007e18f426e805903ae14f460f864e80e701cc15d806b0072003400782d505da00fc03885a5072e09341f88498844b093c2568b3e80e70aec0358039001a003c3ff84dd0a7a01cc110c03f10d501ce02c8cfd111501266d88079009201ca0e8cb0d03a107b632286cd206e03c20e8c6210d5e03c61768882814f18fc363849f0f6501ce25b820f096e029c03980f1025f005c1768d3481e312dc075c4810f85029e25b8f9c809312dc03c80a7009203ac07880730c8903c600b8ed681d70cfc07540498c7e1b1c01f886b0092275a075c0770d9902d631f86c7067e076c03340a7825e0d1c01c813f1d1a2a0410181ed04e6299a046c237158901e60758079016a228404680a70f7e114c0b58cb701e221da093c1d50bb103c601488bf057e03c414c8c3f188228d46a983a913d611f41348a05118103c615f84df0ae603c43a08c3f146a354c1d489e881e315f419a901303a60744000850509a613d445f85f10be60afc0928d911aa6390c1c089f70176087c129822501e2086c153826907562882053cfbd01d502360758079016a228432584d902d63ef42af887700221efc1ff83a909be36ac51590130ae61b4c1998335039e07440e9830f063e029c0938741071e3e341bd808d1165049e45f80010a0a133c27685f301de2a2c45983e305a60e0472f84c101760e6c1108126814f00140018ebd014d157e00887bf07fe0ea46d586d309ff00ec7dd44d981d601e4229c25505850ffe1be837f146a0e041cb8e5f0e8103ae03c80eb11550f267fb88aa81d73fdc03cc079079214e407582fd02961cca075ccb701d50f260758079016a0b5465b886f00e218bc7c68b2d0e71092636284a70dad052e00c851e81d701e405a80eb02960bf419b8249072e0dfc1d483110ae60d3c26f4249934a0d3c2af414b8c86052c0b58fbd0f6e3eec125821d007609a46b686ca82970b540a540eb80f203ac12482fd1f7a114c1d4837f072e0ffc1e4806904d239e2229c337062215cc20b863d163a1cca20bc337062215ac4d38f29145a26821ffc17b05aa0e5c5a283c907a709a473d43c982f60e044d28561136206d40eb863d0f62397c399424980f203ac17e841681d701e405a82d50c8603ac0a5c86f00e23e341e9873881d701e405a8fbb1a0607341ff824b0076124c10e86cb04c209a411a85ed203d024e00985a880f3216419b80b501d6136403c820d196e21c40eb88c3182a0f8c50a88ae80f30cdc4dc86cd03b6092443880790f7221543ea86bb09b615cc2cf84ff07360c3422980930792129c0a54079937201e436644d9866e32dc26c820d156e0ec42b5856f1366144c69088030f6209347408269021204e47bb880c89b313644dc8d591a7a0e7426d8d1a89b300a415b80330b5a0e661268e811a2209a445c8f2907320ebc36b40eb90b202d4075864509b221c467588a707c6230e19b862f139a158c18f82db05d20b3c456c00f13ad136601f87b9049208341258fbb043a00ec1348d6d0d9909264568f7f1ff104be097824881d7216419b80b5118603ac504820d156e0ec46a0856b13aa26cc4d3839d05b6188426c87b09413356469e839d157e2c1427149f393ae1ec2075c33713e608341d889d5072e03ac740880304d2285c36244d9809639ba075c039049a3a040758269027213624fcc4db0dad22e636288b910f527ce68884e29187216405a88c3041a0ec45b489d491873dfc27148b9875e285a124c249027e392c72c4859816a216444d489d867e2dc2048ca4d0121216605a8d4880930cfc0eb87d50d76159427f82db009202421e9c01313ad019e00880ab00cd01e615f8337181e355c0148ec70b5214f400c8b290e7601e41e9480d820e1cca2d4c9ef0b522ef2403c325003227ba3e0cbf71b1d17560088bc087870e3c54d40b5816a00b44038a9504960f0c2ea821d1f1a10b41348e53072e1f0480f8b8e900f02d416a830b00e20fc41f18cc51f1a1c76271820e847f279432640b5816a0adc1e183e30496340c636823f19bd02d605a830b056e0b5403883e30e3a0fc41ef8cc5084e1f04257880710f61d1435e88bc900f201c0eb8c00900f120439d88050c8a004c760471d85aa0c2c03880b5096e1c743e0cdf711551c76257871d10f62794327471d895e0e0c60044af87c600a4182903287070d3c4eb419587e2301466b8e81093a337205ac383032a12bc1f18383056e0fc47de83df198a109c05a87411172202c4608b2d037e14f455140b587e20adc1f183df084e331405a871d0b063bf41a7873d93ae1ccc43a8b2d037e14f4551887a8e3b1b1434f86d10d7b075c33240b58b0602d443d88590f8502d60ed833f04c609ac29b8d6d016a1ec22c1c7fd08121c72257c2d50616)) (q (ReplayFast.packedGroup 6 0x1f02078c2eb05da19ea01ac109009a112c006803510da271c4eb403588960034084804d02d60954400824309fe1b2415181db024222341ab833b007e1ed46f8813b001e03c42ec803503e2080c15981911a650486026873718620e04090417b970e2e220b5c109009a112c006859682ab0134295412f824a041c57f8ee8821304240b588710e7607740d041098212077471d89d68213112c097817b034e07740aa822103da081c4358b5b02121b1419d8b32844307b4103886b16b6042474983a9076208340348277023e0a4c2594207806e3eea0f6c0371f7621ba0aac15503ba21244eb415583ba069c225817b025e05547ec886b021218f478681ed013621ca0aac1dd034e112c0bd812f07fa081c42482b902aa21ac084863d1e1a17d44398a5710e9081e7ec886e83bb112c097841d03b907ce35d89dd1dd90776225812f02d607740bd8315034e0e0c0f6c6c510de18f443a833b1f590776225812f03a30ff41a5416b889605aa0d6c13b09f5069e225817b025e12dc02c8629035a069c36288710ffa07bc08481db05fe1ec40a1813b0726176a0d6c44b025e34ac0bd41a7889604bc0bd842d0825068644081958042275a0bdc4e30e7605ac204887082d73f640974155807a3eea097c00d024f353c4474121807e092c65b87b50432069c3204119876a391428b8106822b06fc44f41098e660e1443540f18e6e004c32040d581de03545d485cc81d7006439c40c786462f5a03cca151135018e00c874480973bfc148400d80f20b54006804b00c609544058fbd0f7e031c36982a3027603ac4508357067228c45f88c031d1e21dc0f7812681d70164655887700123eea063c887003a3e1c4508ae7110d03163ea88550aca2052046c5650ae6156c16c40638586012e006807905aa012c185833701d60d5c031808d04aa05ac1518539018e076c06281ef15ea1ec2062c079001a012c0758063011a031c185825502d614e406280f1003a37c2078c17b07020cdc00e826513961eec07887bc818f14e4362851f196e17ea062c7b310d61b1c6618d6c811b03ac031804b001a01e4062808d049206b458840c5818a11dc0ed817b07020cdc18587b311162f4c0b58cb71f76340c125863f0012087c10e85cd04d21cd450b8b51018e2b22062c6c7196e007406285f681e30fd478b408d90f602345af841681d7012c19b800d00f213fc29c886b003a15f2062c2ed0401012e03c804b018a309c07586cb01e2190c4eb8cb710dd03ae4eb84ff10dd0316025801d0096003415e80eb018a016421683b91862313c1c08397014e1b145038d7f0d9e3b8436840c581d6003403180c50212046408a833f024213f4097839706fe0dec24b89d70ff904be26d8cb70ff9048608c81550f4104563588df5196e1b12084c06d077609541bf8397022a2e3a062c06301d6012c00680c5085a0ee46278397014e0422062c0c502320484097833f09fa3b5c313412f9f6a17da090c6210f421abc19f826315ae351a08cc80f0dae3a5c3e140c580da0eec1be837f07020e5c0628115a03e09a4090821c818b03142fb410983da1692075c04b001a0af403c82d500d63e1c07581090c1232dc03885831dce1cf2084c00d009613fc4eb8fb50c7903ae03582bd07760df40758609072903ae1dd837f072e0df41c08f8701d611f454782ed0c9903de16482df063e0ccc18b40eb8c9e03161768a8e816b0dfc05a837c817b01ac4e140b5872e03da053cb65203d012e006807910fe018c053800f00962f143638cb710d6081c26d83bb16b9012e43f804b1765029e43f87b3014e1b1c7c38bb2814f0cfc27e87ff00da0eec1bf839707a6407a039c3971ac9018e7de800c80973e1c05a4049857a0eec062837c801b0f2400680790092220465b85c310e10126024800d00f2012c0318337025e34f2031c063073a11fc65b8073001e228c2408bc5011a016443c408d93f221ea039c9d710f1018e3db8cb70f620164075404b8f660e74025887f090227544d2888b076215943ff8a13150608dc4d08cb710d5012e3d9839d196e21ac26d86c7115a2f12024c07900922204025803f10e2018c44d83370c5e27342b182db0582275a031c87103ae201402c801d1d8222ba025c04900f22204031803f10e2012c3668ebf1e91012e19b804b0ac214b44d2808d1341018e024800d00660b5444d8a91004a00fc0ca806280930124185800d00f200fc039820d156e0ec42b4856f19ae093474085050a26087c1348803021221ac09c8f771d061ccc5ad80ed070a02f2039c079001a012401f803300e60e6407a833700660b5409f8069014e012c29781191eee15841cb84cb04762d0c15a82e903423e62039c03f00e634442408745004216ba053c0f5027e14bc5758f76809301e4024803f10de075c7408269184e28a2024c00d05760b5401f824d1d0201c40ca802515ba2f1408a400d801a01e4443864b05da300c45584df0ab6302c45f400d80f2003402480a7066e2cf43228621025f007456340a7866e22043d98b49158d0126024800d167a32f2025c9b10ada0c441d481f304d209dc0da81d710e20ebc43d4049801a0cdc1858079110218fc024820d156e35042b589b3134e0b6c0258e6f0441012603c800d016a0124039c86b11023444740888b04d20ebc7944049827e0cdc0248b491585) (ReplayFast.packedGroup 6 0x79c36382eb07ee11ac8288e6d06ba0e5c1798c5683cf010c02786cd009a079c36441a58086013c36680c5009a1b24006842900161b1402c8c190da20af45258b6f075229dc0f58ab90961035e2c78ab2818b010c5c74091809a0af4062407b86660ec46d0404f9aa2010e021804f00f6223c04881dd0082226c1fc873b0572002c43880d7115e10a451b8a1500ea2cdc1f08d8b110236b445440d78086013c0d24091808601ec027888f001621c406b809083e7007457640d780b2226c50a809b11523e2c0ea80d711020c840f988ab193239b415a8429096211c413489e31541035e02c889b142a00b43d48b6311560c7c0f9404f809e002c6ac404f80f6353c027847f137e2222027c4e300b23524271804f006a3fdc1fc884708522cdc41c8e50809f013c271800b08fe22fc06b8315067615cc2c888ba809f085c01684e300b22d8c18f83e305ee0fcc005804f06b216842468a83041a341423f80d70ae5085e271800b1cda15fc1a48204832727145198c5080f7010c00580910326085c438805904ba3afc03d425d801a016444d84491429085e0058d590016085c19c847f01ae21542b283730a95096e23f88ba842f024402c8d488327024400680430016064c438805911361ea450a4193801602440aa800d04b60e5c23f854b01ae15920aac2b7001a0b5456a807081af1f5443c409180861c72046cd470156024203dc88111361c944544043809a064c005886d02aa075402181ef0119010e026819302aa0954400836d00f6002c4368b1700860af43d48a4b04b60e5c06b4155832605520e6c329207d064e00681cd08560c2c03d804d0016064a107ceaf0ae5079e00683e71f410736006807b009a0af400583f7108e073412d87a914960e5c03883d916dd07360e6807704cd0736005807b001a0fdc423886f10f211f443d825b203a331a0c9cccf00e105560268596818b31f4038407b809a002c03d800d112a07bc0ed815511320236006804d112a002c4368059111a0cec1ab836d1f7a326412a804302822bd4400407b809a023443e800b00f6224c436819300b2223419082bd14960fdc1b68b1716fa2814021880104d204ec0624193809a023444c804d0a560236005808d162e01ec15e8a4b140a09a41fb8b7d032601dc02c8c1d00be1aec5b785150a1d064e03d82bd1496281413483f716fa1ec43fe813b03262704437419380f621d443582bd14960c84062cdd107522dba046c00b163e1aec0468e051115023623e8e05111101ee1fb804d06da01ec436889708fa22647b8846b07460ccc021804d03aa0af45be86bb10ae200203dc2bd18fa108c1fb804d00f63dc4235839706660d7416f84570ac2073c4d8807113a63f740da407b857a31f46688431009a01c403b887b08fa2a3203bc339018900fe3ea83828017002c1e1803f0d9a3f64364800d042e01da01fc00b07860134364800d042e2e3a005c24b1fb20f0c005800d047608741348e8f0c8222540088ed28017002c1e1821709c6083a005c00b0786013401f800d112a08ec61f8a352012225c1b68043009a0ea40ed807b100204ec29d84fb11320ee4446407b809a095423e8898807f002c1fd824b1a060734130400b83260f0c00586cd0d8e01343648cb71f6e17da005c193078600fc0058881009a21f2021c7b9009a1ed2005c00b003a092c1e18193007e010c10e8269009a0eca005c03f0015010e7ec888e8017064c1e18fbb0086223c7dd804303ce223465b801d0c82002c805889319a23f2c4a9403f849600fc0c983c3001a01ec3dc87b3196e08740f38b0d0c4209a43db82ed0672023427884e1036a073c689817d18bd01ee1e1807b001a085c5d9407b8496064c1e1807b06720e9c10e8cb704d20074739839880f7003416a807b03ce0e2203dc25d001a085c452808704d604ec65b801d0c8634bc50f807b1a1d09760068cb704ba408432282ed196e1914125821d04d2007451481cf1a2605f402b425d913632dc7db864283270f0c6a88193001a0974006824b1f760874021801d04d20ece76988948327064c1b683a785aa0e2601f83a71ca5064e209819304bb3f6443e4193842e092c7dd8cb70432087463f80430c8200741348899076620040008a2904e613ac0e78d1302fa097415a819307122242209c03f1fb21ed2107c3c3041d0ffe37d847d0df10b6637a8c810e1d0986130849284cb32c424a426184c208d47c68cb083cf092c10e8217039a340c16c826504f2079c4cf8aa71a250ebe1d782188793008c60b43c3803617121d7c21d043e09a46b443aba03a2dba1cdc3390b550e6600684df176228a44f78573011a06dc0e783210c8e2ac432443838ab640921a5c3250ba50d1e19c8fac818704ec19c81db09f62f8c1d48a4306fe158452a4025804a030a19ac3390b210c7619f8b7a85b33cdc13242c38856109c4cc42a79e9a32e462842a3865a0f0a149c2691b85099615d83fb14bd098e1eb8c3e84a71a24176892a849f1a4c176893484930ed40834243864e076c50540578156015a061c01b018502d61dd80b4847700d444a418b96820bbc0c54225962a19c2110c3370b51081e2148457097e15d2101cc6718222ee20f8c3370b2107b61918d0e83bb00d445541a788fe258a0d0c47f0d3906461938d0e82d7109c18e412181de308c5aa410984d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c1f4802b02a20054230804d1fca242c1198f8b17563c7c8178e6d056a110c73444238846126c248849b01ce108c530849f805605444b781bf064e08cc1b4449b8846126c07383e9005600541198f8b1e3e40bc10c8e69079a0ad424f80771f7a26b437780fb126e3c4453c449f802a039c1f4842309363e2c817802b046608641e682b51e3e39a45d584439cfa08641e6823704d205a47de8da301f6065c0af81b7152e06cc59d8a7d0a7a3f144ee84430145126e07383e9002a08cc7c5902f1cda3dd415a86eb135a114c48f44238936108c23080e70a860f941f481511306264c119801d1b6e2ab46cf449b8846118407383e507d225ac4ba89710466086412687e3092f0e7463a442381ce1184211832307d20f9423f8d95092b00ac4bf8233175606fc0a682690a6a06ca234c469090b0bac5eb446992fe06fc74c442388fe118407383e507d200ac2118233175605f40af8a97135a29f44b4446181ce054400a823317562ab4134845708fe3c8c49089eb1fcd115e00a8bab04ea08cc7c58e6d1eea26b415a86ed1252114e0f28a7c889315644ee8390888f292c49e442392ce259421182eb0459108e4b282e712d1104e7758bc8881b039c1f48b6e87f3075471c4391803a0c8c5da43899792158c4ee858a847f039c1f48f8b047e072a046c33f011903360c482f101990da600e814d00010d261fb8c5685e7075c19b8bda85cf0bac1fb82db046e28f424983970936111c67c42db82da2aa42948397099a212a11fc20b0681088e00b89a280f310a45cb846902cd005600a871900f230fc1f58f8d005a0e3c542804300f61c6402682f32056281410a89ac80f70d347888f45059901e600a871900f6107c02c8043024e2b6403c80150e32107c02c807b024e11fc451804315b20afc1118d5d1b263fa41928e5b117d088e00a8719083e01ec093847f14a6071c11f88be8267075c70e407b802a1c6415f82b702d204cc20f8059001a10a46678155142a3e2c23f8a4b1cda0fdc64c856707ce361415a828d03ca083403d845e830313845098dfa82df0fac19b8bc90ac6277416d8ec3177104ce38c841f008504461cb8a10821b07147b34015802a2f2c0888015187e0f9c09983e307aa0e3c1be8263005a0adc0b785ef204616b46168113021a087410d8237043e0df41bd8397075201340b4818100e2088c174835b06d2028c1b381cf08aa14cc179864111220e444494181872e01347e9818104460ba41ad83690146073c2998f311675088e166831f06ca0d6418789af0145060600d8f910cf505be00a838f06fa04cc0888fb9078d0446099801502d205bc2f78117022105be0998015071e30fc1f1837d075200b418182cd063e010c0c0816f061d06060218349037206045178c2e8267005413182e7002a05a41c7802d06d604ca088c38f009a00b40228c2d044601bc088837c8267312c1c7804d005a30e451a8c2d008a088c0998bf914e90dae181832905990d264b8847d12e50b9e1948c9a85cb25b40fbc4811cc9013e240804e802b107c0fb871d002a0b9420e82e70fd50b96240847f132e0b9c4ce4015818a00520fbc0151dce0b9400a871d07ce0d241f8836b12da1fac0eb81f70a6e3b321b5c48108fe26744be801b0b5d0d2615b8c7c85cb0dac1a482e51bc226f21a4c71d1a622b641a4436b802a1c7420984e905ca0c7c062847f128e258c4af89df1ddd03161f382b719a1005620f871d018a0dac00a8ff10e3a03141b583fb002b06ec00a8efd08463bf41fc4015871200521b5c0c50e3a0dac7f883e30376103418284e91dfa0c7c38481d51c26375c0be84611d45103652e904686d70fec39581bb090211fc1d3869d1d362672062c36b018a1c742068ff10e3a03141b583fb081b103420e81811c261c244dc844916a51036240847f12fa265c0c08e130e2e26e426a882a86d7031438e840d1fe200561b59047002a20ca206c3fb0713120423f869d161e265a0d3c481034d095e35c830e818b0e242748365060a1c7401680c5006226e4030825702fa10347f8844989aa25b2206c3fb090211fc4be801b1b6d031606283898e3a10341c48ff1208e0b8e0bf8832818b13a418f82e30f4e112406287088893120423f87fb12c625f45608716882f105c70443498e123c9c82342e39c361c741a482e3104a1072211c41d030228bc384441d930611f44c2441784d2338c10e42e386921c74209803705f211fc240899b12fa265c1fe81811e5a1214171899d06aa1c5a209c71d081b11fc24084110d390fee23f901087f306ec23f8481132e3fd438b43499c3600b456c8b6307e60b941f182b707be10bc78d8363191e0d2422d43d987d62f2419b856313ba0c3439882da87870cbc1808a98821708dc1fb818905de042c59343b387d6067c20643a78856333a1ccc31f18d10b2e02682ca8713006c59c426584ca0862075c01b01d5015e008805682af006c0ab4373803a2fa214cc01b05310d7600d89c68693002c7a5423b801a08ea05ec2bb0179096615e8258838f01340e342f3801a2252130c87104bb13fc00541e780462a1a0d2c1bf1911031628c8042809f11fc4cb404380861b5402786cd009a1b2400682bd034a31f436781e70d8e031434f8f93042f3aec2ad40c58086013c36682bd018a0134364800d034a31f4367800b0d8a) (ReplayFast.packedGroup 6 0x10ac5d241139ec2275c5d34045809a05a4089804500de2d2a089c05b02d2084420a84e30436087c026827109fe0e041be83a902f60134089826b0a4105ee4ae8677129205ec4ab44e388ae0a6c15482ad09c608641ea8418882b084402d8e551e320af41f28a9f1f0210bc10f822f091e105410e448f87ca12341238fcf0a5d1056134811284e3208c48589110b8e245a089c04d09fe0e041be83a90a42288408987748423016c72a8f19072e3d840b48415091e0f542718457028a086c11782b51ec22b0c199821104e2275c2d287ef0fae0bc43124271843a08dc28b89d70a5609c228bc21d046e145c4eb8270891f10541cb82bd02d23e041178419055a09e40a2821d091e0f7c2178ad30423079410880a28833072c5c28162882b39541cb82bd07ca0fc454f8f81085e08bc20a8279056a08740cc84710831105615e8a9f085e0fc412381e9043a124c1348414848b0914420452f88de169a22bc279055e09e411784568a57275c26f83830f1d14664eb8fb70c31145e10d821f043a08dc4eb80d509be0e0c347451588fa245a20ac3e517622b0c19981b708b610540b1450f8ece11f43b245018cd611f433644ff809a136426d85cd0cbe19bc339801d0be9138e15584e284e709cc64b44fd894e265227dc7810fca173434044f18fee173434b44eb88de2892274c3f709c7091c62b44db8eea11f43b944d98fc211f43ef44d5929211f44a344cd803a00643b244cb80321e2a182c05b0996006415b805b0eee1e2c0b78304899700643b544c1803a00643ac44bf804e067c6e08a92831f06fc192818e893f007400c875c887b0ca416942d9887a0b6212fc027033e31bc211825f01f102760188069013a04fc69944978e161bbc7c98710865b00643b443058032292c3c342d9804e067c549830518ba2ad4030428f949620ea142c31f14010a0e25289e8845b0624177822c81d3187c3d14039807203a2137ca4b10c9093e52587f8826b04e409040678676019a088c1e915bd043e0018005138a0c942c881cf18922e0207ac427065a31a2028c1d700a103360028caa80a306fc8248afd00a23e92060c6331ec618da04ac50913ed016e04a8135009a00540668f5b002a04d404a80e7019a03045d5823304320a6c11b8269057a00ac7ba8bb71db618247dc810f04f203d41418da302be05f402d816d0a5a26c40da81cf02210336060809501ce0fa41198135009a033400e8f7507fe3b6c7dc8521022625748058948822711f44a385c712b503360608095175608cc10c829b046e039c1f283e904d204d40158015022609e414282830192057c07a817d00b6368c0b685310a5a15644d88f75036a03340e78edb0223028c19981111e310336066847d003a0b62089c0950466086401583cd01822eac14d80e707ca0fa413481351f7209bc15a819702be06dc7ba81b30a7a1564066847d0e1e283438940cd8e22283438640c1812a039c5d58269009a00540a880cd0182197c3e08fe48183033409a809501ce2eac1198219053605a401583e5079a115c13c823704d200540a88f7319aa044c1bf8397049e11f433680c11269093e7f38d5d0cd6363c4d48ada819b04d404a80e7175608cc10c829b02d200ac1f283cd08ae09e411b804d002a335c66a8113049e0a3c0668f6c892b11f433b428f851e11f44ab424f86fa0e041bf83971e0e007454782ed049e11f4348445785620a0c6ba444388561032211c16318ba2ad402e440d857a29121b4c32118a615542ab89b30ada07845af830e86a30d8c22d41f788fa20fa067c2bd153d025609a802b002a08cc10c821b046e09a46238f891eba3ab41ea83d707d23dcc04a848108fe0fec206871706a207dc19181bf06d1025609a802b0466086410d8c47046e09a475680151eba0a6c7c48709083a03348238edb012a0b9413c82b1019e0e04718440d826a120423f83fb009e258c24b87fa851f05446f680e682cf08cc15d802b051e27fc07a810f02cd0a3e15d8add00da0a3a11fc26b076a27d209ac135047e0ee4206423f805604d41198219096e3e2c73483cd08ae00ac07383e907ca04d41198f75088608fc5d582690846125423f8703064e130224ac6f90e22010419383f914161c52221c23f01ce04d45d582690466086425b8f8b1eea0f941f4802b1cd20f3422184579db602f407d444388460bac2218703141a2fbc6c7444388fe3f6c38844238d6e1c0211fc015026a08cc22b847f1eea26b43768631127904d624a804d0886108c07383e9005608cc7c58bab1e3e40bc10c8e69026a09a41e689ed056a0e0424f84bf032e057c54b823f1c62251400e8dee897f013433786730a022ddc4f5449f81ce110c24a8233043208dc01580cd0922127a24ac4430846039c0158233175608645568269046e125406684bf01ce0c8c01582331f162eac13a8219079a0ad473e823704d22ab41f483d50996065c0af81b7152e08fc266847f167627d40eb83b110c9133611b8b3b14a2075c0998333186e2532265c4cb08fe36d431c44cb8d0a13060df8d8f029a14d225fc02b01ce110c1198219046e2ab45d58269092a03347c58275079a0ad41f48af9032e057c54b823f095b126c23f89ad12f1126e4d68968819b2b6c0668530892b0f941f4815108c20c8c24a847f1326367c1d889ea88c336744b244438846)) (q (ReplayFast.packedGroup 6 0xe7a0a9c07700ca016c26984f51b2204bc1f481e10ddd019615e805b18de067c5498045043e06dc03281528177007405d42c3885a2a7a05dc01900b602ec079875a8177006401380bb00b60b0c3b1862f07120cdc4ee83e90b2235ea161c05b00ee2f7c0f0c03102c304bc1f4902f1722009c72a8a0f056a03e40cb8c78825f0af452540bb857a016c1f2804500321d8c31783890ac61d6c7c38c4f17be02e61cb8ea4811b00e4013805b011a02e405d80e508fa29843c940e582a2137c68e8fef14c2159418f8327064614242898a6302c2087c1cb821b1f020b7c13483d712de0ccc60481068177016c1f28c6f033e2a4c10f81b708fa019415e89d709221e741088780817300e4046805b017211f43b340b9804e0af459689d701722f1405d40c1836e019205dc6bb176d02e67f7851305c202e42df893e8173134c27a8d9108fa3b6449d4065824a3fbc11484d30a120ba427a80650171023602d847d1af100e601c805b1ec2013405d808d0c5a20f4026805b0e46208c15e838d0182011441b88451719030602689d71075023605d803900b63d8407280c1011a023e42d808f07721244043408d857a011431c82ed10ca075c063808d010e3e1c36040c1807202ec072805b1ec201340608b2105860c6c097839703c215742a98d4d0e5a07f4394431b80b63d8401c80bb01ca0304161831b0e520624173431b9a9a15544d98b0103c10b0e0268b210c0e18cc622808f0aae0ea41dc856d1c8a021a060c40307ca0304176812f072e07842ae8553058e0b141c083231862021a097c37f189e0ea41af80868183275c06040e580b63d8431582bd019a011441482ef03120af40228e5505b608dc1a440cd93ae20b205dc03900b63d8402680bb025e03340728773163a13742b9855b0a620b0c026895507223a9c4a38f870df10b0e4eb804d057a01144af41bd89ea3642066c039017604bc02d8f61009a06f4066831b058601343b68843046e100218dc04d00b60af402282c393ae1dc2066c04d02a20e344eb84d71a3e14241618d7f1c62298c4a980cd12850b0e26b8509071a013415e83e5008a38c45318945019b087c06641bd825e016c026860f071a01345968e310d7619bc7c385fc825f016c7b0804d057a197c3ac8b2d13ae14c44898045121e211456d40bb8072016c7b0812f01763ed40de42718f221dfc124c3b9011d08a626b85a50a120e5c0b041bd857a137c0de804507061a420dec9d70d3104f64eb893c825f00e402d8f6101763ed415e805b025e04f430a804513ae186209ec08f07721244308412f89be0e344eb84d71e7e0e0c284812f1afe27dc718868d043e03c41f480cc825f0af41f2804513ee38c410f867d019b03347c040bb8072016c7b080bb025e04f40a9c9d70ec504f602d82bd008a054c3af412f807202ec02d8f6109be275c26b85650a1204bc0b0839705ba175409e893082c304941bd837f07020ea405f8aff144104f65c882bd05de3b644978a6d0f8104be4eb82bd07ca011409783f11d5104be26984f5126e36441df891e8177016c7b0860d13ae19a405d866101e70ee472b40bb89a613d42be8d91066611ac333404587ca16f201cc04d0072148401c805b1ec201140268963009a016c072877304d6054426b8a29176214240e981d5024a28840de8a1f07520eb41bf837d072e0e0472f80bb017e04f407982290a3503960268674808b016c7b0804513ae013415e805b08fa19dc3ba8961071a35fc68f895d18fa255a022c04d0a2900e602d8f61007201140728fb50c71039602d8f611f6a11f431d4045807220bc01c847d106100e6022805b1ec200e409780e500b63ed430d40e5825e016c7b084df13ae137426985650a7a144412480e51f6a1a72072c003000a09ac0b081e1072e0dfc07283a9143909262698511099e13b426e853d09be156c2b289d7057a09243fd869d133a2a2c7a68d6119a2266a124c00504d605840f08397202e0dfa0b0c26b049228846c7867f07520b0c18d412f80b63d8402d812f1f6a3daa097c2bd09be275c79f838305da11f41c6869b0d263acc6bf83e518fa08444bb403980b600e43b28045000a00e4097805b1ec2137429e8941024a09ac60f8e0b143e073c3798139155d04be02d8f6113ae137426985110d761d9433589410fb224f4379812f04d609241d48ccb124100e602d850f02c2016c7b0837109ae142426e847d0d761bd4126803882c3016c7b0816909ba135c28785310a1209c410f821b043209a411b8bb102da06dc0be81610c461404092848b19fd09c623e850112461f6a089c38d0a1501167de804507d23e0410f805b1ec20134089827107fe1e943168723164a20f21ffc4d713ae1424026841514c60ffc3ef4415809a0af4668877087ff04945318ee90ce909c641187d30cbe248c3ac4113808a0fa47c0821f00b63d8408982bd09ae275c79f850905da3dac668869914c615c2089c3e900b63d847d08df9174d0116026804500b63d84089901507fd044e7b0811309ba3cfc35d82ed0c0611f43004113a02a2eda022c04500b63d840898271009a275c4b0847d12bd044e022805b02d2044c2718271082a086c10c829b08ad138e02d82bd07ca3e041088415843e3d844eb84d71f6e14642b885091f2e27da089c04500b6044c138c42b18d60d4c1b18a7e8423) (ReplayFast.packedGroup 6 0x30664381e30812153204ac095007e021c01c802f02de15c205cc72d0c6e17347de87aa812b00fc043809500720fac15e805b018201dc3608cd1005e0fac72180b90e5e3e0410f83810c7217347de87ac818300fc04a8039005e0fac7c0822b045e087c721838100b63ef427480f9056a030411fc3031cfd03062a6847d0c7617343d74095807e00e402d8095074e0304397840910c9030602d803f01820eda04ac03f007200bc0438095047e05bc43240c1807e030420481e2847f00fc01c802f010e05bc0f1c47d10cd030601c809587de00bc1f58f81045608bc060821d048e023615a819908e2289201fc039007e0234047c02f07d63e04115822f19320ad40e28e17065e2962046c039007e023c0f183eb005e390c1c08f81043e08fc074805b0456025404687790efa06fc0c084631f4a167c236817d03123ef4352861101f209e204ac1e307d600bc7c0823f00b608ac117816f00ee1e543548c991f7a0ad407c8281005e05bc02d8bfd0522025214ec58d0b2a102c2418ab2811f00e401f823f0f5203a4066805b011e1df44f28610811f08fc3d4802f019a016c04a808f02de1e54148c325037e2f543e084d30ae613d47974281832e09e6018842281cb00c464c80e483c70af40a9c3eb149500fe01c802f07d63e0410f8e430702016c13c815304f200e41f5803f04e2016c12481e3190e1e6a13cc03907d600fc138805b08fa08fc3cc81bf02c2321c3ce4161807200bc1f58f81045e3e940b089aa84e300bc14883671d69078e01c802f07d63e041178cfd0a6e269c73789a102c305f411b8c211c92087206bc02f03c500fe01c802f07d63e0410f8e430702016c01f815300b600e401783eb1c860e047c0821f007e058415e80d7049205bc668879a849300e411fc02f07d6078e72181e187023e0410f806482c301943bf40d7805e0fac7c0821f1c860e0402d80650b8e1e5a05cc031005e0fac7c0822b045e078201fc03f007200bc1f58f81043e390c1c082bd00b602e423e81e302c2019406b41e380ca1e020b0c02f07d63e04115822f043e390c1c0805b00ca01dc0b786ad02c21e720f0c4e901cb3ef407241619f7a00c427480e581f20ad40cb8422817300e401783eb1f02087c7218381057a016c05c847d00ca1e0406bc16f19a21e7205cc03f007200bc1f58f81045e087c721838100b605a420c82ad08ae087411b847d00ca18743c987810f320bbc56d8c330a52120c06b403f807200bc1f58f81043e390c1c0805b017200fc072815380ca1e7a072c0650f2e171c3bf40cd87d60b640198098807f00e401783eb1f02087c721838100b602e423e80650f02016c3cc81bf007200bc1f58f81045e05bc3ce80c1043a08dc59d81cf005e0fac01f40c1805e0fac13c829d007d02e601783c2812b00bc02d816f0c31023e017805b02de2ff2046c77b00cb02547f7403f86020b3c1ac83508073016c0328039007e021c079804d0a4100fe0268823107a016c391838d07420ea472b403980ca00e401382bd00b600fc41784cd011a023c1f2804510ca078c1c48086811b00e4032803f00b61334013808d010e2f142d9408d8072019401f882f00b60c2c03b83231e321b041cb8031139e21940468d9510b5023615e83e518fa3ef412f403f80ca00e402d808d007e12440798086807f00e4032808d0922021c0138bc5003a02e423e86c3007e217205cc01d057a0f94108847d13ae219a046c2bd00b61c8400c85bb019a01140468161010d023615e85bb00b61c8400c80cd008a01dc0f086b480cb00e4013804d00b60194260808d122a1dcc05c896315ce03cc4a340b984d604644a38bc51bc61be2046c05b009a019401c808d0172030424880f30ed1030602d804d098202341c68027009a3fbc4eb8d7f0a12144c531821f04363e0413483e9020e2c6c14089588173019402d804d017202ee23e8774817300e4032808d00b601342608027071a01347f78d7f0a12298c10f8f8107d211f44ae408d80b6013423e8917011a03cc485408d809a016c260847d122e1d640a8804d057a275c269891309ea36447f28a4a80cb00e402d8065099a023405d80b9018209c40f1877e8183016c19180c11b2a1e42060c027057a016c1f2804507121e6a05cc05b099a08a417580b915ce03cc4b840bb80720194046805b099a04f405d80f3124102ee02d84cd0eca134c27a808d02a236447f3812e811b016c2668027011a02ec3cf80c10efe2f1461586aa8183016c2668027011a02ec3cf830b06463c646f9823f072e15ac0db89b3152633e43c840bb804e137c59683830a7a2b9c05c899712e2382c5e2870c817331bc0cf8a93043e0302046c9410eca09ac5968a210d760ed43798bc51241019601c802700b6023405d806502a6039457382c3049218bc2b185591ef61de47c38c4f01721a9a124c78f04921df2161c05b03c6275c3be41e3857a0b0a0a9c0bb004e0af402d804501ca2b9c0a9816183c605820a9c2bd008a29843bc40658072023405d805b00ca054c4eb80f3123d054e013805b02a2054c3b1862f07120cdc4ee83e90b221cfa0a9c077004e0af411489d709a60ba437884f514f2364449b8e551932110475440658072023405d805b02a603cc05d806500b61d6c596805b0d760784375415380ca016c03b815303c21a8a16fc2b5038a))) (q (q (ReplayFast.packedGroup 6 0x133c5d8850909da10fa01fc039007e0b92070c02f07d637e201fc03f005e0f641f582b701c203c423f80e081f311fc078c48119a22672070c03f005e0f641f582b7007202e666887ea807f00e402d803f05ca01dc5a9847f09020fec677879e80ef0e94070878b09960d0c4c5403f807e00e44dc8076807f00e402d803f017103960728b52807f00fc02d808d00720f0415b8a7b00ef0b94078802f07d601dc15040f1805e0fac01c80770e1100fe01c805b007e02e617280b91056039623f83fb027a36da070c26b076a171c51087848173411c5a9801105223fc2046c02f07d639dc5a6403f8072016c1e0803f012a04dc045403f805e0fac134803f0702390a01fc02f07d63e0410f8039007d022e10e811f023a091c034814880ef022c35d403f80b600fc30287e909022ec40df87f6807f016c01f80770f1212043cf407788fe35ba01fc5cd00322ec40df8685090213c201cc05b0072025401f8277077a2e8c73d813702c100fe01c805b011a03940468077017200e401f83e9012a009c7c0822b01bf09cc05dc3e905bd00fe01c811700b602ec02684c1057a00fc4a386751f96275c4aa8c7d12bd00fe02d80390176013401f80df0ed20e3407040df809a03c205dc04d1eb502e601c811700b6013403b808d1eb6135405c837d07520e8407c838d017502e602d804d00ee023405c8f5b09aa00e41c083a1075202541398e55056a065c5398137004e2e7c7a0800918f102e601c811700b601dc046804d0072025408180f906fa0ea41bd8f5b01be02ec1c6814f043e086472a848f0171037e02680f908fa037a081c08d00b60e5207cc04d122a12444a340f188fa3acc3ba40e192161da433787dd18aa250a06fc17b122d023601c809500b600bc09b808d0776040c0368a9106fe038408d80df053d0236046812b007102361f5802f1f02087c01c809500b6390c09b8077022e29cc07c80f1019e023421740f1809a0e0426d84d902da09a410e81e3046e0dfc1d480f1128e04bc33a416d829e256c3e08674829f136c26c80f18b9a125203bc03900ee0fac01780f1077601b419482cf06b60c5a095c3eb005e3e041158273025503c603b83eb005e3e04115803904e603c4095c1c5065e2bc2078c03900ee016c08b8a7301f204ac2178c9101e103e604a83eb005e3e041158273047e0ad2078c039012a0fac0178f81045609cc15a81f500b6390c09b80f9046e03c40b781d7134214b44d8814f138a25d20a7c47d138a25da095c039012a01dc1f5802f1f0208ac13982b503ea016c721811714e604dc15e844b19a2023411f80f1822e087c1c080f9046e08540f1837f075203c4095812f0fc617343bf412f829e17343c8812f0f2d053e3fa87f1025f0c9456d8a49061d04ae09e867f0d2a0c944f840f1825e03c4095814f08fa1e620a7c47d09e104ae008847d064a06fc1878b3b0ad615a40e989a709e6163c56d816d029e020421c8793030a04ac2a740f181e211f4192861d041e0c3a0f1c04d168a39ec0b0c06901c103e608b8381043a0994134839701f205842ea87911cbe1fc20b0c13d160e1a5209ec0190022186a097c47d09f503e607c801900223da207cc0f9025e17543c68e5f0fd904be23e8d8f0a6e26cc59387931cbe1fca07ccb0701e311f434b408d87d60fdc04a802f1f0208ac139808c80ef01dc01c83bb00b6395a05cc0cf007e10ba03bc0f101f202e401c809504e6395415a82bd00b6133403b83e9038a33441cf812f12e225e40fe867e825f320427e899680ef00e40978027173e01dc4b88975080a1bf203bc07720161c42097c12f12e2316433f412f9902264c1b4869081f300e404a82731caa0ad407882bd00b603e41f481c519a20e7c7b0813c81f3016c49c8941099a0b840df84dd1762164c2518ab281e300e402d80e501f203c41f4812f0072025402d8e5504e60ad40e2839f1ec2058423e8ae712e625ec0fe868082c311f45d38d7913ad03e607883e91f4103c60b0805b0072045c72a80f9025e11f46bc80f1004e2e7c573897312ee101437f40f188fa35e4198804d061203c44bb8eb30f3103c61938ae701e21a043c087e501de17420b0c05b0072045c72a80f9066204bc0268161004e0c2423e82e10a0224d449d87670fb60bbc07783250ba1058608b847d05c224d43b387db00ee2edc7388b9f09da2a2c280412f8072016c05c80e58776395a060c1d708a102e601c80b9007f0f9404a8e5504e6043415a81c5007e11d47518361050e108205cc3e50072025402d8e5504e6033c15a842f033211c47e88ea305d20d6c6838397091a0b7422d821d0ac2073c2e54095845e32fa01fc15b033232fc15a403980720fac04a803f009a0af402d80b90e4600644eb828e817300e404a808f00720254074803f009a016c05c80c104921db43b4876f031e1dc2060c03907d604bc04a40b9807200bc1f58095007e3e0410f8e43070201341b687a9019a019456889e5159d025601f8039005e0fac7c0821f1c860e04026805b012a20f40328772812b00fc02681f7007e013401c802f07d63e0410f8e430702016c03284da807f00e404a808f007e00e401783eb012a03a404380c11f0208ac117821f1c860e0402d838900ee1afc07280b8818300e41f5812f012b00fc01c83eb00b6025413880c110c206fc0b08c8710c9) (ReplayFast.packedGroup 6 0xfc004808b149600e424d8009007e00e40458a4b00b6074c01f8aad00a2022c52581bc80a300fc0458a4b1f0200e4007802f0432066c11b80508117001c7c04037864a080a004c00903ee06140458027045608bc01f805b042a0ad40cb839f036e2ad401b809d1a8a11fc0bd8978806f00dc17f8d32813b016c04e847f0e5e1e6c3b983b105e5027623f809d12be25540c7895a813b11fc00c85af10ca33bc4cc4009811608ac117803f00b609dc54180271a22091c15a8197073e29a455a809d1a66002406e8c8283eb08ac0fa421584ea091c62b83db172d06160c281f70072022c10a802700b61ddc0bd8968842b00e402d81bd03a71e143c1818f0f0d06f605c8039004e074c5968bc909a606f44c3419d803206720c2c1f7030a022a0f6c2b913b1061601f8a83046e08ac11780391eca009c02d8197073e06dc5348ab5013a068205cc027007e128401c805b093e02e4182408b811606140f68215002207dc10bc05b03f9085600984dd0a6200fc10a8a53041e11fc4bc8ffb12e10856115822f007e07d4107847f12f225c45278946841f004c26e853109a626c423f820f037e36dc4fe8864841f264c7fd899883db00e457c808b03da07de115822f007e07d625882150691061602d8039007e022c0c28af9045e2a0c11b81f503ee35120fac2770961061604581f5030a016c01f8a83046e07dc00881fd93ae37f20fbc01317b2275c0c4863483eb022c0c281ed80b6069c0f1c6170c2a063c30c41a780322bca081c05b0e4e1724428408b807e022c529803900b6040c4b387770d7a25a2081c039007e022c529819b020632c40d341d3909a213c0c78850834f016c01c816105720ff41ef81a7109a0a444bf41a78312016c01c816117b208dc22e41038206022a0d0c1331675040e01f8a83046e294c01c805b02c2066c0d0805112d625943bb8103123101460d383230a4625fc0288980834f2494493818f125106861fe82ca83371a1433c8683031e1a1a0b7c16f12961dac6d6894e82df05bc4c1897f1b5a1e0a0b7c18919d60b9c4c387871b5a2632089ca8b0fcd040e1c68b8c811700e4117821f007e016c0b0808b020604dc0b7808712d6259c089877682df07b44a58291106904de34486850cf236b4309410384ee0584258814f033a0c8c234894b00a219c2045c05b007205840458103124e198c48c8291104d040e01782b700b600e40b0803f1496040c6fc8968820700fc15b8a4b0072016c0b0802f020600e402d8161116200bc02d8161026e05bc4c0413783120bbc017816f130e263426f829c820719c433c82210d0d022e117818500b600e40b0819d01162494486866319d624a2045c05b007200fc0b08d11033a2a0c11b8277026e066c04583a9020506764eb8968820700bc02d81030a622b6c5e4898082072774081830f06220cdc19289868337016c0b080e10d0d061601f8277045e12c20b2c4dd17b205940c486bb0e01059635d85fe82c3004400c8612829f25a43c38eb3131902e617c9032809f0c04819403f80b605840a78d790172013c013803f178a133c4d384d31362289c1e241618172016c0b280b90902058423f8409133905ee00c8df882db0aec6384165829e37fa027c0b900b6053c6ff80b900b605b47b0814f009e275c0b2404f817205b40a7803902f60f940d08f5d1bce013a0bdcc87007d05b60a780b902c2016c0b6861d0f3a0044070416d803203840b2c47f13390586520803e829f120405c411d93562ff207cc05b03022ff2072c42b18d60d4c0f2836308b102e607c803f003a039401f80f9017200740138039178a047205cc0f9007e00e402d80b90f1625444c8868b042e353205cc039003a054405c806b023b137435d870881730aec698904708fa04744c48d8d084e02e4773822303ae291c20e411d837e3d34153855709462d9a07cc03900b6349c01c8f5d007e0fac01c8c87003200bc1f58df90fd50396020803913ae1faa01fc039007e0394172805b01f238041c28e3081cb039401c803f029e25ac01c805b0f1204740b9868907e624ac24f8b1515da1aec01e8706823b00e4495832302a205846c6898902ca009c01c899100b61e2415c80b914761c1c4ec811c82cb260c4958ddd0d11058601c898313220ae420285c70e0e214c4ec80271f961a220a7c03905ca00fc02d803901f23acc69341498456066a097cb2f1a9904ae5978f9281f300e47ae40e580720b9402d803f0072039407c878a81cb016c01c8d2901ca0f9401c803f00b604ac0138a93023e11f4495894f06460474209898d025e09cc0e2412f87de0f94013819f18ba2a4c4c484bf14d22ad4238809d08361c241748bfe825700fc02d8039093e11f4495894f04a62ba208fc3e5045606740b240e580b600e401f8d2701ca03e64968eb31321039601c805b093e11f4495894f1612260a01fc039007e0b9203bc3f301f100fe01f807707d6071c07240f987d60b2a072c05b1c02039424083eb056e068400980e101f10396240802f07d60adc01c805b0342004c56580e513b20a8201fc03f034e01da081c2250ed501de01f810300ed047648d8852823733443c34103805e0fac15b803900b602e46938d31038e17248234077807200fc1e082e500b602341f5803900b6349c69881c705fe411c00880770fd2022c13480f196aa)) (q (ReplayFast.packedGroup 6 0xe402d80c10012014c08e807703f9014e01c805b030a1e1a004c40901f200240608095004e01140298bc508fe405438a40538042014a07cc05b007203041c98009057600fc2168a9f008a03e408ec49f13ad03e621684b702d226044c6892910a20e3407c82ff0412050c3f3813303de170438240f9804204ac4a640c1812a009c00482bb007e10b454f804500b60fac70d80f9018206140eb81810b3e11fc3c887730f2e118c505846d063e1aac081c06b18d1030602d8009057600fc2168a9f094200e43b587890bd617a43c287830f0e06040df846303ae16542cf8fa51356030422784370306061c14b833d098a12ec2da40f9812a011407c801901c2002401f83eb004e12dc56583eb085a0aec00084f308fe02e44cc8715024a06fc0358399010103e6004803f012a009c1f5843d070200e42168045096e00640708987131a214433281bf09be01940998595091201ac1cc843a812b011401c805b012a03e40bd811d012a011407c810313ad047600482bb007e10b454f8095008a03e4572805308fe044e6f3899482070084009903c81f3002415d803f085a2a7c01c805b01f21e143c181370c2503e600482bb007e10b454f803900b63d7c4eb80dd930226344948dd90d0d025602280dd01f2025410b40f9808a0374004803f07d600bc15d842d153e00640d780f91d0202f41348135145103e623f801901c2257c4ca87f9060e1a6206ec009007e0fac0d782bb085a2a7c01c805b01ba1e143c186130f0e08b43b540dd8072016c0b083eb005e037456580e10e09037601c805b007e058425b802f057601ac4e1802f07d600e47c08863043e040c07081251dd21f9a05cc47f04dd011605c803f008a0024020842d0c6239445c88c9904d207d410c823d01ba03e402d81131eea3722089c05b1ec200045148bb10aa607540df84970ded03e601f804500122e440fa842d1ca2326410c823d01ba18c405c803900b63d8410c823702c9038e58c8a6b03560abc5d040b99482002204ec2210226260203cc3e50062097a027c3b30131002604e8009009e2a4c0db8079136a016c01f8045152606dc1f284d3136206c412f803102690276004804f00f2016c01c84af00ef016c0ca404f807e00240228079009e047403c804f00120fc401f804507ca00e402d811f00ee093474082ff048a2e4413482b5013a06640b19033036e126417481b317620e5c29b859b065901de0278009007e011403c83e5007201dc04ec05b15f202746fc8f58813b0074009875a80ef0f9401c805b20660ba417b8f591bf201be02d832d0c0a03e41ce856505b9013e027800907e200fc022807907ca016c037800f0006001c0178f0f1722326407183f109be275c2b98af300ee0ccc5b58dfd01720ec404e40b98f5620b4263883a80df00fc004807907ca047c0378e81048a2e4415a819902c606dc1348bb1012b016c23f813c80df013c03c805b0012047c01f83e5007205a45c88f8119320ad40cc8e9102c606dc5cd806f1ec2275c2698bb10ada09a45cb83dd017101de6a0830d10be0c9c416406f856e01dc0a28c13014601bc51c404f801200fc0228079012a013c08ec00f0335013e01f800900f2011404a805b0072013c7b0819a812b00fc68883e5023a003c4eb805b007e025413b8005190604e40078a83046e2bcc10b800708fe0484127411d807e2a0c11e809519320ad40cc83e50072016c0b181b7009e016c01f8a83046e047414683dd04ee025459d81d709a615b405c413588fe0fe205cc4c309660ea404ec47f1c8a111a027c3e5009d01e604e803f0012009c6378a9307ca052403c8039036e02e44da8a93036e0f9402d825f006204cc5ca407987ca01e413a85b715c61322071ccd7049a3a04115815d02b6117413482b5186a038c0a3847901663bcc109409d80720274017800f007e0024022805b13ae053c494409d807e00240228135007e011401c805b013a06743bb409d807e01141f2803900b60274081816113ae0a444c3409d87ca00e402d804f013904d608f83e5007e00e402d8095150609dc6888237048e0ad40cc8163036e05844318b3b0342075c03487870fce04d4641404587e20f940228429000e022c5cb811f172209d415a819908e2106c1ad845482df0e741ba40dd856a009c0cb815f07a229f2004c00907d600e402d80dd02de063c7f08d450042066e4eb8f58831f05bc06e800907d6063c02d81fd032b11fc266418f82de002406e83eb0812014c4e48808830b016c6fe416f81ba00241f5803900b605bc3bb8969032a24620b7c0dd00120fac01c805b03a6127c4eb84df02dd05ee0fe801d1b7505be2ad8987131a2e0c49441378f0e1d843ae40dd807e2e44258827503ea086411e82b501ba065c013815f03fe29f206ec03f00122e440fa8219046e0fac01c805b01ba04dc57c805b02a235140098bd90312118209bc13702de11fc6dd84010f2105be0098bd908fe06244c989c9126504de6a1847f0d2a272433540dd807e00245c881f5043208dc258826907d600e402d8f5f013a05947f480dd0f82259a06ec16f121a2494177818905b5027609b866280a309d4258400980a2002401f808b149600e42564051801201440138f8080a300fc004808b1496014402d809d03c6004410b409d807e002455680510116292c10781a680a3) (ReplayFast.packedGroup 6 0xddc66386e51d0e147c4e78bf3003e0c7c2fc804307d62d5a085c06301fa1a845df837d19461acc1d484f9008503f602680630db603f436c8819071e00b436e82fd15561b9207ec04d00c61b6c15e84910dba30c46278381072e3c1c3708d7f19a61b8a07cc063009a0ccc2358e8681ef0fa407340eb85da36e201ac03511ad039600e88d281c70af454e40dd896e207a058c47f11d5026e57d8b6d163101d60dc815918f614941c084f7050a0b4a038c3371d3900de0e0803680b3054400f9040807b182432e403588fe237a00ac71900e200540038059009a1c7200ac07100ea026c00a8007008600f40268db107fa07ca00ac47f000e222445f80150069026e038800700860d545cc804d1aee1c7203ac00700e2013405881dd1156075c02680071136001c026801511021c74003804d0646010c01e82d5142a026c71f8075096a2d3a058c071000e0134058889a80eb001c45480430106007419189fb06be27842ab83cf1362161c7f69049094a07ec03a88ae8163001c02183551732013438e840f142901c603880b101671c6400381268163016c768807100b6001c2cb805909222232038c05b1da201c204bc5590ac601b41dd837f06fa0e5c1c080f6812314f42928e6680e3001c048830b02d201c4003800d00860d4c215846f14fd024602d8ed1012e001c02d80911b62016c04b8091000e0034021871d193202c47c58e6d166902c60488007057e33047184091800e00340b484910121025e02d8097000e02c412d88a88163001c6d880070e3a003419080b11f160144003871d1f160034214804307ee39b415a81e50682117c2388333142a134423f82eb116902c615f8cc10bea00846b8847f0e75025e003805b012e124444f4097800e003404b842901623944134801d000e04545d840b1803a402a04bc0070922099a02dc05b00c7001c38c804280b71c6402d405f863e0bbc268405b80be016c003888108fe001c444405f856e017c38c806280bf016c0588719000e0834003801504760fdc423805f111e1cdc4468cef1125017e003801504760fdc423816900be025c21487a902aa2854728826908fe40ec5d8405f800e005411d80eb012e1ea450a847f00bd02c600a800713720d3c7678015000e08ec1fb8847157a025e003871c80c70054185800702d201c411d83e30421017e00c874280b7016c02f8063016601ac018891d1d9d018e02d805f00c602cc0038059012e39b47de806b000e05a41fb835318d64084195836501ca07241528f790346000c0f480b08167001c2e7406380b6017c003805900c608ec04bcba71f8605fc2804063800e0164185806308221402031c00702d20244059405f80d6017c01480311695017e00a806b039a018a02dc00700b61c6402f887d10fe0954106800d1932025c7368f8b08a60ad204bc00d0e6a38ec1a1857d110a0ccc235405f8e320af40038015047610a452583f70f520f9c5b79051077a0ddc1d1807b000a000c1a68a7d013e025c152405b80b6017c00380dd0b722e9a06ec00d10f9017e02d805e80c7001c1a7806280bf0054003805f00c73b3c11d405f800e0d740758063094e0a6202dc05b01ba003c767805e81bb0fdc42380dc81c30e8c4f39035027e0f1a06ec0dd001e3b3a06ec029002a003c0038f6f01ba1d1445e8b2d163a14f4269857309ea043c45240dd801e037202dc05b07ee211c38c805f800e2eca02dc05b000e0fdc0598b9f00be001c17080e101c63b3c44540e388fa171c49c40e1800e055c00d800716f102ce0038b490a0202cc23e888b05c624ea059c007111224e481d817f082d02c605882b50462408c10d8bc719a902c60f284730166084a02dcfbd000e005402d80e3046e02c407040e3843231fc1f68eb081c30054003834f07ee2f640be84ea81bb134c2c3847d20762ec458184a311762acc45140638036018a058ca730161016e00a8fbd14e602c4003834f01ba3b3c45b864f00b6226206ec007069e11f426984dd136214c406e823701c222ec5f0899281c3134c2c3856d1362001c0b48c17050601c206ec21d04d240ec0d940c188c6301a05cc3390aca15cc277854a813b280428389f6812b00645d7405b8312137c5ec85650b1a042a029c42517d500fe0df83250002134c4f7858f136215b421c8257138900e621480ce80130fa40a48245172202ea003c009000e01dc01f4007801200fc01c842507d22a7c003806f1722326408640398072014c02d8f61012a11fc0fe89d715e6044c49e4039812a00e4029805b1ec2275c06e8786812b002401f83e919a20fdc0038b91193201bc08681c50692058c0b8820680a700241f4803900b600bc606805280df08ac1e6821880a7002401f8b9119320fa40178f8104560ad470b81c514b20c7c610817d056e01dc0298cd100de025426f857313ae066c68280b8812b178c541406f801200fc5c88c9907d200bc7c0822b056a385c0e28a59063e30840be82b719a2109454f831500b62ff40c081d71cde15cc29689b1036a09a47408cad07520c3c196801900de1de4177861080ef0fa40a48b91193202ea029c009007e32641f4802f1f0208ac0e28c2102fa016c15b8cd101fa00e418a84a1060a109454f8acb17b203842678705046e26044b48687129a046c2768bc1013a0e5c7424045805e0fac0714009808a)))) (q (q (q (ReplayFast.packedGroup 6 0x240404988790f9e2f2c3aa808d01e22b841348b9d022903fe0638133024e0274480832501ba196c0088f0481bb031c0998127009a237c05f881f1f36045419c809d12020c9419a834b13a215a41cb858f17462acc2518908817f02fc0938133018d02fe05f80c791ea024c43c83eb056e002448284811496242205fc09310f22f2c3aa83eb013a24040178f811c86087c1c0804e813b024c43c83eb056e002466889048127024c004890507ee211c76888d0812f0ef466340939202020e00d8c1680cf147c09340499f7e07c2004c0090e3221e201fc01b0122147404b81268013020c32d806711be009c01f8127001223445e28115009210b415d8a9f11f600746cb408380ce237c024803f024e0024468801705da020c08a806b012623d469a81350f9e3dcc3aa409390d230f2041c06711be002446882ed002e220a033c049007e049c21682bb001223440a88629022a06bc54f8a8d048623ea01fc00911a2019c04180930cb6005c05f8071013a24047e5803e813b002446880930cb602fc038809d11bd02fe004832311a1024e00488d10646024c46f833700ce00c4013800911a20c342b484f3090a23ec0cf8a93036e007403f80a900c20ba40634093804e019c00488d10572013447a809d13b2240440f832113b604fc2b481bf04660532033c00911a204540ed833b00ce196c04988df02e623ec04e8b7f1201027675580488127019c32d811506760024468801d06462f3c6648fb111f5019e00488d100ce2cf446f4067822a002446880170092013447a8e25103e3aac13b8901175627243aa404783b6019a004c0490012237c755800911be04f4023881f0092107c3aa800911be0274093842d0125027602688f5076207440d68114808f107c3aa800911be00bc15b89d9022a076c02386651201011e02480091d56237a004c0470cb600bc1f58049083e1d5400488f501d23e0412c8e43024e087c40f838100ee2404027c1bf064a0272004c0470cb60fac024836d009e23ec004881f01ba049c4dc8337022a076c763859d14ca01dc4804009808e196c02480bf024e0cdc1d88ab70ad626cc69087cf00123a0455c8900817f011c32d8049083e1d542168c95012704ac00c8dc5012a045418f8102808f00bc1f58049008e024c47a80ff103e107c3aa80131c66135c0938509198a30341f888fb008a04945e0821f06de02fa07fc04901fe041c06e8126820f00bc1f583370b52004c050c0e70ea9024e01783eb009203a461f81270eaa0cdc0494049921204bc08a813711ea013446f804902660fac0178127066e028432d82fd01261d52050c133024e013446f8f9b103e2b3413583b50ade144c61f81070ea9012609b88f5025e04544688119024e01240508bc50cb5028602688df11a2005c176804d1e7e237a024c909026e23d44688119024e0524097811500d6013446f800f0006009c015865b0eaa0bb40a3881f00921f3c1288bbd014228a20a3c10914422ef448083a9066605aa08cc13711ea013446f8119004e2cf432d4119826e23d402688df025e045448481190eaa2cf432d8fb9103e0ed476e4119809a237c59e865b173e207c1358118825f076c484813711ea051c093812f11a23b540a4c26b103e01b41dd83d2828f013446f81db028e23441f58ec70a7a16740da84a91d15051e026847711bd050e2488126827f1d54468802111ea2e4c6f5413d85fe1f3a09cc48111e904de2408908826703a4097c04b120224240978755003206fc099881f00da0eec1e98bb0826704bc3aa80191a5d04be40c82a3071e00b462589091202207c084836b0cb504ae0df8900824f037c38c886e81bf23ac23f808711c501d600d822700e902c6043812b10dd021e09387c9025e02c41f5802f187e390c4738f8100de1d2c1c0821f045e01942e6808701be1952097c04d11aa04bc4728a61118d04be47583e5009a2354073874b026e231c0978133071a31bc473821f08fa142c4768259010d04de058802f0786239a099c04d11aa0074099412b809a2354475812b0af6239a095c8eb025623ac0118133857a11f44768cd3026504d61c28c28825f04bc0c68654825f23ac4378655002e04d4097874a826b195400b80e707ca04ce64088e4825711fc471412791d611fc7de88e28163049c09580b107ae098c3a5812b08622d840438c1701ae21ba095c01b003221bc5e5874a8163128426e853d138a073c64888e514fa23b420180010a0a137c2ad84dd0162013446a874b0a4a283446388eb1afa21bc01783eb1f020964721821f1c3e021a058c4dd0b26137c47488e50162238c02688d50706231c5428bcb11ce21bc47584630382361c764412791da11f4475411d823a238a090c00d10d9047619088f08237232446b82eb11dd04560318d188217042c00a8062822700641768228821f0084805406380c61ba423e86e6821b06fc101406380c6042e00580fd8472092c681821d02ea3a2207cc463037e0c9c00e8dcc80c7013403186db01fa1a8408586d9004203cc36e839506f60e5c8058ac301f21b8a085c063021603a436e410b80c603f4350804d057a0c2c0858cd30f521b8c743880682170c2c03180fd0d42013436d86e1021a042c07c8bf3192a17e2086c06301fa1a8402686db20a2052c372410b80c61b8c18580fd0d42013436d83970216) (ReplayFast.packedGroup 6 0x234c08181150bde0382000c14f00660ca400080251206012c43d800f0eae00f4045404b829e03bc6348bc3022a10ac1748907037e14fa01ec1c11b110096025814a8003003c3ab814f00d6045409a88d30002240c2cc813e8003003c3ab806d1042053c0358115003200042798fef0a2604940df866500fa021404481050752022c5618b5d0265003e0a7806311ee0094002800f11a60a8c48181bf007a0c4c51a403d871e04a453882cd0aa20e5c43d830311fa05dc32e402580c623dc0a780250067003c469402584c60ca48228318801f009443d80e510f600cc08a80bd001e009c01584df0cba031c3ab4033806604d43ab403380660c9c48183e9003a00ac030865d05da133c26f800109da156c279803d058e1f441c080bd022a02ac02b805502fa03b40b180cb036e048c03e4061807a059c3e84033803a03441628abb05d20bb447e865d004a21ec549819f004e06dc00084f300fe02a4030803301cb1f4401ec09300790346714855a804b0094045406381160db4099403d91ee00f41dd827f06fa05b41c08d7f120500f641088f7009a238406882bf01ca137c2ad82bd14c2056c47e844307e2241c0b68e971206018c7a6806b0cba00f403c415b809a23841f28c8111f905661f284be80a30aa40284157855613a20aac007024d035600980d4827b04f40e388e0827b009c09e8115137220840458133187e390c0f0875682a706fc18e4135803a137426f853d0aca156c767887b026a0ba417682eb0cba23f45498153036e2d1c4834153833e0f941f78e21083611c425f4135803a04d41638fc911ed053e470804d029504f60a58103827a040c3ab413d94b604f20a6c04b024e013447083e71f42053419b8906829b024c47b804b0afa049a077c06b01ea240c01780bd0fa20b5457b8c6b17860e0448382e906020d6c47e831707522d140a7814d070200bc05e87d11dfa1974650838f10421d5c5ee812501dd053e231802f07d615dc2bc85850b0e30942038b23086e120c045414d82de23da0a5c09311ed05260ed83370a7e2d3c1608dc4828f049c071c1470115009600e80251206051c093842708fe137c47b838311fa0f84071414788fe124447b4025864e070429387570322009432e414385660abc0e58c628283001c38c800c827f0314483413d8266022a069c3730116003c2188fbd1caa1f145fa8233147e2eac11b829b04d22f946c7853708fa14344698f1f1f1620446d18e69056a03b40cb8e7d01a6057c08a8a6914f20d6c051413b837605441b98b02826711fc23e88f6822f022c08b8bbf026d045e61f8749070204cc32981170f8e04e604582d70b9a21b410f802f1f0104ce7cd81330db504de23e88e0826730fc3a4830317f6325419488db00322b84093412f870e04ac1c68381025e328c462412f870202dc0268b9305ea0b42095c261009a21b201dc46b068a050a005c03b0015023623f808c82330ae4750410d8e3208ea084c0070125026619b812680bf01343a4809d07d60adc1178e5501321d3c084805f0ea211f43ab80e91496049c3a980bb864a043202fc2b5009a1d241f5804b1f4202ec0e18e17024e1d4c305904d066e017a084c09d193211f43ab40999f7a00bc72a810f01323264139860b0eae1c7c08483c30ea1043e01783f107d608bc15a819902c6082c512407b86ee01ea083c0ff022a0ce415e857d003e054c02140ff822a296c07f8fbd0e3503fe08a80ff057a03440838c9916362d840a0871f0276043c52583ab20a1043e046811506720c2c02683570bc2122424185dd1962177a083c7a90ea6030c12c871e81ff2a141f3810f01fe041a087ca85022a043c12c8fbd0e3e030c38d410f822a040e19c8102820f3e843a940ff81fe03a409340ff822a0ce407f83eb0b46010a07fc2bd149603fa081c0190af903fe04680ff0a4a30fc3a980d71b02003206bc259103a30fc06b875281ff30fc596875281e3005409340ef81de38d45aa40dd843e248c3a640c78ab6353404540bf88fa022a025c61f009502860bc800a812711fc045c09d11ea04dc050808d11a2027447a8009120a0fdc04988791722022c46f82b914a62f34546832104823fa455e84b10f9e045440f826902760ec46e8408b812621e404688d1013a23d45c88009120a10a405083f7193202fc1ef80e701161d541158021056a0e6c2298114817f028404e88f5011a234404988790012241454683e507d223ec8078abd0f9e26ec40f40a1811a2344049887900122414093804111be028454683e520c223ea050c0a11212002448281270576292a050c139013b0234468809d00421d5404988790142039a04ec0a10012241405f88fb1ec6242404e881f009a237c04688d1012621e426f8d2f0ab606dc549865b05da3e8420689011626381a05fc04d11be023464088d08143013446f808d11a2024c43c83e514c223ea04ec08d11a2024c050809d0cb6005c05f900b151902fe02688df011a2344050809d0cb60bb400b8009120a137c2ad8b131f422402050c009024e381c79a409d812621e40138b9f022a013446f808d11a2027482f88fb07ca043c050409d812600244828901151a3e82046c09310f20adc017809d120202fc40f80c7009a04cc46f812701ba196c04685ad068e0452046c0ff01ba196c00880c70266049c05f881f013a)) (q (ReplayFast.packedGroup 6 0x57c1a68f028053002c019401f803e00961f5800b0116002415e8a4b0065007e005806b001600ec00f84911199007e00f800b037e19441928be51f7a00943a3809509a61f04408856d04d201a45958e7a804b395407d800907ee2eac11980e7005628fc06483d7161629ba00fc00b17ca402a007ccc700650036004803b198e01ec82840098012009410e8219001a0fd400f400d804a00241f8821d009e09d463f8219001a0f8c61f8493093a043c11a400d9f7a01240078141024e002401d8037001a0f940738a9300f206dc0858029029200fa006c049001e0504093800d0a3a00fa01bc049001e05040938037007d013e00a802c80930054045847d009200040748028809300b4012821d04d2003c7c38c4f02160e5c80f4025802a002c05f802506160124005800f0002015c21683b9189e042c0148397014d009600a800b024e012401f800b024e003c012851d0019012600a800b00120f8c027800101d2049c0458c3f001e0094006800b037201646af800b001e0094006805900761d4c0248750809f002c05f402580120f94012802f023e3e04123810e804b002c01280070012037c1f280e7007600a401f8323006e067c5498027036e332408a803100f2108c06d8d06807f003c014833700c500de014800f00760c8c03880610cb100a6007803b11fe0184467402580120f94003800b07e23314016400f8016003a00fc0a1045605d2007c04d001e005446e4013889a3732007c015011600540268fbd0f8e00ec46d8009037e003c43683e50b021d2400c8dc5021601e4329812f1afe04e402a400f8076013400a88db037e003c02a851d004a03c40f38381186204da007c03b009a005446d801b075e08dc1f18f8d022e1d24409822701aa01d40148652801300ec0268013003e005401b802f07d6107c7c08e43043e0e0400588dd11b600243a4847d001e09640748813009e03c201bc013003e002c38c805a803f002c00a80130076013402a88d911ba236c2318025048606fc07c843902160e042c9859506fa112427080f100ae2a8c1dd88128027002c01b801f002a004c01d8073007e11f40008057066e018c01783eb1796390c7c082590702087c02f807d00ca206a03ecbcb005e0fac7c0880700bd018e01d88cd01a615f201bc01f002a004c039803f022a076c19f847d000200dc03188cb01a6299426f859e80c711f400081ef0076013401783eb01d20d5c04d8f810bce32c424185e4806f00ec46680e904b23ef40aa881b01861f3200fc00d037200fc00a8063024e004c01d8073001a007c4668d8905fa1d4200fc03f002a018c0938337007601cc006847d000209641068b1b006e02dc00f8fbf17720c4403e82271ad101f601d82690436327c11a82b105160a2423d8101086500de009803f002a003401b88cb05fa1d3a031c013007e01cc00a807d0616018a03ec00d022a076c23e800100fa313c0dc8397168e2b5c752407d822a00ec09380b909c237544668f7d01fd01ce00a808a807f004c01f800b002a233a01fc03f002a019e005808a807f00ec23e8015001623fc483803f0106003201fc3eb01ad004e005801500c2004c01d806711f200fc175803b00c223fc00e8201016a021a01fc061002a004c033803f0019019e01d801510350186009801d064e01840df807308fa019c1648dcd0aae119427a89b1170202044e28d8f168e09ec22681d904da34b4281854880e700540df8061064e004c00e847d00ce0b246e6855709ea26c45c08081138a363c0fc827b052a09b42a38541088a077c5a3808917a2119a033c1bf064e0074243838b071a064c62885930b2a13dc27080811b1e09ec14a84e7025901861938013003a06fc6bf8061010213dc2c98c51079614f44e28d8f052a09f40d285450979018600e8061131e3142030c0611fb606a42d8844509ca0c9c687801d05d6019c5d68b8080cf28640df89c503f202b426e8b470b2631dc21c4061803a128c58340138016004c0308015000200746bf900b070230c4058401380c20054000801d00763814640809111f221d41f283f1002633140334061801609ac00a80611b1e14d42c78c510972022a030c26b002a007401d8c811a5e413c47c81b710ea2a4c2c0865902261d4201dc03b002a00b4005cfbb01fa002a01dc06100760f9c2558c3f009a0fdc086405b857e01341b6805b02550186047803b857a00ec76f803b01ee0184003806d1cae0ea476e406d81e6049a030c03b00c20af476f4061940600ec003806d119e013446283e90942232c03b8be500e6018404c4073800e013446286511c8e039c5b9406d807610941f4840c8077097438c804b002a1c6412e804d00760482035c08b00c711f402b40618616015c000811500e6313a02bc1271f0e000202ac04d002a2312029c01502762332025c01510d500f6026836d025614744624039872e2bba019c47d000100b605f8000804b0c9c46d401380a623e401c88fe8003003c4698001028d003e007871910f5003e0078001024e0fac09e400f801e1f440a58001024e197407188d3004a1d5c009814d1206305c43d802f07d63e045ba8e42804b052c0008127009a238432e80e311a6022c20f8f8d10f6062c47e400f82960004093804d11c2038c4698103022a0af400785ad005a0382007c001024e052c02688e101c6) (ReplayFast.packedGroup 5 0x1f2a00bc0030026002c004802f07d6001c04580e71f02087c04681330cae1d3425b8923102d004e00580130012000c0038fea8027002400d81090006001c0a5801700263aac07b8077001a1d345c980eb0cad004e0018007024e0474001800711e2022c00e80130aa6163c4db84871565004e001800711e206fc00e8b910a6a15a44e28d8f061a09a45d584b11726004c47940178006001c0a5842d0576005c0138bc5022a007403b8a9f11e223bc193824311e6010408d8b58802f000c0038657002e052c216801f11e206fc1938191001a010417d88f311de0bc4060401f8006001c0a584b7102e2e4421682bb07d203dc754874d02622e4c1c9812502322a7c5c5811b0bad006e0048015800e02fa004c003002a0024130400f800e0232006c0030166000c006825d00690036006800700cd0036003847f0006002c46b400984ba024a002ca4b0295000e00a800b0012049c00180050076003428e88cc801b002c0048127000a40340018005001600aa004c00b0012003404540038012000c00583e301163d8c0194003800a006c00f800f00160014004803b004206ec001812708563cd44e088111a5e0002001c00f001600840018115009a28c44624021801200ec00281510016000c08a804d011611f400089c1198e29f48288097024e08341d481eb0746041c25882930f8d007e007803b0016000c004804d11b62334045847d000227040838126801f0014011800f1902003c005803b00c223e2007c00b009a00ec46d83c9000b000c02180070016007c007800500da00b200fc00b0006010c003808b08fa000400f800b0006001c08a8339001210a401d80cf198e00e4828401f8006010c003800b0012022c00780050076013446d88c50e9200841c68cc7075237a2007c0030086001c01240058006010c00480070016022c0018bab147e09a400f8127001e00140008a7d17da0812002c0070009003e003800b0012022c01d83a9001d007e004800b001b00ec4e08032800b002c23e809c80070054005803b003e000c38c88748007002c0458033006200ec0148009085201443d483f71f7a00340a280050006027a018c00b01160964019402b8076014a014c03b0016007c0148053009500a600f800b00c200f4035401f803e009c018803b00520f940ac819f028602bc0528fbd1a6500a6014801f004e00ec01583eb028608bc01b82b5060629e201bc00b0116002401d8051006500ae004801f004e00a40378233045e04440158157056900ae0138031015e065c53c805d1a66341c1ad80d9014500a60058009003e009c045803b005201bc7c08051172210a41ea82b5032e))) (q (q (ReplayFast.packedGroup 3 0x5e0018009000e004c00588f111de00540aa88f308c6005c21a8fdf1c820cec2c4401780060024003801300160fac0e38657005e04540f68817008a039c17f80dd0f950056009800b0012001c1f58017035e000600a8000802f000c0098009000e002c00680171dfa045400d80f50b32031404688f28037002400980171dfa0334003800b022a00341f58c870012001c009800b011a000c0048007001623c4477815311e5001600288f2802f004c00483eb190e002400983eb01ce000c00480070026002c00b802f07d6023460686df11e219943a640158012002c00a40178006004c0058009005e02f40038017011a) (ReplayFast.packedGroup 2 0x60018009000e004c005801711e2000400688ef002a05541f582b7011602ec23e8004802f002400983eb01ce000c004800700161d3400c80030012001c009800b0002003400a8155005e0fac15b8cd1044223ca000c013001600240038017062a000200bc009000e004c00583eb056e005c00dca4b0001)) (q (ReplayFast.packedGroup 1 0x4c005800e8003000c00480070026002c00288f30002033432b8011002a055401783eb008e04541bc822100190016009800b0012001c15b83eb0035) (ReplayFast.packedGroup 0 0x38c80010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26798 : (runProg 6 (evenMask 217) (s26798,get4 s26798 0) p26798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h50 h57 h70 h73 h85 h89 h104 h122 h123 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s26798 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z7402,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R u96 Z1232 96),(R u113 Z2617 113),(R Z6745 u122 122)⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z7524,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,(R u96 Z1546 96),(R u57 (R u49 Z2910 49) 57),Z6862⟩,⟨⟨Z628,(R Z7624 u122 122),Z628,Z628⟩,(R u104 Z1856 104),Z3395,Z7152⟩,⟨⟨Z993,Z7819,Z993,Z993⟩,Z2136,Z3763,Z7271⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7422,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1323,Z2680,Z6765⟩,⟨⟨Z349,Z7542,Z349,Z349⟩,(R u96 Z1603 96),Z3105,Z7040⟩,⟨⟨(R Z670 u73 73),(R Z7745 u122 122),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1930,Z3491,Z7192⟩,⟨Z1034,Z2230,Z3826,Z7293⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7461,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u123 Z1396 123),Z2782,Z6797⟩,⟨⟨Z501,Z7563,Z501,Z501⟩,Z1725,(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z7079 u122 122)⟩,⟨⟨(R Z771 u80 80),(R Z7767 u122 122),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z2002 u40 40),Z3540,Z7211⟩,⟨(R u6 Z1114 6),(R (R Z2342 u110 110) u111 111),Z4816,(R Z7317 u122 122)⟩⟩,⟨⟨⟨Z190,(R Z7480 u122 122),Z190,Z190⟩,(R u96 Z1452 96),Z2840,Z6840⟩,⟨⟨Z557,Z7604,Z557,Z557⟩,Z1812,Z3328,Z7101⟩,⟨⟨(R Z931 u81 81),Z7793,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u112 (R u104 Z2067 104) 112),Z3645,Z7252⟩,⟨Z1180,(R u113 Z2549 113),Z5290,Z7369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7406,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1241 96),(R (R Z2651 u50 50) u51 51),Z6750⟩,⟨⟨Z310,(R Z7528 u122 122),Z310,Z310⟩,(R u96 Z1556 96),(R u57 Z2953 57),(R Z6866 u122 122)⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7631 u122 122),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R Z1868 u108 108),Z3417,Z7157⟩,⟨⟨Z999,(R Z7824 u122 122),Z999,Z999⟩,Z2150,Z3795,(R Z7275 u122 122)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7447,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1329 u25 25),(R u113 Z2718 113),Z6780⟩,⟨⟨Z353,Z7547,Z353,Z353⟩,(R u96 Z1643 96),(R u57 Z3118 57),Z7049⟩,⟨⟨Z678,Z7750,Z678,Z678⟩,(R u104 Z1951 104),Z3498,Z7196⟩,⟨Z1039,Z2295,Z3854,Z7302⟩⟩,⟨⟨⟨Z154,(R Z7465 u122 122),Z154,Z154⟩,(R u89 Z1400 89),Z2786,Z6801⟩,⟨⟨(R Z506 u73 73),Z7590,(R Z506 u73 73),(R Z506 u73 73)⟩,(R (R Z1737 u33 33) u50 50),(R u48 (R u32 Z3280 32) 48),Z7086⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7775,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u104 Z2009 104),Z3595,Z7218⟩,⟨(R (R Z1144 u70 70) u85 85),(R u48 Z2350 48),Z4938,Z7324⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7487 u122 122),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1466,Z2867,Z6844⟩,⟨⟨(R Z562 u73 73),Z7608,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1818,Z3339,Z7106⟩,⟨⟨Z936,Z7799,Z936,Z936⟩,(R u112 (R u104 Z2074 104) 112),Z3661,Z7257⟩,⟨Z1194,(R u113 Z2555 113),Z6205,(R Z7380 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z7413,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u96 Z1247 96),Z2668,Z6756⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z7533,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1560 96),(R (R u123 (R Z3046 u121 121) 123) u127 127),(R Z6871 u122 122)⟩,⟨⟨Z653,Z7736,Z653,Z653⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3445,(R Z7164 u122 122)⟩,⟨⟨Z1021,(R Z7831 u122 122),Z1021,Z1021⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3813,(R Z7280 u122 122)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7452,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u89 Z1339 89),Z2734,Z6786⟩,⟨⟨(R u104 Z386 104),Z7552,(R u104 Z386 104),(R u104 Z386 104)⟩,(R u96 Z1649 96),(R (R Z3153 u121 121) u127 127),Z7068⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z7755,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,(R (R Z1975 u70 70) u110 110),Z3505,Z7201⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z2313,Z3877,Z7307⟩⟩,⟨⟨⟨Z160,Z7470,Z160,Z160⟩,(R u32 Z1424 32),(R (R Z2810 u51 51) u53 53),Z6808⟩,⟨⟨Z512,(R Z7594 u122 122),Z512,Z512⟩,Z1762,Z3320,Z7090⟩,⟨⟨Z883,Z7781,Z883,Z883⟩,Z2016,Z3619,Z7222⟩,⟨(R u21 Z1149 21),(R u48 Z2411 48),Z5012,Z7331⟩⟩,⟨⟨⟨(R u6 Z258 6),Z7494,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u89 Z1499 89),Z2873,Z6849⟩,⟨⟨Z569,Z7613,Z569,Z569⟩,Z1834,Z3359,Z7133⟩,⟨⟨Z967,(R Z7805 u122 122),Z967,Z967⟩,(R u57 Z2089 57),Z3668,Z7261⟩,⟨(R Z1198 u85 85),(R u123 (R u113 Z2603 113) 123),Z6385,(R Z7385 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z7417,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z2676,Z6760⟩,⟨⟨Z341,Z7538,Z341,Z341⟩,(R u32 Z1582 32),(R (R u123 (R Z3051 u121 121) 123) u127 127),(R Z6878 u122 122)⟩,⟨⟨(R Z665 u73 73),Z7741,(R Z665 u73 73),(R Z665 u73 73)⟩,Z1920,Z3456,Z7173⟩,⟨⟨Z1028,(R Z7843 u122 122),Z1028,Z1028⟩,Z2191,Z3821,Z7286⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7456,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u89 Z1388 89),(R (R Z2757 u50 50) u53 53),(R Z6790 u122 122)⟩,⟨⟨(R Z480 u9 9),Z7557,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u113 (R u65 Z1701 65) 113),Z3163,Z7074⟩,⟨⟨Z724,(R Z7760 u122 122),Z724,Z724⟩,Z1990,Z3521,Z7207⟩,⟨(R u21 (R u6 Z1101 6) 21),Z2338,Z4737,Z7313⟩⟩,⟨⟨⟨(R Z165 u3 3),Z7475,(R Z165 u3 3),(R Z165 u3 3)⟩,(R u96 Z1445 96),Z2836,Z6813⟩,⟨⟨Z545,Z7599,Z545,Z545⟩,(R (R Z1787 u3 3) u33 33),Z3324,Z7097⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7787,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u112 (R u104 Z2058 104) 112),Z3639,Z7248⟩,⟨(R u21 Z1163 21),(R u113 Z2509 113),Z5227,(R Z7359 u122 122)⟩⟩,⟨⟨⟨(R u6 Z266 6),(R Z7498 u122 122),(R u6 Z266 6),(R u6 Z266 6)⟩,(R Z1516 u85 85),(R u104 Z2885 104),Z6856⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z7618,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1848,Z3380,(R Z7142 u122 122)⟩,⟨⟨(R Z986 u81 81),(R Z7812 u122 122),(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z2130 u121 121),Z3701,Z7266⟩,⟨(R u32 Z1209 32),(R u113 Z2613 113),Z6735,(R Z7392 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7403,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1235 96),Z2628,Z6747⟩,⟨⟨Z300,Z7525,Z300,Z300⟩,(R u96 Z1547 96),(R u57 Z2947 57),Z6863⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z7626,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R u104 Z1857 104),Z3397,Z7153⟩,⟨⟨Z996,(R Z7820 u122 122),Z996,Z996⟩,Z2144,Z3764,Z7272⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7444,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1325,(R u113 Z2708 113),Z6769⟩,⟨⟨Z350,(R Z7543 u122 122),Z350,Z350⟩,(R u96 Z1604 96),(R u57 Z3112 57),Z7043⟩,⟨⟨Z671,Z7747,Z671,Z671⟩,(R u6 Z1931 6),Z3493,Z7193⟩,⟨Z1036,(R u123 Z2231 123),Z3829,Z7297⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7462,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u89 Z1397 89),Z2783,Z6798⟩,⟨⟨Z502,(R Z7565 u122 122),Z502,Z502⟩,(R (R Z1733 u33 33) u50 50),(R (R (R Z3210 u110 110) u122 122) u128 128),Z7081⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7770,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u104 Z2004 104),Z3564,(R Z7212 u122 122)⟩,⟨Z1134,(R (R Z2343 u110 110) u111 111),Z4817,Z7319⟩⟩,⟨⟨⟨Z191,Z7482,Z191,Z191⟩,(R u96 Z1456 96),Z2841,Z6841⟩,⟨⟨(R Z559 u73 73),Z7605,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1814,Z3331,Z7102⟩,⟨⟨(R Z932 u81 81),(R Z7795 u122 122),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u112 (R u104 Z2070 104) 112),Z3649,Z7253⟩,⟨Z1181,(R u113 Z2551 113),Z5330,(R Z7374 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7407,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1242 96),(R (R Z2652 u50 50) u51 51),Z6751⟩,⟨⟨Z320,Z7530,Z320,Z320⟩,(R u96 Z1557 96),(R u57 Z2956 57),Z6868⟩,⟨⟨Z646,Z7733,Z646,Z646⟩,Z1871,Z3420,Z7158⟩,⟨⟨Z1005,Z7826,Z1005,Z1005⟩,Z2153,Z3799,Z7277⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7448,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u89 Z1335 89),(R u113 Z2719 113),Z6783⟩,⟨⟨(R u6 Z354 6),Z7548,(R u6 Z354 6),(R u6 Z354 6)⟩,(R u96 Z1644 96),(R u57 Z3124 57),(R Z7050 u122 122)⟩,⟨⟨(R u6 Z688 6),(R Z7751 u122 122),(R u6 Z688 6),(R u6 Z688 6)⟩,(R u104 Z1953 104),Z3500,Z7197⟩,⟨Z1040,Z2304,Z3866,Z7303⟩⟩,⟨⟨⟨Z157,Z7467,Z157,Z157⟩,(R u123 (R u89 Z1401 89) 123),Z2787,Z6802⟩,⟨⟨(R Z507 u73 73),Z7591,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1759,(R u48 (R u32 Z3284 32) 48),Z7087⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7777,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u104 Z2010 104),Z3613,Z7219⟩,⟨(R (R Z1145 u70 70) u85 85),(R u48 Z2360 48),Z4939,Z7325⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7491,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u21 Z1486 21),(R u104 Z2869 104),(R Z6845 u122 122)⟩,⟨⟨(R Z564 u73 73),(R Z7609 u122 122),(R Z564 u73 73),(R Z564 u73 73)⟩,Z1821,Z3351,Z7129⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7800 u122 122),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 (R u104 Z2076 104) 112),Z3663,Z7258⟩,⟨(R Z1195 u85 85),(R u113 Z2558 113),Z6207,Z7382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7414,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1250,Z2669,Z6757⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z7534,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1561 96),(R (R u123 (R Z3047 u121 121) 123) u127 127),Z6873⟩,⟨⟨Z654,Z7737,Z654,Z654⟩,Z1906,Z3446,Z7166⟩,⟨⟨Z1022,(R Z7834 u122 122),Z1022,Z1022⟩,(R (R Z2187 u110 110) u122 122),Z3816,Z7282⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7453,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u89 Z1341 89),Z2748,Z6787⟩,⟨⟨(R u104 Z389 104),Z7553,(R u104 Z389 104),(R u104 Z389 104)⟩,(R u96 Z1652 96),(R (R Z3154 u121 121) u127 127),Z7069⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z7756 u122 122),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,Z1977,Z3506,Z7202⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z2314,Z3880,Z7310⟩⟩,⟨⟨⟨Z161,(R Z7471 u122 122),Z161,Z161⟩,(R u32 Z1425 32),(R (R Z2813 u51 51) u53 53),Z6809⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z7596,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1763,Z3321,Z7091⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z7782,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z2019,Z3632,Z7223⟩,⟨(R u21 Z1159 21),(R u48 (R Z2471 u40 40) 48),Z5098,Z7353⟩⟩,⟨⟨⟨(R u6 Z259 6),Z7495,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u89 Z1504 89),(R u104 Z2876 104),Z6851⟩,⟨⟨Z579,Z7614,Z579,Z579⟩,(R Z1844 u40 40),Z3372,(R Z7134 u122 122)⟩,⟨⟨(R Z983 u81 81),Z7807,(R Z983 u81 81),(R Z983 u81 81)⟩,(R u57 Z2095 57),Z3670,(R Z7262 u122 122)⟩,⟨(R Z1200 u85 85),(R u113 Z2604 113),Z6387,Z7387⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z7418,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z2677,(R Z6761 u122 122)⟩,⟨⟨Z344,Z7539,Z344,Z344⟩,(R u96 Z1599 96),Z3052,Z6880⟩,⟨⟨(R Z666 u73 73),Z7742,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1922,Z3462,Z7175⟩,⟨⟨Z1029,(R Z7847 u122 122),Z1029,Z1029⟩,Z2198,Z3823,(R Z7287 u122 122)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7457,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u89 Z1389 89),(R (R Z2759 u50 50) u53 53),Z6792⟩,⟨⟨(R Z481 u9 9),(R Z7558 u122 122),(R Z481 u9 9),(R Z481 u9 9)⟩,(R u113 (R u65 Z1704 65) 113),Z3176,Z7075⟩,⟨⟨Z735,Z7762,Z735,Z735⟩,Z1993,Z3522,Z7208⟩,⟨(R u21 Z1102 21),Z2339,Z4743,Z7314⟩⟩,⟨⟨⟨Z184,(R Z7476 u122 122),Z184,Z184⟩,(R u96 Z1446 96),(R Z2837 u127 127),(R Z6815 u122 122)⟩,⟨⟨Z548,Z7600,Z548,Z548⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3325,Z7098⟩,⟨⟨Z923,(R Z7788 u122 122),Z923,Z923⟩,(R u112 (R u104 Z2061 104) 112),Z3641,Z7249⟩,⟨(R u21 Z1164 21),(R u113 Z2511 113),Z5228,Z7361⟩⟩,⟨⟨⟨(R u6 Z267 6),Z7500,(R u6 Z267 6),(R u6 Z267 6)⟩,(R u32 Z1522 32),(R Z2888 u128 128),Z6857⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z7620 u122 122),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u104 Z1850 104),Z3384,Z7144⟩,⟨⟨(R Z988 u81 81),Z7814,(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R Z2133 u73 73) u121 121),Z3733,Z7267⟩,⟨(R u32 Z1210 32),(R u113 Z2614 113),Z6738,(R Z7396 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7404,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u96 Z1236 96),Z2647,Z6748⟩,⟨⟨Z308,Z7526,Z308,Z308⟩,(R u96 Z1548 96),(R u57 Z2950 57),Z6864⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z7627 u122 122),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,Z1860,Z3412,Z7154⟩,⟨⟨Z997,Z7822,Z997,Z997⟩,Z2145,Z3793,Z7273⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7445,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1326,(R u113 Z2712 113),Z6775⟩,⟨⟨Z351,Z7545,Z351,Z351⟩,(R u96 Z1606 96),Z3115,Z7045⟩,⟨⟨(R u6 Z676 6),Z7748,(R u6 Z676 6),(R u6 Z676 6)⟩,(R u6 Z1934 6),Z3495,Z7194⟩,⟨Z1037,(R u123 Z2235 123),Z3830,Z7298⟩⟩,⟨⟨⟨Z139,Z7463,Z139,Z139⟩,(R u89 Z1398 89),Z2784,Z6799⟩,⟨⟨Z503,Z7588,Z503,Z503⟩,(R (R Z1735 u33 33) u50 50),(R Z3234 u59 59),Z7082⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7772,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u104 Z2006 104),Z3589,Z7214⟩,⟨Z1139,(R (R Z2344 u110 110) u111 111),Z4923,Z7322⟩⟩,⟨⟨⟨Z192,(R Z7483 u122 122),Z192,Z192⟩,(R u96 Z1457 96),Z2844,Z6842⟩,⟨⟨(R Z560 u73 73),Z7606,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1815,Z3335,Z7103⟩,⟨⟨(R Z933 u81 81),Z7797,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u112 (R u104 Z2071 104) 112),Z3651,(R Z7254 u122 122)⟩,⟨Z1184,(R u113 Z2552 113),Z5563,Z7376⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R Z7408 u122 122),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,(R u96 Z1244 96),Z2665,Z6754⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z7531,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u96 Z1558 96),(R u123 Z3035 123),Z6869⟩,⟨⟨Z648,Z7734,Z648,Z648⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3424,(R Z7160 u122 122)⟩,⟨⟨Z1018,(R Z7827 u122 122),Z1018,Z1018⟩,Z2156,Z3800,Z7278⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7449,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u89 Z1336 89),(R u113 Z2724 113),Z6784⟩,⟨⟨(R Z378 u40 40),(R Z7549 u122 122),(R Z378 u40 40),(R Z378 u40 40)⟩,(R u96 Z1645 96),Z3151,Z7052⟩,⟨⟨Z694,Z7753,Z694,Z694⟩,Z1956,Z3501,Z7198⟩,⟨Z1041,Z2311,Z3868,(R Z7304 u122 122)⟩⟩,⟨⟨⟨Z158,Z7468,Z158,Z158⟩,(R u123 (R u89 Z1402 89) 123),Z2797,(R Z6803 u122 122)⟩,⟨⟨(R Z509 u73 73),Z7592,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1760,Z3317,Z7088⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7778,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u104 Z2013 104),Z3614,Z7220⟩,⟨(R (R Z1146 u70 70) u85 85),(R u48 Z2364 48),Z4969,Z7327⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7492,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1489 u25 25),Z2870,Z6847⟩,⟨⟨Z565,Z7611,Z565,Z565⟩,Z1822,Z3352,Z7130⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7802,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2083,Z3665,Z7259⟩,⟨(R Z1196 u85 85),(R Z2574 u122 122),Z6321,Z7383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7415,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u89 Z1281 89),Z2672,Z6758⟩,⟨⟨Z328,Z7535,Z328,Z328⟩,(R u32 Z1574 32),(R (R u123 (R Z3048 u121 121) 123) u127 127),(R Z6875 u122 122)⟩,⟨⟨Z658,(R Z7738 u122 122),Z658,Z658⟩,Z1918,Z3447,(R Z7167 u122 122)⟩,⟨⟨Z1025,(R Z7837 u122 122),Z1025,Z1025⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3817,Z7283⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7454,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1359 u122 122),Z2750,Z6788⟩,⟨⟨(R u104 Z398 104),(R Z7554 u122 122),(R u104 Z398 104),(R u104 Z398 104)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3156 u121 121),Z7072⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z7758,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,Z1988,Z3517,Z7205⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z2315,Z3881,Z7311⟩⟩,⟨⟨⟨(R Z163 u3 3),Z7473,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u96 Z1440 96),(R Z2834 u127 127),Z6810⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z7597,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1765,Z3322,(R Z7092 u122 122)⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z7784 u122 122),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2022,Z3633,(R Z7224 u122 122)⟩,⟨(R u21 Z1160 21),(R u113 Z2506 113),Z5100,Z7356⟩⟩,⟨⟨⟨(R u6 Z260 6),Z7496,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u89 Z1505 89),Z2879,(R Z6853 u122 122)⟩,⟨⟨Z593,(R Z7615 u122 122),Z593,Z593⟩,(R u104 Z1845 104),Z3375,Z7136⟩,⟨⟨(R Z984 u81 81),(R Z7809 u122 122),(R Z984 u81 81),(R Z984 u81 81)⟩,(R (R Z2105 u9 9) u33 33),Z3680,Z7264⟩,⟨Z1201,(R u113 Z2605 113),Z6733,(R Z7389 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z7419,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z2678,Z6763⟩,⟨⟨Z347,Z7540,Z347,Z347⟩,(R u96 Z1600 96),(R u123 Z3087 123),(R Z6882 u122 122)⟩,⟨⟨(R Z667 u73 73),Z7743,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1923,Z3488,Z7188⟩,⟨⟨Z1030,(R Z7850 u122 122),Z1030,Z1030⟩,Z2204,Z3824,Z7289⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7458 u122 122),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u123 (R u89 Z1390 89) 123),Z2776,Z6793⟩,⟨⟨(R Z483 u9 9),Z7560,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u113 (R u65 Z1705 65) 113),Z3181,Z7077⟩,⟨⟨Z749,(R Z7763 u122 122),Z749,Z749⟩,Z1994,Z3524,Z7209⟩,⟨(R u21 (R u6 Z1103 6) 21),Z2340,Z4785,Z7315⟩⟩,⟨⟨⟨Z188,Z7478,Z188,Z188⟩,(R u96 Z1450 96),(R Z2838 u127 127),Z6817⟩,⟨⟨Z555,Z7601,Z555,Z555⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3326,Z7099⟩,⟨⟨Z926,Z7790,Z926,Z926⟩,(R u112 (R u104 Z2064 104) 112),Z3642,Z7250⟩,⟨Z1167,(R u113 Z2516 113),Z5239,Z7362⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z7522,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,(R u32 Z1523 32),(R u57 (R u49 Z2898 49) 57),Z6859⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z7622,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u104 Z1851 104),Z3385,(R Z7149 u122 122)⟩,⟨⟨Z989,(R Z7816 u122 122),Z989,Z989⟩,(R (R Z2134 u73 73) u121 121),Z3756,Z7268⟩,⟨(R u32 Z1221 32),(R u123 (R u113 Z2615 113) 123),Z6739,Z7398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7405,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1238 96),(R (R Z2649 u50 50) u51 51),Z6749⟩,⟨⟨Z309,Z7527,Z309,Z309⟩,(R u96 Z1549 96),(R u57 Z2952 57),Z6865⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z7629,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R u104 Z1863 104),Z3415,(R Z7155 u122 122)⟩,⟨⟨Z998,Z7823,Z998,Z998⟩,Z2146,Z3794,Z7274⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7446,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1327,(R u113 Z2713 113),Z6779⟩,⟨⟨Z352,Z7546,Z352,Z352⟩,(R u32 Z1642 32),(R u57 Z3117 57),Z7047⟩,⟨⟨Z677,Z7749,Z677,Z677⟩,(R u6 Z1943 6),Z3496,Z7195⟩,⟨Z1038,(R (R Z2237 u108 108) u111 111),Z3831,Z7299⟩⟩,⟨⟨⟨Z141,Z7464,Z141,Z141⟩,(R u123 (R u89 Z1399 89) 123),Z2785,Z6800⟩,⟨⟨Z504,Z7589,Z504,Z504⟩,(R (R Z1736 u33 33) u50 50),(R u48 (R u32 Z3274 32) 48),Z7085⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7773 u122 122),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u104 Z2007 104),Z3594,Z7217⟩,⟨(R (R Z1142 u70 70) u85 85),(R (R Z2345 u110 110) u111 111),Z4929,Z7323⟩⟩,⟨⟨⟨Z193,Z7485,Z193,Z193⟩,(R u96 Z1458 96),(R Z2865 u40 40),Z6843⟩,⟨⟨(R Z561 u73 73),Z7607,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1817,Z3337,(R Z7104 u122 122)⟩,⟨⟨(R Z934 u81 81),Z7798,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u112 (R u104 Z2073 104) 112),Z3652,Z7256⟩,⟨Z1192,(R u113 Z2554 113),Z5564,Z7379⟩⟩⟩,⟨⟨⟨⟨Z35,Z7410,Z35,Z35⟩,(R u96 Z1245 96),Z2666,Z6755⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z7532,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u96 Z1559 96),(R u123 Z3045 123),Z6870⟩,⟨⟨Z652,Z7735,Z652,Z652⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3427,Z7162⟩,⟨⟨Z1019,Z7829,Z1019,Z1019⟩,Z2171,Z3810,Z7279⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7450 u122 122),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u89 Z1338 89),(R Z2731 u85 85),Z6785⟩,⟨⟨Z385,Z7551,Z385,Z385⟩,(R u96 Z1648 96),(R (R Z3152 u121 121) u127 127),Z7054⟩,⟨⟨Z703,Z7754,Z703,Z703⟩,(R u104 Z1962 104),Z3503,(R Z7199 u122 122)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z2312,Z3873,Z7306⟩⟩,⟨⟨⟨Z159,Z7469,Z159,Z159⟩,(R u123 Z1406 123),(R (R Z2809 u51 51) u53 53),Z6805⟩,⟨⟨(R Z510 u73 73),Z7593,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1761,Z3319,Z7089⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7779 u122 122),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2015,Z3617,Z7221⟩,⟨Z1148,(R u48 Z2403 48),Z4971,(R Z7329 u122 122)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z7493,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,(R u89 Z1498 89),(R u104 Z2872 104),Z6848⟩,⟨⟨Z567,Z7612,Z567,Z567⟩,Z1828,Z3357,Z7132⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7803,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u57 Z2086 57),Z3666,Z7260⟩,⟨(R Z1197 u85 85),(R u113 Z2602 113),Z6323,Z7384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7416,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u89 (R Z1302 u81 81) 89) u121 121),Z2675,Z6759⟩,⟨⟨Z334,(R Z7536 u122 122),Z334,Z334⟩,(R u32 Z1579 32),(R u123 (R Z3049 u121 121) 123),Z6877⟩,⟨⟨Z660,Z7740,Z660,Z660⟩,Z1919,Z3449,(R Z7171 u122 122)⟩,⟨⟨Z1027,(R Z7841 u122 122),Z1027,Z1027⟩,Z2189,Z3820,(R Z7284 u122 122)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7455,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1360,(R (R Z2756 u50 50) u53 53),Z6789⟩,⟨⟨Z459,Z7556,Z459,Z459⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z3157 u121 121) u127 127),Z7073⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z7759,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,Z1989,Z3519,Z7206⟩,⟨Z1095,Z2318,Z4734,Z7312⟩⟩,⟨⟨⟨(R Z164 u3 3),Z7474,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u96 Z1444 96),(R Z2835 u127 127),Z6811⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z7598,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R Z1786 u33 33) u51 51),Z3323,Z7094⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z7786,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R Z2029 u111 111),Z3635,Z7226⟩,⟨(R u21 Z1161 21),(R u113 Z2507 113),Z5150,Z7358⟩⟩,⟨⟨⟨(R u6 Z265 6),Z7497,(R u6 Z265 6),(R u6 Z265 6)⟩,(R u89 Z1511 89),(R u104 Z2882 104),Z6855⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z7617,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1847,Z3378,Z7140⟩,⟨⟨(R Z985 u81 81),Z7811,(R Z985 u81 81),(R Z985 u81 81)⟩,Z2110,Z3699,Z7265⟩,⟨(R u32 Z1206 32),(R u123 (R u113 Z2612 113) 123),Z6734,Z7391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7420 u122 122),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1307,Z2679,Z6764⟩,⟨⟨Z348,Z7541,Z348,Z348⟩,(R u96 Z1601 96),(R (R (R Z3104 u108 108) u122 122) u128 128),Z7039⟩,⟨⟨(R Z669 u73 73),Z7744,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1924,Z3489,Z7189⟩,⟨Z1031,(R u123 Z2229 123),Z3825,(R Z7291 u122 122)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7460,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u123 Z1395 123),Z2781,Z6796⟩,⟨⟨(R Z484 u9 9),(R Z7561 u122 122),(R Z484 u9 9),(R Z484 u9 9)⟩,Z1712,Z3193,Z7078⟩,⟨⟨Z761,Z7765,Z761,Z761⟩,Z1996,Z3525,Z7210⟩,⟨(R u21 (R u6 Z1105 6) 21),Z2341,Z4799,Z7316⟩⟩,⟨⟨⟨Z189,Z7479,Z189,Z189⟩,(R u96 Z1451 96),(R Z2839 u127 127),Z6839⟩,⟨⟨Z556,(R Z7602 u122 122),Z556,Z556⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3327,Z7100⟩,⟨⟨(R Z930 u81 81),(R Z7791 u122 122),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u112 (R u104 Z2065 104) 112),Z3644,Z7251⟩,⟨Z1173,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z5289,(R Z7367 u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z270 u5 5) 6),Z7523,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,(R u32 Z1535 32),(R u57 (R u49 Z2901 49) 57),(R Z6860 u122 122)⟩,⟨⟨Z618,Z7623,Z618,Z618⟩,Z1854,Z3388,Z7151⟩,⟨⟨Z992,Z7818,Z992,Z992⟩,(R (R Z2135 u73 73) u121 121),Z3758,(R Z7269 u122 122)⟩,⟨(R u96 Z1229 96),(R u123 (R u113 Z2616 113) 123),Z6741,Z7401⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26798 ok26798)
