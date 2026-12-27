import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s33936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981891932693938220) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 7453367388276404027404) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480325) (lf 9076743931454231822374) (lf 15906480325) (lf 15906480325)) (lf 14020102025499227553852)) (node (node (lf 112711552966797) (lf 1080981571400237142) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322573477) (lf 115458251046926) (lf 134702322573477) (lf 134702322573477)) (node (lf 135254360244374) (lf 8707773037675025088580) (lf 135254360244374) (lf 135254360244374)) (lf 3244315)) (node (node (lf 10256777031044749778950) (lf 16509747233) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 138001394393267) (lf 9076689879462610255894) (lf 138001394393267) (lf 138001394393267)) (lf 15906676901) (lf 3293523)) (node (node (lf 105014032031887) (lf 135249057988616) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412128261) (lf 134151425392676) (lf 46734412128261) (lf 46734412128261)) (lf 16175177905) (lf 734172511369134104))) (node (node (node (lf 2617368583) (lf 963869287243235380) (lf 2617368583) (lf 2617368583)) (node (lf 11142112670088899641358) (lf 9003074034455920082956) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465225) (lf 129755526299716) (lf 5436465225) (lf 5436465225)) (lf 17114783935)) (node (node (lf 87420906365067) (lf 5829873768000938803216) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107957927) (lf 7748542316153569624078) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694811) (lf 9224480031222948347974) (lf 67626072694811) (lf 67626072694811)) (lf 3309861)) (node (node (lf 12416393367) (lf 6051171642093026263048) (lf 12416393367) (lf 12416393367)) (node (lf 8389107765) (lf 8707610884998695272474) (lf 8389107765) (lf 8389107765)) (lf 16711753897) (lf 3424615)) (node (node (lf 1315079681447624741) (lf 7748542312855034740744) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 4899528711) (lf 9002902910864219226148) (lf 4899528711) (lf 4899528711)) (lf 1117027413064843444) (lf 774708756574732316))) (node (node (node (lf 110512261177481) (lf 954865386523361338) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703057) (lf 9224047654872394416142) (lf 7583703057) (lf 7583703057)) (node (lf 119861130453186) (lf 134154512400466) (lf 119861130453186) (lf 119861130453186)) (lf 3416479)) (node (node (lf 44531361882121) (lf 7822194193255813709854) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 6125057705276382412822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2072795) (lf 3350935)) (node (node (lf 120407060603019) (lf 9076473698983914684424) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341807) (lf 7748515301152875118618) (lf 4228341807) (lf 4228341807)) (lf 68726792233005) (lf 3408249)) (node (node (lf 3691307015) (lf 90169349013516) (lf 3691307015) (lf 3691307015)) (node (lf 13490512069) (lf 107763280150566) (lf 13490512069) (lf 13490512069)) (lf 136356019486902) (lf 1134996726765027356))) (node (node (node (lf 24740957921293) (lf 963882481382768716) (lf 24740957921293) (lf 24740957921293)) (node (lf 837769598330101922) (lf 9002749776382260445198) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 1761367) (lf 7453376416366379712562) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 14295670937) (lf 1107967980363235350) (lf 14295670937) (lf 14295670937)) (node (lf 16711622839) (lf 108861718052886) (lf 16711622839) (lf 16711622839)) (lf 8523604047) (lf 3342663)) (node (node (lf 1286299) (lf 9224110701968642834440) (lf 1286299) (lf 1286299)) (node (lf 17114325151) (lf 91270471270436) (lf 17114325151) (lf 17114325151)) (lf 17114685647) (lf 3473789)) (node (node (lf 11342766245) (lf 9076545758776975998988) (lf 11342766245) (lf 11342766245)) (node (lf 8634058124478159274122) (lf 8707745999584586399782) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69827243499579) (lf 981877088682983464)))) (node (node (node (node (lf 13020446858) (lf 1144008874291871788) (lf 13020446858) (lf 13020446858)) (node (lf 130304007577741) (lf 9076680866765797359628) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 9224471006431507546150) (lf 1695823) (lf 1695823)) (lf 139105067245757)) (node (node (lf 918828892453707914) (lf 1080983770423492698) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685058213) (lf 137448483930126) (lf 12685058213) (lf 12685058213)) (node (lf 5973401625) (lf 9003074065242245660740) (lf 5973401625) (lf 5973401625)) (lf 3375389)) (node (node (lf 100615985504407) (lf 1126034055449444385) (lf 100615985504407) (lf 100615985504407)) (node (lf 138001528610971) (lf 9076743922658138800150) (lf 138001528610971) (lf 138001528610971)) (lf 974919) (lf 3490133)) (node (node (lf 104464276209814) (lf 8707664918298619166728) (lf 104464276209814) (lf 104464276209814)) (node (lf 1459212463857246212) (lf 7453286336677250744356) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 68727329169461) (lf 774708756306296856))) (node (node (node (lf 4765048839) (lf 1135006073083625524) (lf 4765048839) (lf 4765048839)) (node (lf 11879702671) (lf 9224479999337111142412) (lf 11879702671) (lf 11879702671)) (node (lf 5436448785) (lf 111063962566726) (lf 5436448785) (lf 5436448785)) (lf 1056889)) (node (node (lf 113810124972175) (lf 7895909108658213191704) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802102669479) (lf 8707809036785230168078) (lf 135802102669479) (lf 135802102669479)) (node (lf 16846119123) (lf 9224317903835385970762) (lf 16846119123) (lf 16846119123)) (lf 3424553)) (node (node (lf 1269787) (lf 7305550239107557474312) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 107762474844186) (lf 12685107381) (lf 12685107381)) (lf 136354744303784) (lf 3342701)) (node (node (lf 99517413531813) (lf 9224470989938833129480) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839052807) (lf 8707773020082839044132) (lf 5839052807) (lf 5839052807)) (lf 69827109511255) (lf 819744752848519196))) (node (node (node (lf 109962438246537) (lf 1080966176089964602) (lf 109962438246537) (lf 109962438246537)) (node (lf 16174686383) (lf 6567734522651896659982) (lf 16174686383) (lf 16174686383)) (node (lf 1531287650886656082) (lf 135255768875116) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3547567)) (node (node (lf 82209907429036952849072136) (lf 9371783745845017919518) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 7453223278585886048278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1745053) (lf 3506497)) (node (node (lf 120409073868939) (lf 7231817306008113594376) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341879) (lf 7453376403172240179226) (lf 8523341879) (lf 8523341879)) (lf 1639378441399271468) (lf 3539321)) (node (node (lf 95668787273890) (lf 7748371178268217606156) (lf 95668787273890) (lf 95668787273890)) (node (lf 110514207752328) (lf 129753513033766) (lf 110514207752328) (lf 110514207752328)) (lf 13872528070710259515480) (lf 819744752982736926))) (node (node (node (lf 42333143932933) (lf 1117004868713644108) (lf 42333143932933) (lf 42333143932933)) (node (lf 1482805) (lf 7231871352502177021966) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 8707773027779420438578) (lf 65426781003847) (lf 65426781003847)) (lf 3490065)) (node (node (lf 116560313417880) (lf 11141128230) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416524441) (lf 134150485868566) (lf 12416524441) (lf 12416524441)) (lf 1925349) (lf 3195211)) (node (node (lf 12684861581) (lf 7305658325498614562824) (lf 12684861581) (lf 12684861581)) (node (lf 1564849) (lf 7453232293481722200100) (lf 1564849) (lf 1564849)) (lf 139654084772014) (lf 3383707)) (node (node (lf 12416524455) (lf 108861046964236) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 7748524314949199642662) (lf 42336231399437) (lf 42336231399437)) (lf 1702429936633724986) (lf 1134999476013858856)))) (node (node (node (node (lf 2483134469) (lf 981880387217866798) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 8707754992490189996044) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322848423588720623686) (lf 115460666966066) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 16980484285)) (node (node (lf 43433863553039) (lf 1135039058432458864) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 8707664921597154050062) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 9002920943954426413126) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 100066162573463) (lf 6124949611188743929864) (lf 100066162573463) (lf 100066162573463)) (node (lf 1126004373065261210) (lf 7748371185964799000602) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16175112393) (lf 3391835)) (node (node (lf 270365) (lf 7305793433487435923464) (lf 270365) (lf 270365)) (node (lf 1026937276696404162) (lf 7453367401470543560740) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1675407238955171892) (lf 878304192119652376))) (node (node (node (lf 79790579942186610048679940) (lf 954863187500105782) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226767) (lf 82472901722126) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846528083) (lf 135253218738246) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3195139)) (node (node (lf 113811198828687) (lf 7822131139562495524888) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322675) (lf 9076861011850404134926) (lf 135802505322675) (lf 135802505322675)) (node (lf 16846119067) (lf 9224480033421971603530) (lf 16846119067) (lf 16846119067)) (lf 3195187)) (node (node (lf 50031738740763) (lf 9076437670186895654920) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 129752707727386) (lf 12685058221) (lf 12685058221)) (lf 15906726091) (lf 3482023)) (node (node (lf 1026919682631049378) (lf 82472767504396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 113263121064130) (lf 8707809048879858073636) (lf 113263121064130) (lf 113263121064130)) (lf 8523800631) (lf 918823944650850332))) (node (node (node (lf 10403029131) (lf 918844286085726280) (lf 10403029131) (lf 10403029131)) (node (lf 11879653521) (lf 9002704740385986658318) (lf 11879653521) (lf 11879653521)) (node (lf 1745107) (lf 137455463252086) (lf 1745107) (lf 1745107)) (lf 3260681)) (node (node (lf 97316511015049) (lf 8855392013067104190508) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655849) (lf 9224110709665224228886) (lf 3825655849) (lf 3825655849)) (lf 1135026967093543068) (lf 3195205)) (node (node (lf 981886983818403978) (lf 6567779555349635563528) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325103) (lf 9002920919765170602010) (lf 12819325103) (lf 12819325103)) (lf 8855504637150434525356) (lf 3244411)) (node (node (lf 26940786663461) (lf 9224110704167666089996) (lf 26940786663461) (lf 26940786663461)) (node (lf 181424653697099) (lf 7231925408891845099558) (lf 181424653697099) (lf 181424653697099)) (lf 16712130805) (lf 963877533244899358))) (node (node (node (lf 9887797121270329483268) (lf 981897979403911246) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 64324987412517) (lf 8707610878401625505806) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 9002956961756329164850) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277079)) (node (node (lf 30238650343447) (lf 13153894433) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 7748434234160559046678) (lf 1531963) (lf 1531963)) (lf 1925283) (lf 3342667)) (node (node (lf 17044242358287) (lf 9224119709167897591816) (lf 17044242358287) (lf 17044242358287)) (node (lf 104466222612656) (lf 9076545771971115532324) (lf 104466222612656) (lf 104466222612656)) (lf 1974385) (lf 774708755769425936)) (node (node (lf 101716168319113) (lf 134149814779916) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 9224263840848648126502) (lf 59928551661581) (lf 59928551661581)) (lf 1144052860663447770) (lf 837764099630121004)))) (node (node (node (node (lf 1543577607) (lf 837768497676632116) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877965025420) (lf 8707773006888699510796) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13893197967) (lf 137450899849266) (lf 13893197967) (lf 13893197967)) (lf 14093889002893308837950)) (node (node (lf 9961593097067841052678) (lf 5756068777307456864272) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 65424633258007) (lf 7453376396575170412558) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626341195859) (lf 9224317901636362715206) (lf 67626341195859) (lf 67626341195859)) (lf 3178789)) (node (node (lf 1253401) (lf 7305541231908302716936) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 91269800181786) (lf 4094124077) (lf 4094124077)) (lf 15369576617) (lf 3440993)) (node (node (lf 1368227) (lf 7453376393276635529224) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 9076680879959936892964) (lf 5302198343) (lf 5302198343)) (lf 134705544077493) (lf 1134996726496591896))) (node (node (node (lf 79791760605869320014209030) (lf 981891933365026870) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719377) (lf 7748308128972945932302) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 134153975529546) (lf 120410953392339) (lf 120410953392339)) (lf 3293443)) (node (node (lf 927837191354318991) (lf 6862900449926877265948) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015642742935) (lf 84672461881366) (lf 105015642742935) (lf 105015642742935)) (node (lf 138003407790235) (lf 9224480052113669275756) (lf 138003407790235) (lf 138003407790235)) (lf 3326259)) (node (node (lf 1270064576834289691) (lf 82472499068936) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091053) (lf 7305712378589747757082) (lf 16980091053) (lf 16980091053)) (lf 1941613) (lf 3277173)) (node (node (lf 30239321546759) (lf 7231817308207136849932) (lf 30239321546759) (lf 30239321546759)) (node (lf 40136939708425) (lf 9076897052742051069988) (lf 40136939708425) (lf 40136939708425)) (lf 136905775308983) (lf 981874339434151964))) (node (node (node (lf 13624369291) (lf 981894680869027912) (lf 13624369291) (lf 13624369291)) (node (lf 168228903354419) (lf 7305649321597894688782) (lf 168228903354419) (lf 168228903354419)) (node (lf 16443416773) (lf 8707746006181656166450) (lf 16443416773) (lf 16443416773)) (lf 3244301)) (node (node (lf 96766755192968) (lf 9395511308) (lf 96766755192968) (lf 96766755192968)) (node (lf 8120639513) (lf 7748380190965030502422) (lf 8120639513) (lf 8120639513)) (lf 6376087583) (lf 3342661)) (node (node (lf 10478020867438799962124) (lf 7748371176069194350600) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819292319) (lf 9003074042152501477402) (lf 12819292319) (lf 12819292319)) (lf 16175161519) (lf 3375485)) (node (node (lf 10920724719606218145800) (lf 7305658327697637818380) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113813212455051) (lf 9224173768856100552742) (lf 113813212455051) (lf 113813212455051)) (lf 2056315) (lf 774711505823563816))) (node (node (node (lf 112709673787531) (lf 981901280086278228) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025331) (lf 97866064740366) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 7453376426261984362564) (lf 135804116066455) (lf 135804116066455)) (lf 3424537)) (node (node (lf 47830836371463) (lf 13557047370) (lf 47830836371463) (lf 47830836371463)) (node (lf 67624193450035) (lf 7453367393773962166294) (lf 67624193450035) (lf 67624193450035)) (lf 1876165) (lf 3162451)) (node (node (lf 86441664369572614550798350) (lf 111059801817096) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 108862657576996) (lf 1728707) (lf 1728707)) (lf 13577380161132188794928) (lf 981874338628845584)) (node (node (lf 12416524425) (lf 7305712370893166362636) (lf 12416524425) (lf 12416524425)) (node (lf 130305886871749) (lf 9076707902657212792870) (lf 130305886871749) (lf 130305886871749)) (lf 2072701) (lf 927836092177694764))))) (node (node (node (node (node (lf 17314136068) (lf 1080958479508570156) (lf 17314136068) (lf 17314136068)) (node (lf 59926403915789) (lf 7748515293456293724172) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758931085) (lf 9224317884044176670758) (lf 13758931085) (lf 13758931085)) (lf 14020102025498824900668)) (node (node (lf 774704907479523466) (lf 1135024764781297750) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16443154611) (lf 129751902421006) (lf 16443154611) (lf 16443154611)) (node (lf 1108003719927611542) (lf 9224281871739832057924) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277083)) (node (node (lf 10256777044239291973655) (lf 16778215457) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 138001394393243) (lf 7748542320551616135190) (lf 138001394393243) (lf 138001394393243)) (lf 16443547845) (lf 3342675)) (node (node (lf 105014031999119) (lf 137448081276936) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459212463857270853) (lf 135250937036836) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2007157) (lf 878287699444989976))) (node (node (node (lf 4764852231) (lf 981883685752750132) (lf 4764852231) (lf 4764852231)) (node (lf 1360121175480778766) (lf 9224434963340837355532) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 7583965263) (lf 134153572876356) (lf 7583965263) (lf 7583965263)) (lf 140204511772862)) (node (node (lf 96216999387275) (lf 7822194185559232315408) (lf 96216999387275) (lf 96216999387275)) (node (lf 101717107957911) (lf 8707773007988211138574) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626072629275) (lf 8707809069770579001418) (lf 67626072629275) (lf 67626072629275)) (lf 3326245)) (node (node (lf 101715094462601) (lf 6124958618387998687240) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 9002758790178584969242) (lf 4094009373) (lf 4094009373)) (lf 136355549839560) (lf 3178861)) (node (node (lf 1315075283132653572) (lf 9002920909869565952008) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 5839118407) (lf 9076689887159191650340) (lf 5839118407) (lf 5839118407)) (lf 1135041811574325428) (lf 783715955829489692))) (node (node (node (lf 110512261243017) (lf 963872585778118714) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702701) (lf 6051225688587089690638) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 135254024044626) (lf 1744981) (lf 1744981)) (lf 3449251)) (node (node (lf 82208726765350394861289480) (lf 6863008537417445982238) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9076653869361651925158) (lf 90170020102166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1794205) (lf 3408193)) (node (node (lf 102815008776331) (lf 9224047651573859532808) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341791) (lf 8707745992987516633114) (lf 4228341791) (lf 4228341791)) (lf 1639378441600868428) (lf 3424633)) (node (node (lf 10846928735012546469894) (lf 7231862344203410636812) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 110514274869385) (lf 108862791794726) (lf 110514274869385) (lf 110514274869385)) (lf 1144050661371592886) (lf 1144003926019784732))) (node (node (node (lf 42333143965709) (lf 963882483530252364) (lf 42333143965709) (lf 42333143965709)) (node (lf 100067639189666) (lf 9076536752677232869390) (lf 100067639189666) (lf 100067639189666)) (node (lf 48934106587207) (lf 7748524321546269409330) (lf 48934106587207) (lf 48934106587207)) (lf 3244303)) (node (node (lf 14295670941) (lf 10335035418) (lf 14295670941) (lf 14295670941)) (node (lf 12416622761) (lf 111060741341206) (lf 12416622761) (lf 12416622761)) (lf 6375989279) (lf 3457353)) (node (node (lf 103914386186381) (lf 91268592222216) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788214909369626001440) (lf 6567788577942053109796) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15772278959) (lf 3506557)) (node (node (lf 97318121824393) (lf 9224119711366920847372) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 9076680881059448520742) (lf 1679437) (lf 1679437)) (lf 1702429936701104218) (lf 981891932425502760)))) (node (node (node (node (lf 872488965) (lf 837765199141748782) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 9224254819355742208012) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139599) (lf 107764085456946) (lf 44535523139599) (lf 44535523139599)) (lf 139105067180221)) (node (node (lf 1171471) (lf 1117012565295038554) (lf 1171471) (lf 1171471)) (node (lf 16443220149) (lf 7305712371992677990414) (lf 16443220149) (lf 16443220149)) (node (lf 5973385289) (lf 9224434994127162933316) (lf 5973385289) (lf 5973385289)) (lf 3391773)) (node (node (lf 118208171548823) (lf 1126034055919255668) (lf 118208171548823) (lf 118208171548823)) (node (lf 138001260109979) (lf 9224480004834669281302) (lf 138001260109979) (lf 138001260109979)) (lf 974887) (lf 3359063)) (node (node (lf 104464276209806) (lf 9002812823478508863496) (lf 104464276209806) (lf 104464276209806)) (node (lf 117111747322053) (lf 7748434241857140441124) (lf 117111747322053) (lf 117111747322053)) (lf 1675407239156768852) (lf 810737553325326360))) (node (node (node (lf 1122313) (lf 837769597188259894) (lf 1122313) (lf 1122313)) (node (lf 105015105872015) (lf 5682272792713718054926) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 115462009143366) (lf 7583965201) (lf 7583965201)) (lf 1056881)) (node (node (lf 113811198713999) (lf 8043483061248158040088) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669463) (lf 9002956941965119864846) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569883) (lf 9003074068540780544074) (lf 14698569883) (lf 14698569883)) (lf 3359023)) (node (node (lf 32437673631771) (lf 7453124191697502322696) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 108861986488346) (lf 12685107373) (lf 12685107373)) (lf 136355549610152) (lf 3285391)) (node (node (lf 810742502202319010) (lf 6051171644292049518604) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12027664488512367419398) (lf 9002920925262728740900) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 8121147447) (lf 878301993364799516))) (node (node (node (lf 109962438312073) (lf 1116994973108994106) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879686313) (lf 7305604285601620901902) (lf 11879686313) (lf 11879686313)) (node (lf 1531287650886656068) (lf 137454792163436) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3178761)) (node (node (lf 82209907429036952849055752) (lf 8043699245025388494892) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653868811560468630) (lf 7748371183765775745046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2072781) (lf 3522881)) (node (node (lf 837756402579759242) (lf 9224065665972369047560) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228243487) (lf 7748524308352129875994) (lf 4228243487) (lf 4228243487)) (lf 132507057627309) (lf 3162491)) (node (node (lf 100066833784994) (lf 8707601870102859120652) (lf 100066833784994) (lf 100066833784994)) (node (lf 1663051) (lf 134151559610406) (lf 1663051) (lf 1663051)) (lf 113643749955258445950812216) (lf 837759151492251678))) (node (node (node (lf 42334217805837) (lf 1135019267223158860) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579237) (lf 7305658328797149446158) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 9002920932959310135346) (lf 47834326425623) (lf 47834326425623)) (lf 3162391)) (node (node (lf 14228553880) (lf 891803990382395425) (lf 14228553880) (lf 14228553880)) (node (lf 16711622825) (lf 135249997512726) (lf 16711622825) (lf 16711622825)) (lf 1876163) (lf 3244363)) (node (node (lf 1286285) (lf 7453232278088559411208) (lf 1286285) (lf 1286285)) (node (lf 1548473) (lf 7748380198661611896868) (lf 1548473) (lf 1548473)) (lf 131957100495022) (lf 734170311808974864)) (node (node (lf 11342766217) (lf 111060070252556) (lf 11342766217) (lf 11342766217)) (node (lf 59928551710733) (lf 8707755006783841157158) (lf 59928551710733) (lf 59928551710733)) (lf 140204713140411) (lf 783720904101576748)))) (node (node (node (node (lf 4630618117) (lf 1080959579020197934) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580074636) (lf 9002902897670079692812) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322848423588720590862) (lf 129754318340146) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1139548161054703804)) (node (node (lf 43432789794823) (lf 1135039060579942512) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339772796967) (lf 7748515294555805351950) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 9076707920249398837318) (lf 8120901657) (lf 8120901657)) (lf 3522845)) (node (node (lf 117658348617879) (lf 76974940848136) (lf 117658348617879) (lf 117658348617879)) (node (lf 1126003273486450842) (lf 8707601877799440515098) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16175112361) (lf 3318163)) (node (node (lf 270361) (lf 7453367386077380771848) (lf 270361) (lf 270361)) (node (lf 1026937276964839618) (lf 7748515306650433257508) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 139104933028053) (lf 918823944382414872))) (node (node (node (lf 79791760533807327459983364) (lf 963870386754863158) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 855780697969049742) (lf 6567716508253387145230) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823237144659) (lf 137452242026566) (lf 185823237144659) (lf 185823237144659)) (lf 3227907)) (node (node (lf 783713206245908618) (lf 9150296712871999160344) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 100617327796375) (lf 9224434964440348983310) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 9076861049233799479378) (lf 138003407855819) (lf 138003407855819)) (lf 3227955)) (node (node (lf 1270046982769180699) (lf 5682272789415183171592) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685058205) (lf 134150754304026) (lf 12685058205) (lf 12685058205)) (lf 2056427) (lf 3506545)) (node (node (lf 1368103) (lf 8707538819708075819020) (lf 1368103) (lf 1368103)) (node (lf 117661167575234) (lf 9076743930354720194596) (lf 117661167575234) (lf 117661167575234)) (lf 7986667575) (lf 927831143905607708))) (node (node (node (lf 13624254603) (lf 918844288233209928) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 6125057700878335901710) (lf 16174686377) (lf 16174686377)) (node (lf 134704470319301) (lf 7305793456577180106802) (lf 134704470319301) (lf 134704470319301)) (lf 3293449)) (node (node (lf 97316510998665) (lf 8043618181331607306286) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639543) (lf 91269531746326) (lf 8120639543) (lf 8120639543)) (lf 6376087639) (lf 3227973)) (node (node (lf 981886983952621706) (lf 7231862342004387381256) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325087) (lf 9076707896060143026202) (lf 12819325087) (lf 12819325087)) (lf 9298226494919463764140) (lf 3277179)) (node (node (lf 31338833174565) (lf 91268860657676) (lf 31338833174565) (lf 31338833174565)) (node (lf 181425459003467) (lf 7453286337776762372134) (lf 181425459003467) (lf 181425459003467)) (lf 16712130745) (lf 981874339568369694))) (node (node (node (lf 9887797121271134789636) (lf 1135020366734786638) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64325255864357) (lf 9002758783581515202574) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 9076743938051301589042) (lf 135804116164807) (lf 135804116164807)) (lf 3326231)) (node (node (lf 47830836387863) (lf 13288128545) (lf 47830836387863) (lf 47830836387863)) (node (lf 33539064487963) (lf 8707664925995200561174) (lf 33539064487963) (lf 33539064487963)) (lf 128658162860194) (lf 3440973)) (node (node (lf 52228882915351) (lf 97865662087176) (lf 52228882915351) (lf 52228882915351)) (node (lf 1614019) (lf 9224119724561060380708) (lf 1614019) (lf 1614019)) (lf 1657395039200706608) (lf 837759150552727568)) (node (node (lf 12416524453) (lf 135249326424076) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 7748542329347709157414) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1144052860663447738) (lf 900814494413422636)))) (node (node (node (node (lf 2617319431) (lf 900818892459933748) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 9002920912068589207564) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13893165199) (lf 108864805060676) (lf 13893165199) (lf 13893165199)) (lf 17114816759)) (node (node (lf 9961593105863934074886) (lf 5829855753602429288464) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 65424633159703) (lf 8707754993589701623822) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905947) (lf 9224434995226674561094) (lf 52232909905947) (lf 52232909905947)) (lf 3195173)) (node (node (lf 10330573028833030774806) (lf 8707493781512778776584) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124061) (lf 7231871359099246788634) (lf 4094124061) (lf 4094124061)) (lf 16712081609) (lf 3473761)) (node (node (lf 1466531) (lf 8707754990291166740488) (lf 1466531) (lf 1466531)) (node (lf 43435608825863) (lf 9224254832549881741348) (lf 43435608825863) (lf 43435608825863)) (lf 1135043461982748884) (lf 734173611149213724))) (node (node (node (lf 79791760605869320014209028) (lf 1080971125167358006) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7583703087) (lf 8707538820807587446798) (lf 7583703087) (lf 7583703087)) (node (lf 981902380739748034) (lf 135253487173706) (lf 981902380739748034) (lf 981902380739748034)) (lf 3318163)) (node (node (lf 927837191354310794) (lf 9297870667660967264284) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 135802505322663) (lf 8707556839604143472662) (lf 135802505322663) (lf 135802505322663)) (lf 1126020317460381850) (lf 3424565)) (node (node (lf 87421711769739) (lf 6567716504954852261896) (lf 87421711769739) (lf 87421711769739)) (node (lf 16980091037) (lf 8707664928194223816730) (lf 16980091037) (lf 16980091037)) (lf 68727060930637) (lf 3309941)) (node (node (lf 3691323431) (lf 7748326142271943819276) (lf 3691323431) (lf 3691323431)) (node (lf 44535120437257) (lf 9224471005331995918372) (lf 44535120437257) (lf 44535120437257)) (lf 140204310192311) (lf 1080953531236483100))) (node (node (node (lf 909811796654784651) (lf 1135017068199903304) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 168229171789875) (lf 7453223274187839537166) (lf 168229171789875) (lf 168229171789875)) (node (lf 1745093) (lf 9002893911361545863218) (lf 1745093) (lf 1745093)) (lf 3293453)) (node (node (lf 96766755176584) (lf 9396297740) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416639157) (lf 9076545764274534137878) (lf 12416639157) (lf 12416639157)) (lf 6376054863) (lf 3162439)) (node (node (lf 1279055281669775372) (lf 8707601867903835865096) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 17114325175) (lf 9076861018447473901594) (lf 17114325175) (lf 17114325175)) (lf 17114734799) (lf 3391869)) (node (node (lf 97318121824421) (lf 7748380185467472363532) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058124478226456770) (lf 7305793449980110340134) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 69827377979483) (lf 837761900606865448))) (node (node (node (lf 95118293082253) (lf 1135023665269669972) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685058227) (lf 107761669537806) (lf 12685058227) (lf 12685058227)) (node (lf 135254360342726) (lf 7748524331441874059332) (lf 135254360342726) (lf 135254360342726)) (lf 3490073)) (node (node (lf 47832447049751) (lf 14093533217) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450011) (lf 7748515298953851863062) (lf 67624193450011) (lf 67624193450011)) (lf 1876133) (lf 3195219)) (node (node (lf 86441664369572614550765582) (lf 115457848393736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 111061680865316) (lf 1613893) (lf 1613893)) (lf 1974509) (lf 981891930814890000)) (node (node (lf 6789194545579406164104) (lf 7453286323483111211020) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 112713566560397) (lf 9224281855247157641254) (lf 112713566560397) (lf 112713566560397)) (lf 68727732084845) (lf 954857689941966892))))) (node (node (node (node (node (lf 1335435) (lf 1116987276527599660) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 8707745985290935238668) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 9003074048749571244070) (lf 15906480269) (lf 15906480269)) (lf 139105067245805)) (node (node (lf 918820095555379338) (lf 1144031966183538774) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416622757) (lf 134149948997646) (lf 12416622757) (lf 12416622757)) (node (lf 5973401685) (lf 9076743947946906239044) (lf 5973401685) (lf 5973401685)) (lf 3293467)) (node (node (lf 10256777044238889312262) (lf 1062958370958917665) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015911276699) (lf 9002920917566147346454) (lf 105015911276699) (lf 105015911276699)) (lf 16443547813) (lf 3391829)) (node (node (lf 855771350710796430) (lf 7231925392399170682888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1459208065542299652) (lf 137449960325156) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 68727597867093) (lf 734173610880778264))) (node (node (node (lf 2617434119) (lf 981891933230809140) (lf 2617434119) (lf 2617434119)) (node (lf 97318524477583) (lf 9076897039547911536652) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465169) (lf 135253084520516) (lf 5436465169) (lf 5436465169)) (lf 1056895)) (node (node (lf 113809185431691) (lf 5829873772398985314328) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802102669491) (lf 9002920913168100835342) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844702937114) (lf 9002956974950468698186) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211559)) (node (node (lf 12416393353) (lf 78074452492296) (lf 12416393353) (lf 12416393353)) (node (lf 8389107757) (lf 9224119719063502241818) (lf 8389107757) (lf 8389107757)) (lf 136355549839528) (lf 3244397)) (node (node (lf 1315079681179164676) (lf 9224317867551502254088) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 47834057990151) (lf 9224263839749136498724) (lf 47834057990151) (lf 47834057990151)) (lf 2023543) (lf 878297595318222876))) (node (node (node (lf 92369178460297) (lf 981886984287633466) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879702697) (lf 6125012664882062114830) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 137453047332946) (lf 48933972369477) (lf 48933972369477)) (lf 3482023)) (node (node (lf 82209907356971112272592904) (lf 9150422816960100646942) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651925142) (lf 7231862349700968775702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1745101) (lf 3440961)) (node (node (lf 120407194820747) (lf 6125012661583527231496) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341883) (lf 9076680874462378754074) (lf 8523341883) (lf 8523341883)) (lf 1639378441600868396) (lf 3449251)) (node (node (lf 100617059377319) (lf 7305649320498383061004) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512009) (lf 111061815083046) (lf 13490512009) (lf 13490512009)) (lf 139654554370230) (lf 774708756708950046))) (node (node (node (lf 42334217707533) (lf 981896879892283468) (lf 42334217707533) (lf 42334217707533)) (node (lf 102266662445218) (lf 91268994875406) (lf 102266662445218) (lf 102266662445218)) (node (lf 52232641470535) (lf 9076689894855773044786) (lf 52232641470535) (lf 52232641470535)) (lf 3375377)) (node (node (lf 12080873624) (lf 11006148641) (lf 12080873624) (lf 12080873624)) (node (lf 12416622745) (lf 115458787917846) (lf 12416622745) (lf 12416622745)) (lf 8523603999) (lf 3539273)) (node (node (lf 10537361549) (lf 6567788562548890320904) (lf 10537361549) (lf 10537361549)) (node (lf 1564861) (lf 7231871364596804927524) (lf 1564861) (lf 1564861)) (lf 17114456239) (lf 3539325)) (node (node (lf 11879653543) (lf 97865930522636) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921925) (lf 9224254833649393369126) (lf 44535388921925) (lf 44535388921925)) (lf 13946306041455445753914) (lf 1080956280485314600)))) (node (node (node (node (lf 2483101701) (lf 918829992434565166) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 7453376395475658784780) (lf 130304812884133) (lf 130304812884133)) (node (lf 43435743043599) (lf 108863597101106) (lf 43435743043599) (lf 43435743043599)) (lf 16980549869)) (node (node (lf 25840603766799) (lf 1135026963804553306) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443154597) (lf 7453286324582622838798) (lf 16443154597) (lf 16443154597)) (node (lf 8120901717) (lf 9224480030123436720196) (lf 8120901717) (lf 8120901717)) (lf 3440925)) (node (node (lf 118209782161559) (lf 5239505895649074839560) (lf 118209782161559) (lf 118209782161559)) (node (lf 855787295844221082) (lf 90170288537626) (lf 855787295844221082) (lf 855787295844221082)) (lf 581671) (lf 3178841)) (node (node (lf 104464276177038) (lf 9076599799773481287688) (lf 104464276177038) (lf 104464276177038)) (node (lf 954875284611965122) (lf 9224173767756588924964) (lf 954875284611965122) (lf 954875284611965122)) (lf 1675407239156768820) (lf 819744752580083736))) (node (node (node (lf 40134925950983) (lf 900819991971561526) (lf 40134925950983) (lf 40134925950983)) (node (lf 12819226791) (lf 6051207674188580175886) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 129755660517446) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 96217938911371) (lf 9297861658262689251352) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015642841255) (lf 9076743918260092289038) (lf 105015642841255) (lf 105015642841255)) (node (lf 16846119115) (lf 9076897073632771997770) (lf 16846119115) (lf 16846119115)) (lf 3506479)) (node (node (lf 50029859676187) (lf 8707502788712033533960) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 111061009776666) (lf 12685107357) (lf 12685107357)) (lf 1941739) (lf 3375473)) (node (node (lf 1026915284316102818) (lf 78074720927756) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 118211393167559) (lf 9076707901557701165092) (lf 118211393167559) (lf 118211393167559)) (lf 66528440148023) (lf 837759151358033948))) (node (node (node (lf 900812294652559497) (lf 1135009371618508858) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686289) (lf 7748326143371455447054) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 135256305746036) (lf 14295916741) (lf 14295916741)) (lf 3211529)) (node (node (lf 79724190736521) (lf 9298077842039919706156) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 9002749780780306956310) (lf 1515577) (lf 1515577)) (lf 1679517) (lf 3547567)) (node (node (lf 981871590655615114) (lf 6125057697579801018376) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523341855) (lf 9002902905366661087258) (lf 8523341855) (lf 8523341855)) (lf 9298240007368016167116) (lf 3187075)) (node (node (lf 100067236438178) (lf 9002749775282748817420) (lf 100067236438178) (lf 100067236438178)) (node (lf 50033081294923) (lf 135251071254566) (lf 50033081294923) (lf 50033081294923)) (lf 13872528070710259286072) (lf 878304192522305566))) (node (node (node (lf 9887652997286160605188) (lf 1144026466477916236) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 64325255864371) (lf 7453232281387094294542) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 9224281861844227407922) (lf 65426781003799) (lf 65426781003799)) (lf 3211543)) (node (node (lf 14228553884) (lf 891803994342080550) (lf 14228553884) (lf 14228553884)) (node (lf 16711622809) (lf 137449020801046) (lf 16711622809) (lf 16711622809)) (lf 1876131) (lf 3260747)) (node (node (lf 1548445) (lf 9002758780282980319240) (lf 1548445) (lf 1548445)) (node (lf 1548465) (lf 8707610890496253411364) (lf 1548465) (lf 1548465)) (lf 139654084542638) (lf 878285499884830736)) (node (node (lf 97318121808009) (lf 115458116829196) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162629) (lf 9002902911963730853926) (lf 59928820162629) (lf 59928820162629)) (lf 139105067163835) (lf 810742501865848876)))) (node (node (node (node (lf 4630814725) (lf 1080971124630487086) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877965025444) (lf 9224263826554996965388) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893198023) (lf 134152364916786) (lf 13893198023) (lf 13893198023)) (lf 2089087)) (node (node (lf 43433863667727) (lf 1135043456478969976) (lf 43433863667727) (lf 43433863667727)) (node (lf 30239992635415) (lf 9002893891570336563214) (lf 30239992635415) (lf 30239992635415)) (node (lf 103972048106303450790821912) (lf 9224281872839343685702) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3359007)) (node (node (lf 117659959230615) (lf 6567671468958578475016) (lf 117659959230615) (lf 117659959230615)) (node (lf 1126004372998078618) (lf 9002749782979330211866) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16711983305) (lf 3375457)) (node (node (lf 270353) (lf 7748515291257270468616) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 8707745998485074772004) (lf 1630279) (lf 1630279)) (lf 139104933028021) (lf 963877532842246168))) (node (node (node (lf 79791760605864921497911300) (lf 963877534855512118) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 7305586271203111387150) (lf 1450033) (lf 1450033)) (node (lf 185823505580115) (lf 115462277578826) (lf 185823505580115) (lf 185823505580115)) (lf 3260675)) (node (node (lf 927828394321764490) (lf 9297870665461944008728) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135801968418983) (lf 9076897040647423164430) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 9224480037820018114642) (lf 120410684874907) (lf 120410684874907)) (lf 3277107)) (node (node (lf 1270064574955225115) (lf 6051207670890045292552) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091061) (lf 135250265948186) (lf 16980091061) (lf 16980091061)) (lf 1925323) (lf 3178869)) (node (node (lf 30239724216359) (lf 6051225687487578062860) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661570228418) (lf 9224317882944665042980) (lf 117661570228418) (lf 117661570228418)) (lf 140204444672215) (lf 954852741669879836))) (node (node (node (lf 10403045515) (lf 954873083104755784) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 90169483231246) (lf 16174686353) (lf 16174686353)) (node (lf 14295916741) (lf 7453367409167124955186) (lf 14295916741) (lf 14295916741)) (lf 3326217)) (node (node (lf 79724123619464) (lf 9298140900131284402234) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825639449) (lf 7231871356900223533078) (lf 3825639449) (lf 3825639449)) (lf 6376087631) (lf 3260741)) (node (node (lf 1286173) (lf 7305649318299359805448) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 8707809043382299934746) (lf 17114325179) (lf 17114325179)) (lf 17114734827) (lf 3309947)) (node (node (lf 22542605918217) (lf 6567788564747913576460) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459019851) (lf 7748434242956652068902) (lf 181425459019851) (lf 181425459019851)) (lf 16712114361) (lf 981891931754414110))) (node (node (node (lf 86321394720907) (lf 963886881576763476) (lf 86321394720907) (lf 86321394720907)) (node (lf 11363716799950966136868) (lf 9076545759876487626766) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 118211661586583) (lf 9224317890641246437426) (lf 118211661586583) (lf 118211661586583)) (lf 3375385)) (node (node (lf 47832447000599) (lf 13288611910) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624059232283) (lf 9002812831175090257942) (lf 67624059232283) (lf 67624059232283)) (lf 1941733) (lf 3457357)) (node (node (lf 52228882915343) (lf 107761266884616) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 97867541135396) (lf 1630403) (lf 1630403)) (lf 13577380161132188794928) (lf 918823943845543952)) (node (node (lf 11342749833) (lf 137448349712396) (lf 11342749833) (lf 11342749833)) (node (lf 12249124497688531337228) (lf 8707773021182350671910) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1135045110511911098) (lf 918828892922937388)))) (node (node (node (node (lf 4764803079) (lf 918833290969448500) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 9076707888363561631756) (lf 1433647) (lf 1433647)) (node (lf 113813011087502) (lf 111063828348996) (lf 113813011087502) (lf 113813011087502)) (lf 140204578889919)) (node (node (lf 81605370723245044590043142) (lf 6641512492847125954576) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93694038668630720082395158) (lf 9002902898769591320590) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626072694859) (lf 9076897071433748742214) (lf 67626072694859) (lf 67626072694859)) (lf 3227941)) (node (node (lf 10330573028833030774792) (lf 5534662808028219293704) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107771) (lf 7453232287984164061210) (lf 8389107771) (lf 8389107771)) (lf 16712081577) (lf 3514795)) (node (node (lf 1351717) (lf 9002902895471056437256) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 7453376408669798318116) (lf 5839069255) (lf 5839069255)) (lf 1135043461982748852) (lf 756694358065217564))) (node (node (node (lf 92919001391241) (lf 1135007172595253302) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288703017) (lf 9002686725987477143566) (lf 3288703017) (lf 3288703017)) (node (lf 117661972979906) (lf 137452510462026) (lf 117661972979906) (lf 117661972979906)) (lf 3326211)) (node (node (lf 1187857) (lf 9371657643955939688476) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 9002704744784033169430) (lf 135802505322647) (lf 135802505322647)) (lf 1794261) (lf 3359031)) (node (node (lf 102815008792731) (lf 7231799291609604079624) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 9224173762259030786074) (lf 1564735) (lf 1564735)) (lf 68727060930605) (lf 3342709)) (node (node (lf 2751782919) (lf 8707556834106585333772) (lf 2751782919) (lf 2751782919)) (node (lf 48933166948361) (lf 9224480012531250675748) (lf 48933166948361) (lf 48933166948361)) (lf 139654621749462) (lf 1080971123422527516))) (node (node (node (lf 1155085) (lf 927853684363739212) (lf 1155085) (lf 1155085)) (node (lf 168229171806259) (lf 7748371179367729233934) (lf 168229171806259) (lf 168229171806259)) (node (lf 2007253) (lf 9076680887656518287410) (lf 2007253) (lf 2007253)) (lf 3326221)) (node (node (lf 12147990681) (lf 9529729038) (lf 12147990681) (lf 12147990681)) (node (lf 12416639145) (lf 97866601611286) (lf 12416639145) (lf 12416639145)) (lf 8523604055) (lf 3211591)) (node (node (lf 10537361549) (lf 9002749773083725561864) (lf 10537361549) (lf 10537361549)) (node (lf 12819226783) (lf 9224434971037418749978) (lf 12819226783) (lf 12819226783)) (lf 17114734767) (lf 3416479)) (node (node (lf 101716168335525) (lf 8707610877302113878028) (lf 101716168335525) (lf 101716168335525)) (node (lf 8634004080183119200394) (lf 7453367402570055188518) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69827377979451) (lf 918826693899681832))) (node (node (node (lf 112710479126669) (lf 981902377450422358) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702859460787) (lf 108861181181966) (lf 134702859460787) (lf 134702859460787)) (node (lf 118211594469526) (lf 9076689904751377694788) (lf 118211594469526) (lf 118211594469526)) (lf 3522841)) (node (node (lf 47832446984199) (lf 15838576673) (lf 47832446984199) (lf 47832446984199)) (node (lf 67623924949019) (lf 9076680872263355498518) (lf 67623924949019) (lf 67623924949019)) (lf 16443613413) (lf 3227987)) (node (node (lf 87421577519247) (lf 129751499767816) (lf 87421577519247) (lf 87421577519247)) (node (lf 46734412161093) (lf 115459727441956) (lf 46734412161093) (lf 46734412161093)) (lf 16175177905) (lf 1134996725959720976)) (node (node (lf 1417261) (lf 8707664920497642422284) (lf 1417261) (lf 1417261)) (node (lf 15906480331) (lf 8707809049979369701414) (lf 15906480331) (lf 15906480331)) (lf 14020102025499227619436) (lf 963864889196724268))))) (node (node (node (node (node (lf 1597579) (lf 1135001675037114412) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 9002893890470824935436) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 9076897053841562697766) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16980599029)) (node (node (lf 918828891648401546) (lf 1080983768276009050) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443187381) (lf 135249460641806) (lf 16443187381) (lf 16443187381)) (node (lf 5973401673) (lf 9224317900536851087428) (lf 5973401673) (lf 5973401673)) (lf 3326235)) (node (node (lf 10256777044239291965446) (lf 1108000964973576225) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 138001528610995) (lf 9076707893861119770646) (lf 138001528610995) (lf 138001528610995)) (lf 15369543845) (lf 3424597)) (node (node (lf 87421510402190) (lf 7748434226463977652232) (lf 87421510402190) (lf 87421510402190)) (node (lf 1459212463588810756) (lf 7231925407792333471780) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 68727597867061) (lf 878288798956634136))) (node (node (node (lf 4764917767) (lf 1080962877555081268) (lf 4764917767) (lf 4764917767)) (node (lf 11879702695) (lf 9224470992137856385036) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 137452107808836) (lf 5436448841) (lf 5436448841)) (lf 1056893)) (node (node (lf 96217938927759) (lf 6862891440528599253016) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107859607) (lf 9076707889463073259534) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569931) (lf 9076743951245441122378) (lf 14698569931) (lf 14698569931)) (lf 3309863)) (node (node (lf 101165338640520) (lf 7231763262812585050120) (lf 101165338640520) (lf 101165338640520)) (node (lf 8389107741) (lf 97866870046746) (lf 8389107741) (lf 8389107741)) (lf 131956697792680) (lf 3309933)) (node (node (lf 1315079681447600132) (lf 9003074032256896827400) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 5302181895) (lf 7748542328248197529636) (lf 5302181895) (lf 5302181895)) (lf 8523817079) (lf 810737553593761820))) (node (node (node (lf 109961364504713) (lf 981891933633462330) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879702673) (lf 84671925010446) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158341) (lf 134156257230956) (lf 64327135158341) (lf 64327135158341)) (lf 3514795)) (node (node (lf 82209907429036952849072140) (lf 9297996769550045495326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076626847213796245654) (lf 7305649325995941199894) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2072789) (lf 3473729)) (node (node (lf 120409073901723) (lf 84671522357256) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309039) (lf 9224254827052323602458) (lf 4228309039) (lf 4228309039)) (lf 1639371844329504812) (lf 3506553)) (node (node (lf 819750800968704162) (lf 7453223273088327909388) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 13490495625) (lf 115459861659686) (lf 13490495625) (lf 13490495625)) (lf 2039929) (lf 810737553727979550))) (node (node (node (lf 24740957888517) (lf 1080976071694614604) (lf 24740957888517) (lf 24740957888517)) (node (lf 102266796662946) (lf 6567788565847425204238) (lf 102266796662946) (lf 102266796662946)) (node (lf 52232641470487) (lf 7748542335944778924082) (lf 52232641470487) (lf 52232641470487)) (lf 3457297)) (node (node (lf 14228357272) (lf 11140382753) (lf 14228357272) (lf 14228357272)) (node (lf 16711622837) (lf 129752439291926) (lf 16711622837) (lf 16711622837)) (lf 12987084340326780502048) (lf 3162443)) (node (node (lf 12684861595) (lf 7231871349203642138632) (lf 12684861595) (lf 12684861595)) (node (lf 1564857) (lf 7305658340891777351716) (lf 1564857) (lf 1564857)) (lf 139654084772046) (lf 3359103)) (node (node (lf 101716168335497) (lf 107761535320076) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710789) (lf 7453376409769309945894) (lf 59928551710789) (lf 59928551710789)) (lf 1702428837122097210) (lf 1080971124227833896)))) (node (node (node (node (lf 4630585349) (lf 963877534318641198) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 7748524300655548481548) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104534031) (lf 111062620389426) (lf 52232104534031) (lf 52232104534031)) (lf 139104664527037)) (node (node (lf 43432789811215) (lf 1144034163059310682) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424759972) (lf 7748434229762512535566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385241) (lf 7748542346939895201862) (lf 5973385241) (lf 5973385241)) (lf 3473693)) (node (node (lf 118209782210711) (lf 6051162634893771505672) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004373065261234) (lf 7453223280784909303834) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 196820500791334) (lf 3359067)) (node (node (lf 270367) (lf 9224173752363426136072) (lf 270367) (lf 270367)) (node (lf 1026932878649893058) (lf 7305793448880598712356) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1675405039931916340) (lf 837759151089598488))) (node (node (node (lf 40134926016521) (lf 918834390481076278) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745419407) (lf 6124994650483552600078) (lf 11745419407) (lf 11745419407)) (node (lf 50033618231379) (lf 134153707094086) (lf 50033618231379) (lf 50033618231379)) (lf 3187075)) (node (node (lf 113810124955787) (lf 6641539518842936737816) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015642841239) (lf 9003074035555431710734) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698504347) (lf 9224471026222716846154) (lf 14698504347) (lf 14698504347)) (lf 3162419)) (node (node (lf 50031738724379) (lf 9002650693891923230728) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 115459056353306) (lf 16980091067) (lf 16980091067)) (lf 16846266603) (lf 3457393)) (node (node (lf 1026919682362613922) (lf 8707502790911056789516) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 963883583378350274) (lf 9224281854147646013476) (lf 963883583378350274) (lf 963883583378350274)) (lf 8523800663) (lf 900809546141335580))) (node (node (node (lf 9597722763) (lf 1144016570873266234) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 8707556835206096961550) (lf 16174686381) (lf 16174686381)) (node (lf 16443416787) (lf 137455329034356) (lf 16443416787) (lf 16443416787)) (lf 3227913)) (node (node (lf 97316511015053) (lf 7822347323339725979692) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655861) (lf 9076536757075279380502) (lf 3825655861) (lf 3825655861)) (lf 2072733) (lf 3178821)) (node (node (lf 981886983952629915) (lf 90169080578056) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 9224263834251578359834) (lf 12819325111) (lf 12819325111)) (lf 9298240007368016167084) (lf 3219847)) (node (node (lf 1384489) (lf 9076536751577721241612) (lf 1384489) (lf 1384489)) (node (lf 1486237360290627659) (lf 137450094542886) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 13872528070710125068344) (lf 918823944785068062))) (node (node (node (lf 9887797112474236461060) (lf 963883583041880142) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33538661834789) (lf 7748380186566983991310) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426780905495) (lf 8707809056576439468082) (lf 65426780905495) (lf 65426780905495)) (lf 3227927)) (node (node (lf 1237015) (lf 11945787425) (lf 1237015) (lf 1237015)) (node (lf 9150418326558640242840) (lf 7305712376390724501526) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1925315) (lf 3293515)) (node (node (lf 1302559) (lf 9076545756577952743432) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 9002758795676143108132) (lf 1515697) (lf 1515697)) (lf 139653681889454) (lf 734172510832263184)) (node (node (lf 11879653541) (lf 129751768203276) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 9076689888258703278118) (lf 44535388872717) (lf 44535388872717)) (lf 140204578660539) (lf 819749701120606252)))) (node (node (node (node (lf 1006706695) (lf 1135002774548742190) (lf 1006706695) (lf 1006706695)) (node (lf 1062946280693858444) (lf 7748542315054057996300) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 113813078204559) (lf 135251876560946) (lf 113813078204559) (lf 113813078204559)) (lf 14093889002893577273406)) (node (node (lf 9961448981879765196806) (lf 1144052854756982908) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 65424633258023) (lf 9076680867865308987406) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 9076743949046417866822) (lf 1794139) (lf 1794139)) (lf 3490079)) (node (node (lf 117659959279767) (lf 7231754255613330292744) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548349) (lf 9224110711864247484442) (lf 1548349) (lf 1548349)) (lf 16711983273) (lf 3408225)) (node (node (lf 1351843) (lf 9076680864566774104072) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 9002893903664964468772) (lf 47834058006599) (lf 47834058006599)) (lf 136905641074869) (lf 981874339165716504))) (node (node (node (lf 79791760605869319544422404) (lf 981884785264377910) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719405) (lf 7453160223793056235534) (lf 3288719405) (lf 3288719405)) (node (lf 185823505596499) (lf 129755928952906) (lf 185823505596499) (lf 185823505596499)) (lf 3285391)) (node (node (lf 927837190414786698) (lf 7896161310237346398232) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 135801968418967) (lf 9224480000436622770190) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855771) (lf 9224471044914414518380) (lf 138003407855771) (lf 138003407855771)) (lf 3309875)) (node (node (lf 1270064576834273307) (lf 6124994647185017716744) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12684992669) (lf 137449289236506) (lf 12684992669) (lf 12684992669)) (lf 16846250187) (lf 3228021)) (node (node (lf 25841275035655) (lf 84671790792716) (lf 25841275035655) (lf 25841275035655)) (node (lf 1646665) (lf 9224434976534976888868) (lf 1646665) (lf 1646665)) (lf 140204444672183) (lf 963859940924637212))) (node (node (node (lf 13624270987) (lf 963880284506996808) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 7231862345302922264590) (lf 1466419) (lf 1466419)) (node (lf 16443416787) (lf 7748515314347014651954) (lf 16443416787) (lf 16443416787)) (lf 3178765)) (node (node (lf 96766755192972) (lf 9127075848) (lf 96766755192972) (lf 96766755192972)) (node (lf 8120639529) (lf 7305658333195195957270) (lf 8120639529) (lf 8120639529)) (lf 8523604059) (lf 3293509)) (node (node (lf 1279055281669775386) (lf 7453223270889304653832) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12819292335) (lf 9002956948562189631514) (lf 12819292335) (lf 12819292335)) (lf 16175161551) (lf 3342715)) (node (node (lf 31338833158153) (lf 7231871351402665394188) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416455883) (lf 8707664934791293583398) (lf 120410416455883) (lf 120410416455883)) (lf 136905708437688) (lf 1134996726899245086))) (node (node (node (lf 95117487743115) (lf 981901277938794580) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416622771) (lf 9224119712466432475150) (lf 12416622771) (lf 12416622771)) (node (lf 135804116164759) (lf 9076861031641613434930) (lf 135804116164759) (lf 135804116164759)) (lf 3408153)) (node (node (lf 30238650327047) (lf 13556596769) (lf 30238650327047) (lf 30238650327047)) (node (lf 34638576115739) (lf 9076599807470062682134) (lf 34638576115739) (lf 34638576115739)) (lf 2007269) (lf 3359055)) (node (node (lf 86441664369572614550798358) (lf 108860778528776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663171) (lf 107763145932836) (lf 1663171) (lf 1663171)) (lf 1657395039200477232) (lf 963877532305375248)) (node (node (lf 11879653513) (lf 7231925394598193938444) (lf 11879653513) (lf 11879653513)) (node (lf 13758980293) (lf 9002920926362240368678) (lf 13758980293) (lf 13758980293)) (lf 1144052309766652090) (lf 918841537910636588)))) (node (node (node (node (lf 1543626759) (lf 954862087988478004) (lf 1543626759) (lf 1543626759)) (node (lf 1360121175547961358) (lf 8707809035685718540300) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436465229) (lf 115461874925636) (lf 5436465229) (lf 5436465229)) (lf 17114816703)) (node (node (lf 9961593105864873598982) (lf 7822104113566684741648) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93696104730989123407757334) (lf 9076689875064563744782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 9224471024023693590598) (lf 50033349713947) (lf 50033349713947)) (lf 3260709)) (node (node (lf 10268893321) (lf 5682236760618164142088) (lf 10268893321) (lf 10268893321)) (node (lf 4094074909) (lf 7748380193164053757978) (lf 4094074909) (lf 4094074909)) (lf 16174882985) (lf 3539297)) (node (node (lf 29140078370853) (lf 9224263824355973709832) (lf 29140078370853) (lf 29140078370853)) (node (lf 47833655336967) (lf 8707755005684329529380) (lf 47833655336967) (lf 47833655336967)) (lf 1135043461982617780) (lf 878294296783290396))) (node (node (node (lf 110511187435657) (lf 918836589504331834) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288702993) (lf 9076473702282449567758) (lf 3288702993) (lf 3288702993)) (node (lf 119860996235458) (lf 129756465823826) (lf 119860996235458) (lf 119860996235458)) (lf 3350935)) (node (node (lf 9346855575561) (lf 9297996768450533867548) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 9224065673668950442006) (lf 135801968320663) (lf 135801968320663)) (lf 1794253) (lf 3522871)) (node (node (lf 120407194837147) (lf 9002686722688942260232) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341815) (lf 7453367395972985421850) (lf 4228341815) (lf 4228341815)) (lf 62129722466349) (lf 3252619)) (node (node (lf 3691372583) (lf 6125057699778824273932) (lf 3691372583) (lf 3691372583)) (node (lf 12101460473106039095304) (lf 97867675353126) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 139654621749430) (lf 1116982328255512604))) (node (node (node (lf 15944059559941) (lf 954875282128011340) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816619602099) (lf 8707601871202370748430) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443416773) (lf 9224254840246463135794) (lf 16443416773) (lf 16443416773)) (lf 3162383)) (node (node (lf 14295474329) (lf 10066599958) (lf 14295474329) (lf 14295474329)) (node (lf 12416639129) (lf 107762206408726) (lf 12416639129) (lf 12416639129)) (lf 6376054815) (lf 3260743)) (node (node (lf 12684861595) (lf 9076536749378697986056) (lf 12684861595) (lf 12684861595)) (node (lf 17114325167) (lf 9224470999834437779482) (lf 17114325167) (lf 17114325167)) (lf 16174932143) (lf 3441021)) (node (node (lf 92919941079177) (lf 9002758782482003574796) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058123378647646346) (lf 7748515307749944885286) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 68727731871803) (lf 927833893154439208))) (node (node (node (lf 112711552868493) (lf 981902379597906006) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170917) (lf 111060204470286) (lf 12148170917) (lf 12148170917)) (node (lf 135254360342678) (lf 7748542345840383574084) (lf 135254360342678) (lf 135254360342678)) (lf 3195163)) (node (node (lf 10256632915856673923078) (lf 16375513121) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 103916399648923) (lf 8707754997987748134934) (lf 103916399648923) (lf 103916399648923)) (lf 15906676933) (lf 3277139)) (node (node (lf 105014032031895) (lf 134149546344456) (lf 105014032031895) (lf 105014032031895)) (node (lf 42336097181701) (lf 129753378816036) (lf 42336097181701) (lf 42336097181701)) (lf 1974449) (lf 1135014318145765392)) (node (node (lf 26941055082509) (lf 7305793435686459179020) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 9002956955159259398182) (lf 13758980237) (lf 13758980237)) (lf 14020102025499227619388) (lf 981879287706239020))))))
set_option maxRecDepth 524288 in
private def p33936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139a364c71709cd1b1e38a84e6892b1c3424a43638d920d8a316c6c706c5000e31680028c7b18f400146318c62000a6d6c373197905de0c7817682f3063c0bc40c9832a03220bdc18f02f535d60cb8d749b3f0c846e840c7832a031a6c2c62b1b3d35fe1b98d7e9a970b8c6c24d478332351a6a0c3731a951b161718d40871f0dcc1c743dd86ee0f721c6c37307190e4e1b98392887b0de421e443b86f210ea1d9c37507650ec61ba83b0887f0de421f444186f211021edc37707b50f861bb83e0839306640e443df86ee0f7a0e5c1990395071e0cc81c6835b065c0d641af832e06ba0d5c197035506c60cb81b084c7066c131426183360982354c3731b5907660ec83630d8a1d143544cdd8bf217d2365c36309ce33743654ded86c61b343654deb82fa02d26f4c41b19f9379e02780cd010d364e0be8d928dcb015437246ab8ed21aaa6f2c2fd0bd118d631a8002813702fc04d41a184e206823a9c72b0ea5378e25183d499a305f408b46e582fa02ea331c171003e027c0018cd10cc519f608e83bf0dca19f26f0c24d01ad377e09280ea84cf066c157826706a604422bbc62b0aed3776085818c9bb7093410c4dd9864e18026d6c4f91b59375e28d851d00910fd61be842707e937560c8831b025e055a6b3c3531ace06226e9c48901e6046a6e8c6270b12180a67bc00319ee04ca399c37908ae10fa333c2d90926139c333811a8dcb1b3437246698e661c7433440c7848210ac0634dcf89ee13ca6e0cdc11b8e180a6e6c37507860e3a6e5c19700113726193860302ae371e3b186918e3a1a426dbc50309e535761ba84f284cb066c141826499770dd465d474989fa153a3a3c2fd19c119de0c886768c87190c3a34677823a19dc0ab47478e0e11221c8c50707211c26193815b8322056a35fc1931b6d19e63a286788c931b141b146478c8e1c2214fc749053e192435f46bd8ed21af226cc191025a13646ae81588cf71d1c38e867a8af308ec2bc4dc580ae00226e1c10d024d3706193815a9b7f033420e46678cf21d1438c46458c8a199a34ac7690d2936f60a280089b77042c0734db986e613fc1c94db7823a19dc0ad4db599be09626d9c11f02290e7e1cf83869b4b0dcc6d24db1832e14140d74da588be36926d7cd97070936b61e3838e9b570e246cbcd97034936a6148825884eb064413a468b870a365c0d146778d161d7433b472f8c8a1cba6d3c07700111b8e39886e29b4b140c1c94da3801e0e126d0c0530011367e120842b0af11d6e3ae875a9b3b161424685cf08921c143a04d9b802a0e246ccc6d90c7e069a6cbc6a10daf1c4c36b4d9583360c2c1334d9380aa054a6c8c4370dff000c37f872b0c69363e00180370c5a192e3a6864a9b1b11d467e4d8b80aa00226c4c49d0869361e2698d809b0b092c0d481fa9b070d8c2e687430d8936066ae815a9aff13e41c94d7d828200226adc4e71ab6112a683c4e71a0e1d9c38a4d7b86f211f26bcc35106e135de196834f06e135d627d81ae9ae7090c10c4d7189f2116c6774d438486350a6b7c051001135b61b984bd097e0e4a1ebc3d708391b0e36183629ad70a240f783709ad30dcc1c84d67828600226b2c197033207ea6b1c1e5059135860cd82649abf01440414cdd8c921c7a336ccdd0cd91d0e32187429abb139c345875d0e2d356e38b87058eba1c123b3c7690ecd356633f8d578e9e19b20e6c199039935565da849f175d354e0cb8d229aa310d46a7c1390dfa1a0639f86809a9b0bf46054d4b89f20e426a4c5010431347e68f866c9a8f0c1c15682669a8b14bc2a84d4386620dc235dc24b066206a4109427582b609d434687450d7535060d48d3f86620a3a69ec52f1a7713d42794d398662092c1b84d37898a03b269ac61f0ad134ce1a7830c9a630dd40044d2f824e0392681c3731a0534b621b8cf199e219b2695c2e9024d34a627c84f29a4f082c10283709a4b066c0044d138336344a691c373001134861a981849a3f1d3c3744d1d886a346e1e98d198dd61bf2320c3270c81345e1bb80089a2b1cfc3314d1384fe098a688c5331a1f13ec2794d0d8a6613ca685c61b0b890ebe1ba83ae9a13186c29985668c33189427086189a0f189430c4d058336099a320c6270c820d8a2a2c6270c561512317c62f0dcd340e22a843e8c6f04e434186370dda0f52680c6fd0ea31cfc3a846418d861904345815a99ff141427943b5800e0ed2385c7690e151cb639686f78ed21bda67ec37507691c0621a863b8e02164431d873a8e471d343914cfb89f633ea317c62f0e46152267dc28d036119c6395867099f3334c1ea46338c66000a67bccd10d0118e6001863b0c7133d60b88139013e19fc330c74f0cc133ce23a811699e31d3c37d46eb8e7e1baa367c6cf0e9a1aba351c015034d18fe31f86a299df0ddc1fd839299db331c37c4cbf800632fc0d34ceb84b633a666f843499cf1c4c3804ce58e561bfa671c3c10a45338621b825d19bf1c0438986b699bb1d3c3584cdb852e097266cc6af0d331d3434c4cd784e2096a32bc74d0cad1ad639586b499ab0f4c669c0030dd6334639f8632999f00540d14ccd99920e12377c7130ddd332e1f383d299931b9c663c74d0d9d331602780cd016d330e0d28cc1800632fe34c874d0c5932f602780088dbb1d3c36e4cbb88ea1102352c74f0d49) (ReplayFast.packedGroup 6 0x1a440ab4f7d99fa1b4c2048f209ef7339c21a4f79852a09626f5c0551bd53dde27584ed1add3dd639186e69ee71a640d24f71893e10d27b7c2d70b9d3db600a83849ed7111c1c34f698d6a09627b3c05102ba02227b2c699034d1d1e25087469ec709a43984f618e32151a7afc4ed1ebb13ac0044cf5803e33d27adccc70711345e02c8d169eb3077c0254f57802a0e227aac1df03591a2e00a868a9ea733b42194f51802237fa7a7c01519993d3627e84f29e9714b42794f49998e0e1a7a3c19909e5027e0b8809e9b3336641c24f4584e23d0e00a8daa9b6b09c46da4f4188c2376279fc6b704b93cf622384309e77065c28084f29b0b361433480c69e73127421b4ce999d2096274cc49d1d313cde0ef81c8829305240044f358a5e33fa799c0b11e553cc66e2818a9e5f0cdc10c4f2d861a0dc415081e903953cae1ae818a9e5312dc21f4f27876e149a710c21d1c413c9616d82c49e470d5c1624f218dd60f4278fc3b70765197632e86f09e3b0a447484f1b87ce0e241e98f198886125c21f4f178522072a78ac1e103953c4e13f8d609e23004c7624f0f896e1102786c1dd0542072a785c32906193c2600f8ec49e0f0de46b74f0586f2362a781c6350d0604d2780c0171d893bfe2fb8efd898217ca396c4130e5a15da69ac533045a34d277dc4470b213be614b82589def0fac1f389f69deb0fac1f389d69dc30f9c2238e9b9dc21b4c37583d108123a6c67e4ef38006331c7654ef183ea06ba777c11f01d53bb60fa83c51cb93bae37583d29dd30a041314ee788c233f2772c443092e10d2771c28d1ae93b861c183b707663a6e2308e9a9dbf003c74b4edd89f607d41e285269db710cc76cc3b71daf11841d94ed583c20722769c3b71a813b46007894c9c0b0f047024ec988ea3b22767c00f003218ca766c5331a513b2e1f383889d9312a42204ec780323b163198e970dd6381a367c6cf04b53b0e12e8ec18d6a18d275fc1c50a553af62af852a9d770f140f583b10392072c2af852b1d730b842eb4eb1810e3ac40424eb78532097275ac47f07653ace0cc8d2885970f0c1d942c785960d9c1634eb1866e0852757c4f907820e3a756c497087e3aae2218ea99cbe0e22753c4a9087d381e70383d09d4b14242858be89d47114421f4ea1819e020a74fc1e9039137ee0ae876901ce03b418183091bf53a7666383849d3710cc37e86f90dd6331c1e88e0707053a6668d84369d2f397c1c24e958a66373a749c1e9054e072a748c26904b13a3e1ea8d1908693a361b4836f044e079416281c69b6f14cc6db4e8b86161da2744c2271d0f07940e44e8582ca0532741c6b504b5385624f8e149d0314640e54e7f8532398273ec3c71a8139ee37f84329cf3110c21a4e7799fa0ecc20483b71ceb33341e84e7387820ec2711c1d51c4539c60cd8d289cdf0f041d94e6d9a8213141c74e6b8a4e148c734c2eb0bad399e00b89669a530dcc6944e6599920f42731c015001a259a730c27104b1397e66380029cbb03340244e5b823e012a72cc29904b1395e0e781ca9cab077c0d54e53802e18f2728c1051c9f19c431a4e4d823e0112725c0170c71392631c86b704b1391e31e8e458de20f42721c2590d721ca2720c17d016538fe1808d609c7b07340e481811c770b741624e39860638e238ac5330bee17d430f86e38c120dc21dfc7150dc60efa71cc30906e11d063a0875b0bfd38de2c787170d5d38d620183929c671ae412c4e31844e0722717c3590319368e1f38da29c5b111c1c14e2b817e01c2714c935001e2b12713c2831b0d3896234846d158d388e00681a29c430a440e64e1f885e0f4a70ec7391c370f542308e19881233f270bc49f07620ecc20484611c2b0f5468c87389b03127c6c04e1387860e32708c3b10dfa102437583d49c1f006431c4e0d845e0722705c3b1076e0e12704c41b0761381e1db8e0588120ec2701c6070be9380600b80bf001618cc32c80709bff09c46fec25919b333640d34dfb85ca0dc26fcc2b3039937de3698df58e3215226f9c011034537c60288d229b6f0dcc6db4def8a660dd467f4dd9888e10ca6e9c11f01cd37462fc85710a85372628383929b830dd46cec1971add361e1858d609b03346c39c4d39886633b41c44cff832e33fa3b4c05102ba05423aec3751add1d3e1f583d08e9b09743a2c6b90de11cfe20483d48e73127c21b47358212053a398c15d01d919f639787148923124433e472b83223602392c1911b0d199e0c986668e4306446e04275863e09d238fc1911b911c763138d9c8c83064432047138326374a366c6271bb115e631585788d830b8c69c45cf8c52173a2e6c6290b99172631485c882b306440ac41578322055a30bc6250c2d030e0ca80c2818b065406245cb8c52172a065c195019515ce3158572823b064c08e411b8326046a2ffc6270bfd180e31386028bfb189c2fe46018c4e18022bac62b0ae91a4e36686928d2f1c7434b463d8d8218f235cc6c10d711a1e36086868ce71b04339465d8d82197232ac6c10ca91a1638986848cb71c4c32d46538e26194a37ac7310de9143e3a2850e8e0f1d1438347118eba1c42387c7690e1d1c6e39587388d071cac34147198e7e1c9232cc73f0cb119363a7864c892b1d3424a47178e9a1cd2287c7210a1d139e38f84e68e2b1c6c273470d8e32)) (q (ReplayFast.packedGroup 6 0x3efe7d18fbe945b13d45164f1f8dae3d5a516d0d321ae28b478f90d9088629f48758a80a1b33c7c53f90d915522a6c879c47321df114421e50d9802a0f9c76586d30dd629f4540847307a63df624b84409e3f4354542801514ca29fc7be8a9b21b22a4413890f3147611e48488f1f0a2a437686e8258a1b3426451d80250c6a339421a849d093e2acc6c38a4e9efb00541f38ecb0db21b5435c8ce51efa43bc53c4f7da13228c401290f7086a291c24e8d87151128b65298a5b14b2298452f8a2d14ba11cc87c8921001e43647be50f9878a0eca516c4ed09d6111c516800f12420f1470b8d6f148528b676586d30dd63ef42048fad145a009477950f7893e335278fc0150d6e1b5c78f8386a1eb009431e50f3802a43c60128ec11ef143be1388dab037609627bcc2711ef143b67b986ae92570edc1e28d9703aa24aa875c47308793df61f38f7d1d9543a654683e71521439e51b83e71475439624e90e39d960f9c775ceeb0da5438600a8dab03aa249286fc4f514e1437614885c0a1b7118414885c70b814366221843ca1af014c7af50d5888e2a12869c50d14c9434635b84970dae0f7c867c3e31ead433612e85e9052218542e250cb88d61d1a864c271218f0bf42508ceaa18b105481550c38c7a1c0c80e50b5892e42d2860ca6b217f105485ec3dd217712fc1f050b9882a41da85bc02708d639ea85ac3e307bd42ce0fe8088a1630f8c1db8e96a15f1bfc21a50ad83be40026c1c1931b0540b61a7902c9e630ddc79844db80a23a12248c1930921108621084daa00b077c8024db18a0a36c2333c6290ccd1c861938720a0e3009c8384d4985ba352282ac19720a938ae0058e2a9f6f0c947db471f8c4e1c7a849c493212542ae281845f1ad1411602b90449f4b14b47d24fa78a5a3e9a7dfc5371f7d3f2e27d8fcaa12b140484a44e786b2139a819c501206542a61b08622a14f0d840c650a5892e118422050a386ea3d1a850c57b0a49427e1b4836f0581427611381cca1370afc0e65099856e098a84bc24304651b0e0c982d50d85425610781aca1270b642e6509188f20eca2bac72f0ae9423e2968f4c8c7709c431d8432a11b014c1ef508b8c3617da844c52d0af615a2843c19b1a7714b469d508588320f82841c19b1a7533ee0cb8cfaa10307d40d6507f89ee1744291507b89ee17442924d8385b2124c6c14f878d2237527bfcf7f06c51d062728f868b9f1d042e75039856a098c15a861b0b7e0b9c0e582b50c3614cc83d8307207241f60f28370a0f70ad46825039860240e419a8260a0f312fc7015077876233f41db8461203541d61e28e16a0e70bfc6b050718326063c2358100a0df0a5407f506d8322063c781506b8d0204d2273c10f0311136e24384db09cd41a6014863ca0cf0afc7f550658002418e0b880fea0c30ce412182128db71b6c1d54d4fa05e12846a7505f8a5e18142fa4fe1801e3f8282ec6f107a9416e35986fd04b610d482cc26920af110c0765055842e1fd2829c4e90b360b9c2d150519ac20b6c6824db1869e06c47e98db0a09f14d41f0439186e60e42680c4351a02179a826c3c109f2149a825c2031be53cf622390191e7941262368ce0a08f17ec3805045882e02d2821c5d10b3941060ab81770d2a1a226ccc0151b3105e6272834d02f140fe19385fea07b13dc2e885288db73d2436d45558b7e1554291503b8c9a18c281cc3010be540de0f39003009940d617182db039540ce10781b0a06309fc6ba502f894210da816c37105fe0b12815c3c50761086e6f08044842f085c1b6821aa053008c813c40d1c8d35261b7836b05b606bc6a481aa8aef09042158576a04b0de41ba847aa0470dd41bb841ca0430f94386501fa03e34141a9818aa03f0d640c5501d894210d213ec1cd0396098c6828351048a0b8c106c27d06e1081e106820706e1406e219901999da0e1a80bc057082e0f722b6ccfd0ad615b42998fb2a02b14dc27950138a6a10641ee50118aba071a807c2b9039940362358432a017077c27d8ed5035e3d54804c1cb06ae0b6c6a150078a0e06ba802d00120070b7c0e5500181ae01127ffc47f19f93ff61b0818a9f13395416d8f889ff7091c05580d69ff3111c7e44ff786b6188a7facdc9097a0f7a7f9c3e907093fc624e8e8e9fdf1934368838683e307c40d74fed83be3fa27f5c22f03993f967f280349fd306b419881ae9fcf11e408a4fe58caa1b627f1c64b0cbd3f861dc83849fbf0ba40884fdd893a3f527edc4691c293f6625984409faf07ac0e44fd587aa346421b4fd385ba3f3a7e8c359021e06327e7c24b1f9b0cac1b84fcb83c214a27e4c3891f8f33b421a4fc58a9e132c2a84fc38c3616f27e0c29102293efe25983de9f7b0f9c1e84fbb8b723ae27dcc47708793ede03585411f6b05646e38600817302e405b810f06b201540c44fb386b616ec3114fb184aa036a7d7c16901c93eb623c8cfc9f5713ac2924fa9896610fa7d3c57b1f4a0d7c2b34fa58af615aa7d1c4bf098a10fa7d0c089010a093406c4f9f82d63e762288f9b81da3e660738f9785ca049a7cac57b0aa13e4e29a805307fe0f7218ac1e90552072a189c31306ca0c527c8c6b519ad3e3e1c48f8d8dae1cea7c5c6b904b5365e00a8d97070d3e260ef81ca9f0f0d3430b4f85888e34e27c1c0cd008d3e062ff87631eff) (ReplayFast.packedGroup 6 0x43e4490801b21a924ae49583b2925b3d7c029805104d2290c8748aa5076644fc495c3b71e42365c532892b03aa0f9c4964aa584d241f42218aa508f23e5c8a4507d88c23c8455490e108f241f42858a7107ce29b2870c01521c2439a874ca5314be248452d800f003636ae1f38ec4948743e41e28a43227e00542308dab039e012c08f90ed21ce2aa4870c4330e0618f40128a649b5700542308dab034a1a84673843315532aa41f38aa0948729745218e1714b53c868708a649cb33e342c74aa5954a142c7904a9b8d3e1ad435086d7002a3d5c54d90e71cb243a2898c4c51f4144461278255010d44162ad83b0a1db3d5c869c6d519ca10cc540507da20a3c8689e8aac956712fc1ee4aa594e6111c5374a8b86620852519c28f0666039a295c51721a629f481a852b1516110c21e8aa514660a3c19980e722823ee489b4a3394663e7a552c52b1516110c52a8015206a10f423081eb0392072c1ab8291154a0a3c19980e7023204348988a30954b09ec8964a8b89ea2a2a548c155026d2a2e53e8a850a12435c1348f5f00a22a9452a8a91226e2a2c8884a91802a41f45598a91149e2a2c17e81cb19ae073c8764aa5a06a09a413d913b154a351c8964aa59d1241f47908371056a2a94682507da0fa2a2289dca631d120ad4892d13b06e1435652d8a5f12420f9c0078ea8a0fb00542fd859114fe1cec36b8eca9de707a415081c6954b13a41168355038e144c2b44aa386da0ccc1988a4181b2020a329c6530d4128ee01386388a572a0486a84f50a5528de194828e8a5729f486b8269229e14ac5198a8314f22a8c53f4a339d2609ec1598d05039a072c1a8907c8a57005477980150a562a945578a3d223a3b2a295c0150a564494519452b8a1200542958a3b146e28fc76582b520721b4c6828a410ea20bc424e914aa29f13b42758a5d14b6297c1f38d6f2213290c808c49f1a393bce5548a391542009c779452b8a12005480691090df21a8439d8cc7034a163c1c38a9b039e171c1db82b50b7e40442955047893a411a8a6c2e501cd452e2fd85e6a29305ac0734719834e1a762a487190d39337e66f8432a2870ee46cb50d3a1a629f228bd1430a2d451e0b58088a28b3b0412d51439d7a44fa8a0c481062a049a89fd0d5150144f62238ab4a27708b40e645bb89d216ec2fb85f1065e34ca89cc35f0b7d38ee0e68e3b039144ce0f581ca9d770d3c75d5131804e39427efc2a71fbe072a75dc3510399292630d85f0945b079c0e54517949228b475d85169d7b11448604ebba1de11d42398ebb1f3d38ce12380d895570eb475e4a9b95623b2c553451789ea295400a8517153a2abc27684eb0012014c5558aa48a2f28b4524851714a92a360e781c68a2f44dc27584ed0012014c89c83151516072c0e681e50a2e07ac2e085bf08ee0d7c0938faf06e12a2e00a8291151609c489885911c6600541c3825922661adc54d83a10c712a2e5458a9115562a3289cd115226f29f489ac509150d44ce00a82591bfa1adc2a08f1e9ed306947b4869e9c6738cc36c51318e761cf436b86b91eae09648744209842208241b8512d9d120dc2790ca9b0a122ac2555c3e71d963bcc36983a71e41292e30a85be949328b452584f5149229548978aa115562aa48968a8f04e22a8a897c4e900a642fa85cc63f0d724482524ca55002a13b427590b914922a946b78a51222f127c70b8435076e4062551c0151d960f9c36c91171b55292685c8a5509da13ac27a8d6f225a2a8c36c86d50d72339421a843308c20ecc28c81cb05223984546849f14912a8e00a8f57070e43a41db83b307621184204911915463854527512da22a443c13182a11d6a0f14093912b82d6039285cca55002a42e2894c2712241447e15f81cb0a2e170288bc6b9222d292e5408a2d14aa435c5254a998c3616fa525c01509da13ac27a911f15322a6c1f38ecb0da61bac6b78a4b224f127c1e9511f89ea005427684eb223e2a945578ecb0daa339421a849f1ade294288fc01509ea142488f8a7904e2449688491238d421adc890d117034928ce8748a33223a3d5a88fd11504c62ac455382b31d9628fc88ec6d519ca403288dc4e907c6423424b84350e021be42a08f64a23309c400a84330c761be434c8cc7034e15047ab51098dae339c8845117839e3c5c12c4e579cae069288ac2b504c53a0684882bf1d01444e15f91118c36072c28b85bea21f0acc131510d8a2a1702885c7030db24426219839d070d440e007863c94c329842238a5ca1ff171c2c750df897a13141ef4a2da1be28b287ec63d0e061ce286fc443218305ac0764a2d945a43f486090ff2206437c884850b221632ec517510b94da005427a8a7107ce3b2c36986d90dd618f41e88019081240ac491510994ea13d48844cbb88ea32ec25e843ca2132a9c00a8ab107ce3b2c36986d90dd643d451f8d8d1976102424b83cea1bf437c543850b08c2005427684eb14da29bc67e83b308120edc1c386d30dd635bc5229107893e0f5286fd1050a1629b45378433002a1be46638ecb21bd44165538aad002a10cc37c8cc71d9613d4558510394d6142c54f50c1a1fe28b48604ef984e23be2860d0c10a162a7c7c9c4151f2543062748053218143fe51690fea203046401b50ff8a1a142453a50fd945a43ee52990eb8a16298a86cc4092055))) (q (q (ReplayFast.packedGroup 6 0x49161f48ec4a4871ae48d05241888e3a3a91fc6b91c39475e01291d6a35f0bf42508ecea0ef0bf46254ecf80323b3c31a8d910d021ad48d74e8f9d1e41da91ec3e91d35386e24e8a5f8c7a36443788e1a8d970f94365470b888e297a238c70b08e1471629085c2a193111c8645019a38a406291dc46104d2437280cc44720323dc291cc49f17f548de2fc854e9e930edc7a44e8f893a10247475235849a2a2a4a5c1d5129548ce2858c16a4630bf4917ceb7003e3b02916cad305322f32915c25b04b20bf45768295179d382e36c86f11c1548a62858b18a44f0a5414c8c00a44b09a4661522381f204e2910c41719f9487e00f81712423484431a521d804a0a54761521b84d2151a90cc5f90bcd485e25082fd235b007c0b891ad0c69442613491089f7b106c7068fbd0a3e0ec290ac0130c71484e22286caa42319c4083520f8ba216fa906c5c50ac233f28f0c29123c1482e2368d90a0cb11b466f8eb68d870bf412e45478ba2168211dc29504ba0bf411d4545851a33ec0d781fd0a9217e4290859e8477009414a825d04b20bcc17b8269035e06c40e781fd038615142a38549047617fc3ac875b0d561b0c832821ea413142c61d520788ba168a902c01322bd480e2e885bca4031bbc8ffc4a307a53b0e17e8ec2a3fb17442d084c70b3947ee0128daa9fdb3fb479b81df1eaa072c0d7824306ae47e681a8370a3ef006c76251f5883640aa804c41720553b5676a81e1035e40240d651f3827203dc12e51f186b60b027dec41b045e15b47f54e0b9f7a0f9c70551ef8a6a42fa8f6c53509e539de1f38e76a3d317e48f451eb85fa2e128f4c2690b45479e010915ea33713ec8cd50e3893e438a8f2c4791bd1478e1538a2c99db33b41c251e185e209728efc0210c79477614a8e48a3b7004c4e451d981a60dc28ebc2951d85382e2048e0aa3ab187c2f94cc99f7a332476551d382d20dc28e8c63f0d7244a26c1c5910b1e189c6c151cf89ea30b27b9c1cf1ee545de27a91769ccb39947b651cd87c63db28b5d16b034d472e20a8cfca3930f9c78451c7803e18e28e2c3b71c2d470e20d8a648e570c6c39540fd81fa09628e0d14f04b93bae77583889c3b127c70e51bf893e18f470ec7030de238726e3cdc70d9946f625c83de955743e427b8aaa81d3055407451bb888e468a8dcc29517d546de0128ea88da71b4c1c451b587ce3a6a8d5c3e7235546ce0668084a36317fc6e3870881732aac87c40419bd2106c1178feb1c1a02e402083b0a35f04e407d825ca35b1a0c09c51aba24e385c3738e9d876e3a728d4ce1700320f144b651a786ae08ca8d2c1711aa142d685a8388a34718f48d0c7030db2297a8cfcf57216b42d421a519d85fa30ca8cdc4f71741466627b8bcaa32f13dc617519588c236428c9c01f0c7946461f8918f8406380285dd017082e42ea665c49f1995463637f9160a3170f9c68d505d881a434c82e518989ee30528c3c46b1f0946161f18de69ec313ec7b051838a1a2b4a8c0c50d179145fe2358738a2fb1034331517b89f613dc56642218d5608821d2c3a50e7145e66739122a2ef13dc623517589ea30fa8b9c447216d45c627b8b809a37127c68d8f71888e3dc28b7c0150026271a8b6c07322d7196c350516989ee30e28b3c1eb1c1945961018cbea2c713e460f50fb87e2080c0394071a1f601c28b0c4472019457e1f88ea88e1f1c3c300515d87520e8480d515b9382004c5bb515984a2035a8abc46b158545561389122a2a72f2410189d28e1f1d6438784a4a2a3198404c514f82721a1435b514185223faa49fc01d004e24fa89fc50d163144f6011913b8c72448a897cf7915c9447608c80fea23312e41f051098bf21c6249dc01d127543ee0e780bd0091337624b8cdd0b2143b60118638a1d30a5412e50e788d643860138d90a1af0bf46a750d5819a020a869c0230c793bee2fd8efaa0fb111c7544f9983d63c827a9cf531ead3b7e00e83b91dbd24ee013893a9ec313e427a8b949e5b111c88c468b808a0edc0e7868a9e430afc0e54edb83d63c5a740c6b90ead395e013846b21f9381e1dc8447223a0e1a6cbc44719a7127c8574aa9893e33e254dc3ab0c7a1b82521c46b1c291b4e7b086d292570f841ee84970a570f8c7e445178a2e14ac49584f514862aa41998a9b088610f423a8aab1f312a6e5218aa906ca40d413484ed09d6334c004805314aa00546cb8cbb15360b1472b4d9788e63a0487c8f9e99a709ec554d03509da13ac1478d6f15520ab481a912c9553072c68281e51d763cb2521c4f5227e290a527c6a10dae1bbc7038f6c9487435c7af80511486005453f8cd3076633f41db8409070e1b4c37583d107aa2aa41f3849f149d334e52190d71ebe014453f8461002a434c87683871d962aa41db8e17149d2aae81581eb0392072c7dd8aaa954f1b5c6738a5f9db60e1a521ca5f14c229748978a5b07ce3d7c0289108925714ac28b84f5125524b623a83b2925724b44958443087a10fc2398475092e435c87d8aa7081240ac5214aa7802a29942858aa7147e0f54558c02519a529c60ae80e6948700541348a430a1624c45538ab103aa069435086d70dde3c6a521c015088610fc24b8a7114da248c51783e700323352495c92d21ae290c1348d9721f224aa6cbc47314ca2a962858a869487294c2858a6308e6) (ReplayFast.packedGroup 6 0x17946698019133d457e24f84471ee2334c37e870300321a0435c92a7133d29b624f8a6d001e2fc427b8c9b217f179422190da993713dc9408ba497e3004c6178aff888e462c7b887030d722bfc12e825905fa09a49558c9b2066285257fc0ef052a2bfc5f892c516cd29b624f90bf14da111c7b88cd30dfa1c0c01286810d724a9c5f8511b876a127c00a911b22be26748b484431866436e27b90daa2d313dc2f28c32a1bb118435b90dca2bf4324619499d993e0bf4767899d03d6072c148874704ba1adc34292230c71446e00a90cf14da42fe27b849f217e110c2a3826923ba2fc486dc2fd256d42fe2f290bea19f005422390c9217f334c0128bf094db327c90e8bec876b0ed453690cf217d434600c91a2a19f433c86884fb16f54346867837516f6065c68650cfa19e47448b490cf06ea066468650cf802a433c27b8c39088e490c86850cf802a433c8d08443088e30e42a3826923ba2f12867c015219d43467bc8bc4a19f43d45e250bf876a29b46144a738a5e29ca85dc269224142d622382710b1e10cc86d8258a09f1c0c36c90b494db29b482784151a1214441d8504f94da14dc78bc37709e63b9e00291ee9923001485d4a6d81de10b453685d108fa3f0a539c5d109ee1814821826914e60a4453bc47d0b8129ce00a82591bfa1adc0fe86d7219e154a536ca7709f6186c617844714da015c5bc844714e529de30d853706ee13cc0cb8005185e111c536cc2f16f214dc1388a6d05e217dc2f984970bf21c02539c271002a473c53e801f22be3aa488d89e894db09c467590d119ad146638186d9233d0ed628c83b5187929861468a5983ea35d24b5c00f23cd0ed61bb8535076a373c00290bf18650ed6619841520560ed42238c4e876b14d495483b50e062a244b58982876b105421a8433092e11841da904e92d7003c8c9451981de128417e8a6d09f613dc28c92b314e602e44b583150886111c09391492571146627a84f709f613a452c841514c20ec467e851908c23c5a52cc2fd09422964964901d088e465a536c2fd094229dc5368a4b992217962e882fd0942407486386fd0e0609a43a886b9208609742fc829114961792648c443256d1f560b887d494db2e8420d896b088e30e24b5c2fd203a469438186b904ba0a447f58a7e88370bf420d844717ee0a543a3825d08c21adc87c8e0f1345106e17e84a1203a469438186b904ba0a545fb8a6d083637a481583b108c225ac1db800f1e7929ce17e8a73088e2fdc9618baa94e70bf480e8a730e06106c6f486b90762118412e83b720360a545b44ba185fa32449598447203a431c38182690d7209746ba829503c22f9a53bc2fd094204a453b83770a6a13cc12b8313108a12f495b4a778a6a2e848518415205614d49548a77088e3b9c14a8bca9dcf1054773874694ef0bf480e91a50e06339435c825d052a248c00780190c69298681592a905fa12845398a6102e2435c09c84610d0229dc35990e8a4e7003c4ae4a7385fa40748d287030d72097414a8a53219229ca5d0c2fd09422e8452c900b03c24b1c223927313394b1e86382691ae9296694582fd203a469438186b904ba0a447f58a5921922a725d0c37705fa12845d092c7259240742238bed25964af450952cb8026475a964c0ef0dfa1c0c3a886b904ba0a5457f914b17d94b1e94592c585fa128480e90c70dfa1c0c13486810d7240cc12e829513b24afe8f9927697430bf495f829504ba1adc673901d088e2e84961c01523ad4b060078960a5672e748648c9094c3111c2168a61002a4aca95fcb6721922fb295ec0531b95469617e84a123494aee07786350d6a48aa95cca1b00263b3c4d18ffba0560f140f58ffaa56f151c93782690bf24ad612d8e810bcd4ace17e84a11d9e24ba958c1991b8b0ddc6e251f18ba2151c2e085bd05b647c253bc44717da43e4939896c882f29dc20b8bf0933f2e94805899ea55f128417e901d0e061ae412e80fb1aa14ab60078982a5572fc45d28f79193d3c5e78b8746a553015c85d52a785fa47ca952c509182d4a8e234901a946b008451a52a18a1230ea94fc50918914a762868b60a533069c2fc9298a037005480d529b83fa3d9294cc1fd0aa546f629b91bca23314dc88c5297851a3bc2177c1f905dd4a560139256a52714245c152918a1214345e6528f96f23fb44bb528d8032495a945c447185d4a2615d822b03994a1e616853118514a160c7819301fd3016013863c96df277c5b7903318094a0e5b88ef112dd3f1e7e38ecaa5030a34778899ea4ff2e147f68982a4fb1424628527ba1fa30f237fc6ff205d49e600a863ca4ef004c31e52758942439a939c00f1d9d49c68648c2ea4df17442cd51b98a16319257fd1b915fd47a635a875323d2096a936c0fb205d47a68f485e69c4b2e8c71282990e8d412614c9048a4b7496c12e526b8a6a373a934c1f52129499e24f8c3ca4cb128424f8c94a4c7128464a4ffb83923fec024526184a203627b9cf730df133c66788432a4bf15ec293525d9d0217a292dc5b10bd1496616e82c29cff003c4af4cdf88da111c66f8e7ea4af11b414c86351b2219c435a810702623ada92ac29908da1d1a929c60d0a99494600f8e1aa3a3005422391d12341493e30285a2a49b111c626524b987649262858bc4a48f005c8df51dd804a4772707c00f1c1d)) (q (ReplayFast.packedGroup 6 0x11849108a8682e7330471140fd81ee05cc223823b01fa004c00a800f05e611b414c84330e061ae412c82690a162d8452c896285e72e0c27d8197130227cc1e281f51a6206b403b804881fb08ec0b9844701fa03dc88b82f32492106c5fc42f3888e14dc179846d053234e490f83e3202e0e04532441b804a334c61d42f385e62f341ba8447004a2e0c20d92bd13e50bce1798bcc883749dc8d042f3888e490c7bc423b81ee30c42858bc282e703dc0b982f30476003c20d8c4d0a16143c5fb441b801e004c24a8545032e142c20d89de8a8b43144ae4381804a495a179c01504773134179823b24ad0bce2368299243e4a344bf9009150908ee01282f317ed076601291be82e703dc64e850b17d903f607b80fd0476004c00a800f02e6111c0ec8c510a162f3a0ecc4a105fa469480e90490e061ae412e829514ea2dc44f08eed12dd05ce11d8015002603f407b838102e6076424acbb9144a065c20dc0531a6108ee07e837501ee125411d8447203215140cb84fb09e614d420d8c3c8a8b47ac8328b82892b03dc11d90c919be314211dc0f7189a076623682990e8e313a0b9ccad24aa32ba07ec0fd01ee0764223926502e610d48678aff0df22fc41f48f5a81fb03dc07e823b032e0ed627d837f86ee47b211dc0ef1c4a2e920eccc9d24aa327a0b9cba1192903f69388c3281ef03bc1da817301ee06640ec80fd002a003c2f285d109ee127c1bf83e7199608ec80886e712aa110c39185451f9503f60ec80f7033205cc1da849f01de03f424a837f0bcb0dd474a44958ba213dc00c8e0f21fa334c35b84610886170478e854686ff0dfc11d899a81fb13dc24f83e719963f1c87b86ed08861ad467285470e7209a407e423b83d607240e5907b062a0a4415d82490dc608ea1bfc4f7085a1814937823b08860a4453981cb03d60dfa0ecc0f7033205cc1da81d9002a003c24a83751a7a02e4352895d0bca3b5224ac495251d0dfe76a895483b303dc0b983b503b20dfc00c91be86ff06641ba8d3d01720dfc352d18b12f90dfe8d589a683b303dc1da837f03b21254947837f80324a2c66941d981ee0ed44bb81eb03960a446178db51ee103de0b983b501ee005400781d909ee17441bf86a50d4e0f9c66590110dda110c35a8ce50a8e48ec39c46a78d4e37bc5b646a786ea3cd483a894c8d4b13dc14a86a5093e0a5411d86051bde2dfa1bfc37f052a2d9c530896886ff13dc24f823b0c0a0dfc352c3e71996404437684430d6a3a442a3437f89ee2e7c94b899a847713dc9379043088609a467441d981ee003c00a8173076a076411d83750a1e462c5b0837f179108ee0078015047613ec27a85e50c3b462c5bf45e589f641d44ae423b852a003c00a8013000208ec8c58f710df61c0c6ab86b904b209a42f28b7f1de225f22f2c3750a5e3cec4e0894f21f20f142308107020a05c408c8f8314a908ee00a85e5188e0f9c66586e90dce1bb46ab86a50e461ad411d8b808bcb0dd42978f3b1701076607b800f002a004c1da81d917da27645b38969231607d484a8bea892b13ec27a919b23162e7a0ecc295002a004c1da8c2f23163dc438186b904b209a44f48c2d20662de207bc173076a03dc27b81d9222e110c303926e83b303bc1da817301ee07642e884f704ae43f46698461088616f42e085470c3a0b6c16041d9804a2f0a07bc173076a076407b901906ea0bcc31e86f119962e04623837f832e34f207bc49f06fe111c7b8827119a61bf437c870319d61c043408699198e1c5c35c82f7034a069c7ab858f04b20b5c11e83e901ee190409a437fa37e0bce01291a883b30ed40ec8c2f088e462c7b88cd30df2009400c8cc716ce2fac4b4838903ea0fa484a89d883b3127c61784471ee209c466986f919d6477400c86990e2e0bdc17988eb11da06940d3858f05ae08f40ec41c387ca484a0b9c3b506fe070c2f28495001e05cc27b890924fd05ce1bf81c3076a125400785e502e6313c8c586a724fd05ce1da837f092a003c2d281731c2e0f144bf45e5802a125624a8e171c3a0f1431e80191305125624f82fd1c3a1a1c35c91f30c79070e1bf83b50386125400786cb070224242f2890909ee127c39c843508c2110c87c8547051a25822f2c6fd0dd6127c2f2490989ee127c85f46cb876a0dfc24a849f0b4a3dc437e86eb02e61792353c4fb09ea2eda2f2c3d5081240ac95641739ee21c0c35c82fd21d205ca1c0cc4f0026127c17e85e50702449c37686830d6a339409c926d04b9179695790c720221d1c13483e7052a2dba24ac1c3093e406424a84f70bca110c2a390db04d247741468b72892b25b462741c3893e005424a81c309ee17442f284430a8e436c13491dd0d4e25c400c8e0f21ba43f2353d0f9078a11842948f730e71179627b85e519a6009400c907512e1125600a90188387005424a844512da242c4848c09004a0a548eb91dd21fa18e417b82f304d6118423386a10d4e43e44d481d51c46070c11b86cb21ed25b624f82fd23ae3b3c287d07512d9125624f843519a61bf438180250d021ae49538c0886ff0ed424f85a5223629b40d9899d001e267c17e81732336292c6174173893e0bf42238f711a36340495790c71aa21be41bf86270b0e1d1c0c7817301e212542879020933b29b424f915f233626748b484430a8e436c1468ba4a2d3) (q (ReplayFast.packedGroup 6 0x13b46b48bc1002a066c5df800508ea11cc1638ad3245a47bc418882d23862f141be8f0894e706640cd8bbf032e2d84138801509da13c42238f2d234234e431d8bc90c7e0f8c94c43cf8ce611840cc819716c213b42218d69178200540cd8bbf09e214245e68813179609c42238bc7087e11dc24b8ad3004e298c29185270b8e16d40e78567034a102434d86a10d3e1b7437786b50e360eac12d858d06fa0bc42fc83cf0be62f1491584b51631298e0cc8bcb0af62f242548bcf0982129c7d185fb178a0f9c4354813833214245e6819716c213b46b48bc1002a066c5df89a920fe151c2e883350afe09a429481cf05c606941b8869f0c421ad46d485be8ce7066427684431ad22f040cd843d07662f1c5e184470a122f2c5e689a90ce641fc2a385d1066a15fc14385c1057a0dc23f5c8130fd614f440b4a158332002204dcd150135284e0fa903085ab14d45398a63032e0b540078013052a0ddc2868da1032e246427d81f519fe34340d78a13142a09a422382590d5e1c5c2c785910b8e17ec4cf8a1094e70b5420a8a63032e003c00983771b4240ac4894a638a1a0b5400a801301ee2de453191ee94db40ac4a74a6380a601644da4a4b888e413a16ac53505a9290e20c892a85ab0b5427d82d5032e0ddc2794a4182ba290216ac1b30a1a0b52512c377202927861b790048e43189c39049d989ee410a4d4c4f724dd269e0cc8f06933f13d4850499d80b246f24cdc0592231258602c8b1885ab0b5400c899b12c214d41bb80f7133a001402c863d2342111c4cf499d882a0f841ee849707c626724cfcdcf1629266e16a899b12c126766c88e9708c20edc1d7499b8a6a0a540ea8f6904e20ddc07b91ef000a01646e78b3292c30ddc07b82d51336002427685350032383c31e86b70a1625824cdc059165525b60ae814a8a330b9414742d585aa016407b8b2b218a251a16ac2d523de2de216ac377001247bc16a450f84d24772082c1050a1e096216acbc309e203bc12b802521e20b54230846d0c7a14642218c2f0ce630c216ac295004a0b542218295004a47742878e508ce713b48f8449182ba039216ac51920363d4c33986b9084e041412c82d5092125865bc8bc318623de428c91dd185e110c90d495f802a395a4aec3751979253629784fd2145242e195830c921318142f848ed876e4732475c06500691f2602b822f0832062405d46cb80ae47ba2a2c40d14850e062848bac85e714244c040f78702003c00a82f3092a15141c0801500260bcc07b802708d6402c0f5913305221b2c8bf8b7a8d971bec6ab8107020a046402289c1019a05c452a454585e60e0400980150a8a4ac41bb800f03321b2c80a84fb129d1b2e1c0800f01ee11ac365817121ae260a365c381001e24922a2c3770332402c004805313810e0607b92951cae0e043658c3a87031f2407b83810ba213dc51d90b70d6e110c2a382690a891f2607b86cb1cae009c2358d91094230f21c0c6cb01ee395c1c046cb81ee1b2c27b87c922e625fc274802708d60ee431e8d911d2e1b8424b83e3075610241ed47c989ee0bcc07b9133052245cc235921f25622a12365c37705e6066407b901524d645cc36546e9881214d41ed46cba4ea313a179c0f705e64a42353c50917991a962848b7085e703dc179800f0a1a1a9c35284fb12c607d40d7828d0026274c5e58bc5212a462c5e446a781ee0bcc1bb86a70d4a065c93546a58a1a1a92353c0f705e61434007896306ee03dc179850d0d4a065c27d81f5202a06bc13486a7088e2f2a353d0c7179d1a9600a8b6085e703dc17985d109ee009c51d90b70d6e110c2a382692576151612c82911531143e134811901d50bce07b8e5705e60e068b98c3885e742dc223846b004e364424b80fd17960a5490f8a8481fb0ddc02b800909e2421207bc0ef085a03dc07e82f3002a003c1c084170a8a1a9428745458836257a1c0c2f3001e005407e897720162de2179c0fd01ee03bc21682f30702151420b928d0d4b0dd40cc846d05321d1c74a89828a8b0e0407e82f301724a34287c97f23a212564a7841b89f63b521c0c2f301ee03bc2168381082e260400c91bf1875105e23f90f88703105c07b80fd05e608ec86292b10702485c628441785e603dc20b9193249a468220bc2f301fa03dc0778257082e125400c89812016106c53191d1156912566268d971875106e81583c503d6072489980ab06ae40dc162441781ee03f417990c525622ad4498844721a10e0655b91af12610bce07e80f705e611b414c921f24ae00641c0897709ee11b40778257201607ac0e4913306ae0b1481a85d50a520edc2d0844320362de21c0c38112ed08ee1bb819904750e0607e900b03d60e0466f8b788703383454e42f381ee30c211dc5371b9d03f607b80fd04760054007838105e611b414c87470a162f3c6f78b6085e7003c00a801305e50e0612b80ef058e10b42418c3108da0a6441a88330e8e3a5464d423b81fa03dc11d841b08da0a6490f8381082e2f1487e91c3003240ac4b1441786ea105c29b8ee71b9d105e1c0846d0532487c3a384172056495c00c89708837095c07782c7179a13dc01284951876106c31e844323ba475c378826905fa332c628924f1891125614a8375025203bc24a8c510a6e373c6488187150e05c43e44495852a128417e8747235a) (ReplayFast.packedGroup 6 0x160c0cb8b6109e21c7c39080f715a6047c4b1802d04b60bc417e8e03179d00b600a86b70d5e1b5c90a86991eda00b40d246738332207c5e2819716c21c5c262882117820054276838b0996168c134819b177e11045e383e309e212745e78e0305e2096c35b86d71eda0e241db8672903f13140cc871708822f1c0cb8b6107fa0ffc40f471787c60e2c0cc819b177e065c5b084ed099a13147d184cb0b4609a438b8bc507ee0ff41ff8bc11792274c10b80150406069c3ff88070d3e0f3c741471789da0e2c2cd85a304d206640cd8bbf178e118400284f10e2e0bc412d86b719ce10dc39c8b19029a12745e780e70be2298e08585b508fd1c5e0cc800502a2360458c463b8886204a2a1c6a7178514660028e84871706640cd8bbf032e2d8427684f11796298c230854317822ad45e3838b072612fc31d8cd70d6e339c21b83f7178a127439c8bcf1632132c2fa8303099a039c28c80ec8c7718ec0cc8a630a862f04276838b072612fc0cd8bbf032e2d845e5827109e20bc438b8823099622342fa8585179e222c2ee82e7111e16d42eb47178332150c5e084ed07160e4c26581990a862f04276838b072612fc1788ab5178e13c42fa8bcf093a0fdc5e243cf85e2066427885f9079d18ee0cc8a630a862f04276838b072612fc0cd8bbf156a2f1c2308bcb032e2d8427884330c7621dc38185f90d72335c17883cf8bbe17d45e7438b83322ad45e385431782298c23083cf032e2d84221838b08661be438b800d078e258a55ac1990a862f042768a9988aa21561c984bf087d150e1e78a6308c20edc0cc8bcb03362efc0cb8b6109da13c45398bc710aa110c21f84bf09522f3c26184c10956039c0768b1906260b9417e828f109a0cc42fd854290ab06640cb8b6103362efc5e583cf076e298c2308a73178e005413883870db21b5431f86b90e36069c2c88a9919ae298c21c85f90332066c5df819716c22f2c13884f105e217d45e785df10aa208a54cc5f903fa066427684f1087e12fc42f85530a822f2242ac2f10332066c5df800509e2038c21c81510bea2152539c4472035298e1e783b70332065c5b08bcb03362efc1388a63178200548778bc7088e406c1c386d90daa1ae4672871b0b1e06640cb8b6103362efc13890b504b216b45e64a6388b6208242acb19105b0bf45e74821833210f45e384ed0726065c5b08d6d1c6a100440fc9d3042e2f2410187ff0ff610bc3fe4717888606640cb8b611796066c5df827109da001427886990e2e069c2c881fd0bf2154c5e48541040620744e980e301110f3e416819903362efc0cb8b61179609c42768e6d17820f3c40f8447178e206e21f87c7898603b21e7c1991042258c0cd8bbf032e2d845e58271105a206c27683cf17860ec47368bc1077a0eec474800509e2132426384c521be12f43d38829103a2f14411832707d2274c26c8fa1010a02a43e343cf8332065c5b0882112c6066c5df8bcb04e220b440d84ed07720f3c5e04821833213b44108e6d178120864168199032e2d845e5819b177e09c442a881f14c620845e384bd088120860cc8a6307662f0c416819b177e065c5b08bcb04e2208400a846b15a636cc08f82910096073c7b44a638332066c5df819716c22f2c138882d10aa207c00a84ed09e211845318bc71e5a10cc26384c517921be494d855294c720b442a819903362efc0cb8b61179609c4228881e90ab06640cd8bbf032e2d845e58271105a206c223837d178e3e8c40e482d833213b47368bc1105a2a640708812905b06640cb84ed105a2f0c1d98e6d178211840cd8a63051e0db45e58d650a52175c2398a73178d20b60cb819b0332298c147836d16c22f2c5df827109da20b46b285290b8e21545e08d690886038422a858f178e1cec39e8ce70d724034219825915a611847e04855833213b4531882d032e066c147836d1aca14a42e38b6112c600341998bcb177e09c41dc885501ce110c72c838694c713b417182e70a5121560cb819b03322f2c27682e501c20a3c42a836d088e35945e385290bae3ee47cb482d832e066c0cc8b6117962efc13884ed14c62f0400a882d1533065c0cd8199177e2d845e5827109da0014278804b039e1b140fc828f06660cd407384431e860f8c044855313a60fc45e44a6389da0f3e1c783e3079d20b608f80e1105a1a6438b81a5039e14a429385c70b1e111c5e38a63087d20b60cc819b177e2b4c0cb8b61179609c435786f922c22f1c21f84a9245615c62558b188a87154c5e443cf833214245e6819716c20f3c416907f0ae215ec5e48a9904d227642fc90ab0a862f0478f8726953306642768509179a20b42e88529039e0f3c409819716c23d0c22f8bc0905b13b40cc819716c20f3c5e5819b177e09c455a8bc108b6204e0cc819b177e065c5b084ed1ad22f044168813079e2f2c42a8271073a207c54c8ab59eae3d0c36a81cf0e3643fc2944a9983322f2c2768d691782066c5df819716c20f8c54c8bc91e5a0f9c5e38bc5153b129c21f4a9989da13c40cd857b0a4e1b142a8482d833213b46b48bc1000a13c45e183b308c220b45e38a7317962a641f191ef178a0f9c5e4857b24a52a660cc84ed1ad22f044168bc70762065c5b08015000a47bc8e18bc51c2e2c647628017003e258c569811f14eb0584073482d87620ecc0cc819716c2))))) (q (q (q (ReplayFast.packedGroup 6 0x239c01292851aae1ac40a0826905060964477414191ce0514148813311f6239c01292851aae1bec35880ef11de050412e80ed01ca0bc4221845f024a10d447882c1092e03dc1ac814f11c505160cd8d310287143447941418986117414888e7004a4a146ab86b104ba0bc40778257213e377c160835902a6238c17e8715120504ce0c9818f05220de40a488ef028604cc0a288df0cda239413888ff08ae1ccc076843d08c2040c33786810282285416384731741050624b8191031e050409a88e28cdb050c52c41458286047c22880ea82670a440a488ef02860de40c8818f04b21adc342814512061e2c46f866d02651e2e0c98191031e047c3c580e5115e002409d813391c60bf4099414585220524477814306f2064c0ca818f028a237c08f878b01ca22bc44e8009014201d4087813b1fb2016a0a2c2590d6e1a143588d57032606440c7866d0206238c230881a828709a40a488ef06f2064c0c8818f052222e445d88bd01c61e04452866d11be00240878143028a3c3c45388ab1206131c2ef88ac917b0a440a488ef117222ec53a466d8326063c33648bb84d2064c0c7811f11be19b63368025003e00b478288dc917309a40a488ef0322063c14888e31172038421f8497026a1a0435982589173052447788e304d2064c0c8818f052222f445284e704b21adc342881b9efa04d20a4c2910292238c40d827704f622e445d88bd81c6130c21f48bb832606440ca818f114a22641ac901f01a20dc245cc1930322063c070811f087a10fc46f8461092e040c6ac8134916b0054478481b88a2206a459c075001105260cd8379116635840a48ea291670de40c9818f0506097c47f8cdf096e13044818ce91172038c06e843d116222d47dd8585116522e60c98191031e229445c88bb01c2177421e8fb3117933a60cd8dbc99bf097c220843f01c6053c0a880551fa1327e08788a4993b0b7c6e14c9b893e41b264ac72f0af1324602983ff228d302625e905e97e30a9413b826297db08b4807421b823e086a5d0c4f708ae10f42a384808cdb096433680fe9683039426480ea967f2cfc5a0849f0942320a5a0cc87094631fa59fcb471682127459f4b1196e62c5c588849d161d2dce6aa84a309422e9a5b8cb7118062c7c2518bf296e32dc4250849d16392dc691c8b24956b11dc15b8116949334b4083482185ca044240fc14b06b23412409c18901651cd605481868d9f095406b463b9b6235822d0cd9506161cd22b8c3c503ea396a1c5c4f50af6131c2a6402f8a662922016c02d097a00b424b81990b4211841c58bc7086e1be434c84c1005d0e2e0cc802d0ae20664276802d092e0e2c0cd8bbf0c762f3c17e84c123d21a7c017463b895200b206fc2fd23d100be06f802d0332065c5b084ed1ada130c25f8bc1005e1a8a2d0c0df005a125c1c5819903362efc0cb8b6109da10f45e384c3097e35b4260802f1782166c00a8dfd034e1a846738437071606642e885b31799164e26180e68a330fa41e943cf8b4609ae26780ec81bf0e2c276826901be168c260802c81bf12f4016c38b08ba00b2017c199032e2d84276800509e207f4044855322a500b60178199000a13c401683df178a0e2c276819b0726166c2d08bc1066a037c1f483e713a62f24302826b0ed214641a9830e84d7066400284f1005a0f7c5e2843f178e0e2c276802f0b360e4c5e080df07ce2f243028bcf093a066c2c98bbe81bf06640cb8b61005a13b41c98bc1002a00bc1c585a104d2166c2fc843f178e001427883df178a219424e849f179e2c643028bc90e3207f41018f6713a500be016838b0332066c5df819716c213b401783b701be0e4c5e0826b04d2165431d886510d63db41e786ce8c7709ac1c58595033200b427680df07262f04017800509e20f7c31d8bc48e2f05ac268426b8332037c21f8bc7005a13b41c98bc1000a13c41ef8bc50716066c5df85a304d60fa41f389d3179218145e7849d0e62164e58c83130e2d09ae0cc80df087e2f1c016800509e20f7c5e28865093a127c5e788131631037e0cc800509e200b41ef8bc50716160c0cd8bbf032e2d8422185930b2e207c432886b103a0f3c135826f107e117c22b8bc1178e3d4c24e849f0bfe2c643af87630cf21a440ab87b101be04f43c987130f9d207e1c58593005e066400284f1005a0f7c5e284ed08be2f0431dc3e71792146c2a6402f83320e2c0178733178d00be40f8461005e18ec2194813871606640cb8b610b2a18143988bc913a6080c82a402f8df2331c4098199000a13c401683df178a00bc24e8bcf104210b440f819716c213b41c78bc1002a0e2c22185931d9617c45e4847b220a1532017c199103e11840cb8b61005a13b41c78bc1002a001427883df178a0e2c2c1843710ca216437c837d07d20f9c34c887713a62f242c98553111a07f40d18721039e1ee403d80490ef200bc4b148218ba20e2a40fc19907160ecc5e185090ba22f3238bc2fd1089178e24e85e28ce70b6c170859c805b1c5c1c5858309da00140cd84cd098a132c41085a3103e19cc3dc888d064e0a2c0168539080e01740ad86910ec617fc2ec8ab5108a2dbe1898aff861e0d4c0a64ab58332066c5df800505e20bf40a88b18805b131426681990e2e11045e38821178219cc07384cb111a1ee4276838b0b4609a40cd8bbf07c6) (ReplayFast.packedGroup 6 0x26ba089c17d0225332655a84771d9e051c2204cb3829a0cb41874b5b857e11e42e1ccfd076607340e585210aca170a5a9c11f0225079e0f181e706e12d16299908a90ab114c42a4b1d86f234f239ac375032e1db40fa8da70b270f14024407d881202a439a8ffd03163cac1b2836706d20d6406c80d71b66047c230807d00ee01d402980e7083a110c22d847508f207343b690890b262d1458e850b16a52d165a28b210a162d6a5a2ccb31636142c5a24cb3a36a32cc5d9cbb30a162daa659c015199232cc2858bfc8b27164c70a924a8b27310c2858bc680fb036406b807d06ea372c784407d81ae036408f841d0a6a01f425e85929e13047c1ba8d2502d60394073845d051d01f686f83df00fa039a781d29316f10e7e000839e90a710347ee485190a2214c2794ef1888e3baa68ec4471a393bb65b08ee78a1a2de276ac477223d381e0078e069d9f0adc6824eab86e6140c7a34e918a5e3d1a741c40d07a1396620a8e729167066c4594e51893a0f4a68fcd1f020d393e2398e6e915b14d44564e258af6153a710c19b1b9d380e3318e21243d37f676b81009bdf09c467f4dc388ae0a0c2d14db99d563ca26dac269228936c61f48ea89b530de469d4d59894646b26aac0572025354e24e920a9aa33d943734d2d803e05c47814d118c7a292a687c40919f1026e04d86329a03019c31c4cff802232fa674c2711ed1326e81d8030993340ec01a4c8f80161e2a5d0c00b0c7922be29888ae969700540d24b49801a07546614a75888e450a47eccd7001a3b0245ec52f1e9922ee1e08d4091730ad478a48b7879a364245ac1971a1d22ce1ba8d0c91630dd40cb8d1082e7006c0b948af86ee3cea456c19b09e50a7e14f85cc915713e429448a589f62292454d09d039a0d741b848a787d23baa452cd751f9e06c244fc4970e652276240844090370ad484e47cd8c261e4626087328f1f0cbc188478783c235d23c1c25101b51db627d90808ed70d6408a81868e2304540c4466d84be3c9232dc65b1692498c647465b8c7632642518b4a8c77127c24e8b4e894b0f343648711094905263c78791001104ce126821282071f2c3e6800881c701ec6f040a1893e04d2036c10311be047c05080e30886064c0c88195031e0a440758269051a0a0c47288ef04b21adc32d81330f0a1e1c44d80090ed62364008806f00da0f8c0fe820311fa13f46dc88f107d223dc29880570d9e1542099c2910142038c22180eb050623bc13482590d6e1b5c14688e505160b6c073835902920dc409988f1002a3da40e7804b008a0edc0a28255070a23641f183f107d223f447b84fd0a621542099c0e70a0613341c940e381c6240408188df0eda040c46f811f02662d02165c3b311e504ce14888ef026623ec07189010c7623943c188d9002209a412c86b70dae339c219846108d223cc1d982cb076e0e1c478463b81420a343364281850218ea3b6c2b30ed91e0e050810311be064c0c881950f060a9c15c811f028a011444c81e323a51e0e07189010edb142c473476b832606440c787850f0e22cc452471586b24962071c0a10206237c09988fb0326065414882b7057e0aac15e88ef11ce047c38a88e501c61e0c46e8021028a227c3b5845f11690516069814505160dc23b5c193032a1dac3b680091ade014c4718c9b11ed1e0e08f8193032a0334027876b0eda0022071c8e7023e1c5447281930322065446c80110f0609a4145825906e21adc3c588dd01a2227c07188988f17008431c4783823e2d020a4c33706e2092c0a447158a0a0a3467d81af01ca081c693814f84963cba050c8ff026623ec0508443088e39f447840a18206237c09988fb032606440c780a1056e2404336814f0e2a043c45880e311491c560c9819121f223cc23488a901c622da336c14f16810f6683586fc829f040c08f88de8143040c46f811f014209a45a041459f5e4762050c10311be0a44477813311f6047c0a288e704b21adc6738433086a1184089829111de09643588661032606440ca818f029e1e0c44c87810012028446e8021012e026410e840919fa23cc20688f700b214d47fe856e829f125c14888ef04b21ad40a783d91b26057409d88dd11b2008431a8013002223c46a988e487b3125c471849f094223dc4818537099e17d20a7c13d065a34ca0a2c10311be04cc47d829105660a9c15f82b9120223bc47f811f029e0514230846921f223ca0a2c1450865053e47f8443088e03ac07388f106660a3c1b8850703be3d540a4c24d0089051638186b904b209c40a0c41b11c9040e09988fb0522050408188f1028a053c0a480150026239446c85050a02014402988ff11fa238c8c588f6829f001c0028191032a00040a74145820623c40038005032206540a28149029f009400f88e711ba4ac465e805511ee236447183e9093e0f4c32e806e8293393c9424145820623c400a801311ca2364778805104fe238c07b88ee8207040c47983c720e2355c37d900d08863502081c193031e0f0c76b81030cde355c37586fb0866110c1c683e3076210241ec83d111ed050609988fb03260a440a08199142a34c4275837311e63fb4478802708d6239400a8e50828304cc47d829111ce050447f8149028a23ba0a4c025250a355c37d86b104b23de413488e5032e3bc4698850711e6458447841418522)) (q (ReplayFast.packedGroup 6 0x1edc2e082d3067e10bc2d689070c9105260a483f58ff620143f8848d1baa0c6e0dc868c8293052409782d7936e080c59841b98e86142c2e44149864620fc425884100d612340ad868d0d1e1d0c7b787db04a2094c12287731092202c214853f1929031e0cd87ff111621dc43287b906461234035819102b61a3434786910e861c1c397844b06fa21640a4830f018e21120a4c629067a0da406587e1047a0b5c1b140cb80863592063c371046a031c16b87e104a2094c1228779110e2044214853f0af1031e314819903360d8c2e5833f0b4a0b0c41b409180c2018c3fa405f832e024402f84cb099e18340a44091866201a40cd81971a7e0dbc17291490425017e1988069018e125c02f871701e9017e198819700be2a2c202821280bf0c6c0dc833109da031c2c1805f06d2093412580cb0122149a065c19b0efa1c243488763207e17642ef830f0ee50246034805f03360cc406381b90636090c125809107fe08d41b48191099a125c21f8583000a0fd4384868f0d2219143b1903f0bb2177c187884902a210ac39280ca87eb01a424b843f0b0621ec448862b0856134c44183f5075a41ec23d40918496090c1268191092e10fc2c184ed032e085c29c872110f622443be88170c5610ac26988830122149a1fac4f10ad50246448907b1b0a11ec04883ad10e50c6e0dc84cd018e125c2c18331032e0c6c29c84050266084c1b4823509110c6e26681b90f761f0431380690f6a066c0cb833109da166c17380e7018e125c21f85830332001410b8a8b00fe0ffc1b4824304961dbc3d1879d032a10ac26987b720f60b0c23f87a9021606d40a684a48373065c127854b1515031e06381b9099a12fc3dc41b9866201a4276859b0b06017c27880f502d6199c3da87b10a72153428d81b90f5d031e198806909da166c2c1805f09e20554063888d10f612fc43580f50cce14e42a6851b10b606e6245837d07ea112c38386f281eb13b427881970636085a063c15500be0cc4002819b032e1c8438485390d1e1a4410b8a8b0c8a1d8c3338369049a090c127903f097e1de440888870bb2031c187808b011a05440c587d280bf0cc427684f10336065c02e82170266084c29c8369046a0dbc127828f0b0618342a684cd097e122402f8887111a1de4193842b01ea180a02fc33100ba1aec0cb8133042e14e41098369046a090c127819b06de0a3c2c1860d09e213b42a684cd097e0ff4244819100d2039c7d1859b03fa09a4002805f0e3e1fa443d877d102e2244215862b037220f40da84a5029a054418785f109a6298c44144d389a610bc24286430e1912967d1819909e2066c186907916e106e640b877d033200140cd909f021a042444180b3029a1f5c217808d1499017e7d1800509e2066c094812f025a0c343b9810320f2017c0c48109037112263dc87c10ede1eec34f842b0bfa03d62ba876080d313b42788197098a131c22d80f500ba01a410b833106371534127821281eb0c6c22e80f4837304a40cc8197025e2dcc5b8882b0fb606e465f431b899213140cb853909120526333821681eb065c0cd80e1097a3a8c26484c7098a13c400290df09da19dc2a9854d066234fc3628367059a0b9c16d80f5094a0c6c3cb87990e121a443b186cd0bb2177c1878148894b066c44588950e121a443b186cd0bb2177c187884a86370644278819b0c52124c3c0886b111a1fa418d85d90be217d41868129094a156c439431b911a0664002819b032e0c3c0a8884d16222dc418d81d50d7d1e06002819b064e1c2435f868d0d2219e43b1811b0d9a03bc2ec830f02a20624392883701e21f4a392c5d90332065c2ef8b1116e207543ed40f589e2066c3dc87c10f621e043df87a90c4e064c249869f01ea1d7c300831d0f5a0c3418781290be212942ad87b2894b135420f84a481eb124c3a18679023603bc07a87b708fe16942e6469f833617642ef830f0f5919de26484c513de199e0028197010a48d404440698cee13143fa848909e213b426385531b8e065c278800521be13b426384c50aa6122433b87f5175213243d08069097a1ffc22182690332066c5fa8c6919020fbc0d386a10d3e339c35a871b08ba32ac22880e11ef2328c3c4858f0cce134c2194489899219dc3d084c7100e0c9c31384bd0ffe13143fa8005011213c486f819b032e117422d845101c21e2479287250912271a392c8070a76200c3ff84f107ce0f3450387f90bf6282c2ad85f08913286c5008a1713f63cb41f684890e493c961f883eb183919de00284c9098a022425e84c709e2437c2218269032e117422d845101c219dc7848f2500d6080c0168b7d16f62ddc2868e9b16f13c960cc81971e4a27244e189c7137e0f9c74d850d13893c96191819b005a27ac4f689e713ca27c41f38f431e5a1e4c0e981d509121afa33bc4f109da154c00280890cee1ec478fc9ef1e3b30dc6e3c3e918412ea65ca83e9175119de0cb84f109da154c002808904d20c8c78e89ef00d621943c9867717622ea424f849d1b8e055a33bc06b064600b461b8c21187e3d0c24f81d303aa3d4c24486769e3b21ac78ac06b13dd3c2e2ef8c4a9e131f042a087b08483066c6ea81570fe204a41a98f0a819309040644cdf896e365466f8d869b7b06641bc82bf08ee045c6de84409b97047c10d807780ee01126d3c05700a6) (q (ReplayFast.packedGroup 6 0xf7c4f789f5026221ac4468b3f06330f9c4f541318a8204c218bc4ed072620fc26c831b1e3a288211fc4f1000a0f7c18c823f01963c7430081318bbe2192065c4f1000a0f7c0cb82030a822c444324065832e066c063805f00d213b40cc800509e2039c172828f06ca0c5c19480650322032c2fa85f3097e02242a98131100e21ec435884d00d60d0c0ad853f0d2222442ae861b102e0b0c11b8341107a00b446d89e505260d8a098c00500be13c40cd819700d2039c172828f0652031c06585f5097e02242588065062e0db41b281310ec61a44384815701221084035883f0eea04ac06d84010f9d10863f887710256036c3e28401823e0622098c4f100be031c0cd819700d2039c172828f0652032c2fa84bf0be6176403286cd207e10043fd858502622012200c54110be161443481318c36175a065c0650262066c0cb806901ce0b941478329062e0db41b280c700be13b400280cb1ada38d41c98401111a05443ff88450c4e06e43bc8061047f27bc24489f4819701940c881310336065c03480e705ca0a3c194831706da0d94063805f000a032c7d184bf111a05443ff8877108a189c11f805d080a020c0ad869308421f4c0958b2f166e2ccc22385fb168510860c4818b0152047c0858cfd10e221f41e4842110b108fe3138199032e06e43bc8061047e27c4269812b0fa6062408f810903f620dc3f0833f05a21902269c9b9088e26ea0dcc1910332066c06d811f007a0b040c487e1106e1f4c11e833f05a204ac7bf40cb80ca066c0cb806901ce0b941478329018e017c00284d1011206e406584d909a601ac101886b170217ec5c244d389a627d226cc84d0a8220fa269c48910d612960cd89e713ca0f9c17e89eb095e26da246c19b05f22792244c5fb13e1032e0dc805f018e001404480650336065c03480e705ca0a3c18b836d0fea201c3fd853b100610a40ad868d0e8612241be87f30196146c3ec8805091a16147b74489940e17ec50544298fea018c1f883eb0ee2035c6aa8c1c837313c4276805f018e154c002808900ca066c0cb806901ce0b94147836d03721fd43fd89ef00c61dc406d803f0fe60df461041b989e213b402f80c70aa60014044806909a201940cd819701ce0b941478329062e0db41b28199037220fc420806b144228144fe89dd0636111c2eb8a1f1f720b044d98295105506e64f7806100d61dd443580d701b600fc31381b9023e04a409581890f9d06e627884ed10a20644002815702921a4c0a584ab015205f41d8885d08fa108443040658262066c0cb806901ce0b941478329062e0db41b280c700be13b400284f10f421ee43e087b50f5a12fc6b686270112154c3d88f09068601940a484ab095e06e2032c12900c90d0e2768d6d095212b40dccf1d144228142238a1e8293065c16b8b1280cb1ec4073819b029206e43d780651e3a288c17e89fc8293322c17e8c5880cb0f2c3d8819909e2066c065879d047a05243cd818f0686122408f803f05821dbc3d4842900ca0b441f986f50c5912263cd819901b60f243b7904500ca08cc4d7808d0f4505260c4818b023e405c1e44131826213c4063805f09da3892098c0050336065c03480e705ca0a3c194849702a213c406385f509a20db41b281490262122443d884107eb04bc1fa448985ca175c278819b032e0a3c19480c7092e17d4034843f091221340978b2f166e10bc2f088830b6a225a244c2e50bae13c40cd8197051e0ca406384970bea01a421f836d06ca06640028489094a04b408181890316047c08581fb10861f6c21780fd16222dc40ea897a894b2cdc2ed884f166616d42fd8843085e2d52244c497087e066409784890bbe2cbc5928447168e22ec1fb84198a1a196a098c005092e054427885f5087e039c0cc81970f821ed43d685df166e04c43cd8189023e042c0fd87b70f3a10bc6018bb503aa26920a4c0050336065c03480e705ca0a3c194849702a2031c0a484190f7e1f042c287b4883301a40638329063613c424b85f5087e0d940978dd50d1a1d0c1fa889510f6123459b85e1112e188c2d28b2f085e220c7d9883d05a617321fac5df166d0c6e426884b0b0a21020a4c0050336065c03480e705ca0a3c194849702a213c406385f509a20c5c1b6836500be05241ff83f509121fc4426884b1082189c2468419109e176c18d4419800a13c424b83e10832156c06b818b10921dcc3e5842b00c21362244c12f16650fd627884970bea065c3d087c10f5a177c18dccb71776080c5134149800a125c0a884f10bea10fc073831b02921f043d685df189d0526002812d025e040c0c4810b0212052218dcb5116ae12745af4149909a212c4208843105610bc169871c818f01a40cd8197066a133c063914d051d031e26084f1000a132c1ef8069087e133c19a805f0b0616543068607050e039c0638149063605341a9815086370da4002808909da0e4c0cc819b032e0c4c5888b71167e0fd416b831b0f5a06e409887af0f36032c1ac835d0f3a1ea40da87a286370c8c097883f10962104035848d0636056a1fac3f50f4106e63da837d0f61052603484c1087e132c303805f066a133c2c185950c1a0a1c0cd819701ce031c278800507be0c3c0a8819916e22c441b88235011205243d087bf0f6a1eb416b8629091a0c6409881b90f360624084810b0f52) (ReplayFast.packedGroup 6 0x166c2da8fb30c4642a423f83690222047c06d4091800a032c03184bf011a05440338fa3018e01a427680650b3602443e0887b109a2234191812f02b22cbc0a48689093210bc2f086951106225c2da847f0c4642a4077833d02ee1f5a048c0910196018c25f808d1f461eb43dc85df029227d41ff92671889052600280cb00c612fc0468151166d02460a4815b000a032c03184bf011a05440338fa3018e01a427680650b360b9c2c1805f05161c8429c853d02f221143e5812d012232440e1cb2d093a2cba0bcc0050bbe177444387d3111e04ac048808304aa0dc41af855b102202ec4388095148d056e0a48063097e031c034806502f2177c2ee815b111d05e60658063097e0234063806900ca21142ed884f02b726a485440b78ab602da0a4c067064a01942c191b080cf018c25f80cb00ca160c063805f100e0524033408d800a066c046414980be031c40380cb0f420c9c03184bf0ffe01942c1800509e2066c2ec90790be240fc19483550ec60c3434882410299019e002819b00ce1fc4046c32916dd019e3ff87a10bbe40fc7c3876280c7032c063805f00d213b400284f1072613440448553011a019c3fa88070f421fc40a480630ee2056c29d880304aa10a20adc15b033630841f48c13189630dc17e84af1661056e2568f251e39055e62c83e918d1052602f80c700ce201c06587a1064e02343f880690fea13c42768553000a0224268839300ca160c0a485d9236105260a489ee80cf023427884ed00be031c2a980050196022403484d10726019c3e0886b109a01ac4f78131095a052625289f482630c644f3411d93860f9c4e34091832e0b5c4da4067811a13c4276805f018e154c00280cb011201942c18269064a04743d8883f0262024430189ef18961d940338191064a189c0cd8197005a2dfc60981ff05f203ee6f681d305263da2048c131011a047441f80cb0f6209a403480c700ca160c002805f011213c4276855309a2125c07d83250c4e166c0cd81970a7a219c0a4809104061dd45ba8b850d9e0bf458685d1029606043114149907e27d424687b1032200140cd8197005a27044f2820105fa0b5c0ac814b0d2242a41b185b7052620ba098c08d023a20fc06587b104d201a406380650b06001402f808909e213b42a984d1092e03ec19285d9096240fc3ac87630d561a44098853d10ce056c0a3c1970122080c3ba802d1f6214340158b790ab629b2098c14902561f3c7fe808b13de02443ba80a7101a08dc1a0821e823b13c4276805f018e154c00280cb011201a426883930a8204742568f1e823b01942c1854104d201a406380cb000a017c04484f109da154c2688497011a03ec30a83930336312c08e87ad00d627f492e825a823b066c4f78f1d095e052417e8c1281f70c9427885f301f605bc08e85410c061d8c3488c4b02623c543e141318a820c940cd85dd0f5a01ac0ac89fd229e096a08ec197107e21b42ee8c4b13ea080c5c240fb800a052c07d87b1107e21b43e785dd02562cda07dc3250a82180c3ac87630ece1a4407d87c30f361eb42ee874081f701ac0ad408d89e213b402f80c70aa60014065808900d213441c9819903360ca408e8313061e12ac2578147067a0d541a7835101f602343e087b50f621f0c3d4879b0f463c24313832509ca063c11b8f1d140a27f44ee8a19143e0a4c0e1408d81f6066c194811d061e0d441aa8369018e01a406584d10626051c0948065000a017c04485830646055c3448695026208fc44b87d7102e05e4045808d01ae1df211fc5410e3d04c643687cf101a05e4045808d01ae1dd207dc19b06520474187834f06aa0cf40638069019613441898147095604a427680650b36017c40387a10fde20243e2832709ca410407780fb0ffa174423f411d8652017c0638069019613440328583033617642f784b1061a0d4c08e88070f4220243e2903f0eb21d9c3a0411d83360ca4063806901961344258830d06a20da419e8d33095a176427680e709e2017c2a9800501120e4c08e81311e3a1ec4435882f101a064419186cd0122189c11b87650eea37b406d82d1007a1f72098cf0900d600b441781bf101904760cd8329018e01a406584d109620c341a9833d0bde12b425485d909da019417884f100be154c00280890b0609a408e8f090646056c34486910ece1d8c098903f10d504c62a088970fae139430b411d8332066c0a489fd13ba286450f850d04b648fc50840cb818e01a4032858300be13c40cd8333099a130c0b0816b01ba032c186831306aa17c2065c4f1000a0f7c2768553072617d406588450fe220fc26c81491e3a28642518a22819710fc27884ed0aa60e4c0658807063604c2065c4f109da154c00283df087e0e4c08e813101963c747858864823b0c74278800507be10fc276839303321fd43ff87890ff62dc459f85df091e0df42ff87f30eb21d7c37b8707089210bc3fe850d0cb60eb43fc84d5083e0f342084065818e017c03484ed09e2066c0cb806506661334261816102d60374147855306ce0b3417382e3061a047440387ff0f121fec3f888050bbe123c18e85850b9d047627885f5000a0f7c21f84ed072606640cb831702620c6c11f80cb0ebe3c7433c885f10ca1e4c3ee8b711622123c0ea811c863713c400283df032e21ac4468f1d04062c42098c4f1000a)))) (q (q (ReplayFast.packedGroup 6 0x11742288c23188200541f390e521c621ac7c087b081fb017c07e806904e2017c00284f102d606dc86f812e836f017c2769207187105e602f90c0825f1f1c1ef40fb80be03f2034c05f01f601a407ec4c704d503ee0b580fb000a13c40cd80fd09820f7c60740fd80be20740308539032e20a429d8541104e03f43f640fb80c214e402f819b01f605ac40e812f07d61fb44f28541014e20a20b5c05f02b7133469b4149849e15aa097c1970a72085c02f881d014e20a429d882701fb093c10a8337065603f4095c4bd01d903f640c87a710520014278819b104605442fa812f0bbe2cf207dc061033603ec07e89e5020714e410183eb20a903f607d80610a7201a4053c005032e133c04480850672029a07dc4cb00d3018402f84ed000a13c40cd80690b4603b40b584cd09860e4c1ef80fb1dee31541f889fa81f7066c435885f0b123052034c069097a1314278800521be01840cd845d08b6114407d85fb10d6223460783e7093a315a07dc19b18b631ac63883e7093a219206dc0151d9502de04280a7849a0852034c4bd033600b460c850b005e305a030c05f09da0014278819b005a032c06d90df098a131c26484bd08ba116c22880e500c209c46098c0f181630442a68553049e01a424f849d164e30640a8814d1c7202dc1748125010a3e844b980a903aa1f7c1e687dc80d313c427685530a9a093c1398271005a066c3dc888d10ca161c1f4888b13ca147417682110fc20dc40e8806880c330e46118c4100c2313c24e886507d203ea030c4f109da311c2a9854d049e00b40cd85f50be20cac05b8355014e0dc41868125025225fc0ea806081f71ee4390888c81b7032c02f84ed09e2066c076816b02da133426780f50b46154c6098271188d032e02f84ed000a13c406580ed02d605b426684c3099e03d440e839307be154c78f40cb80be13b400284f1098a131c26484bd103a1e9c06380630fda154c0448f14818f208c3d38829000a13c440c85f502a20fd2031c4f103360cac04685f106aa018a05bc1970656084a053c2e9000a0224042824b007a3592031c30d0252018a046c00503362dba034c33d0c81019e1e2909080cb0cac0a8406380be207441483270bb20c0c7db86cd0fda1d8c07a869100ba0562030c7e90e3e1e7202fc0a7011a018c278806500c241e419480c700d213b42cd82e7097e17c41aa837105e20f8c065805f04d200140cd8067016e153c4f78c131c6a020c12d8c2104a2036a05bc067011a018c278806500c241e419480c700d213b42cd82e7097e17c41aa837103360c34065805f04aa357c2be89ee80cf00b4053808d0196001403184bf09e20194030907903360ca406385f106aa0c340a6806909da166c17380e706e20bc403382690a7203ec4f2825b0d5e1a6407e8b4b034a279c0068d691226010c01f811f0206429c12480b681fb0754489811f1cfa429c07e840681f700b405380690196066c06384ed00ca166c173806309e2018483c832901ce046425f85f106aa0dc4178806707c6017c13480051c6a020c05e8255048e094406987eb020607540db897301f6096a081c7e90a7a1f9207dc02d0d62193406d897503aa003401840db8d6e1b5c2768f271ed9029e046806309e2019403090790652031c03484ed0b360b9c25f85f106aa0dc4065805f04d200140cd8197005a27045ba84051c6a020c0678b7f16ee095412380d314aa1fac4a78021037e003c724408d80d2032c0cd80c709da01942cd82e700c613c40309079065212fc2f8835506e20c3417880671f46017c13480e7023200140a6819b032e00b40468b7516fa096c35886b71aae029c14a8ac302fa047c52a8c8f129d029e0cb802d02de04640488ac3021604244198837085e20c2048c02501fd02360168005029a05bc0cd801104060234609825b0d621adc6ab878b150605f4573802520dd023627884ed0afa153a030c06700c612fc06580c700d213b4032859b05ce0014278819b032e02340a8809100ba036c3138325029205e407d81030bbe1ee4030877902b60bf40958b750fa6080c0738ffd06c202a40538c13037215f42b5415b80c612fc06d80fb0206177c06587b901220014046815100ce01942c1815b0a721c7a0adc05d032e056a081c0fb0196018c25f8067011a024406d814902f2017400281511f46031c03484ed00ca166c0cb88450f5a01843b9810303860ff40adc2d71619040e422805d000a13c409681031ffa42a41b080a7015216d42db81890ad61c4408f8fb081f7032c03184bf00ce0234048800502a23e8c59b815b00ce036c19280650b0617fc3b280050196018c25f808d02a2024459b862704d2066c0cb802d120630645c282f7002207fc07d4179800a05443e1888f07ea213a0a4c0db0196018c25f808d029217742ed88448293019c06d83250c4e024400280cb00c612fc04681511f46031c03480650b06017c2ff87590eca1d9c59b814902b721143d68061025a1dcc081800509e2311424f807d07c230f20a4c4ed0b3613c40cb8345005a240c5c281ff040605246f68c4b03a6153c28e87e082930d1426b861681b700140658063097e02340a880c70f822134446812f01b6225c2f08b3681b7031c034887b00c612fc4468005019602340a88fa3109a1f040978b2f085e220c033809100c21df402e84ed00ca) (ReplayFast.packedGroup 6 0x47c03e88f3070e0edc02581eb0597143447341458506426203ec2cb0122237c036811f00fa044206bc29711dd01f608f83c52056011c02580a900fa07dc0fc80d702fe0512165c2cb11ca024446f806d11fe111c87c84610866406c37c83b70d32047c08880470096073c0fb902b169602a403e82690922035a29fc1cb11cd0b2e048857111bd02460c8818f059623940cb8091002614fc46c88f70a9e23cc1ba8d6f11c6127c07b813511de1a040e186fd1ee223fa2a7c091001e235c00082cb11ca064c0c7846b0202355c37d916114c223fa048c2cb11ca024446b80190c6200640c98195031e19346ab803101fe073c1488d13039623bc14a88e68a83064c0c7802708d618c46ab810085970b2c2a088d68a970a0c13142cb802a064c0ca818f00320b2c34d854f11e6152c47381d50062069432882690ce203fc148829504c623ba2a7c019032606540c7846b07720404019864b0cd5152e00a801905961bec36880ef085a064c0ca818f0e1623fc2a581010cd6192c0188033039e0edc0e583b309ee14a42dc847e8a9700640c9819508c211b41d98901076e170c01982910ca219c494242cb803200540c98195031e19346ab803302020edc1dc84610595150600a80918326063c0368541004a18c431e8d570e061b640488101052a11ac47788f30e16098c14188fe8a8301b489988e68a7f0ddc00a801311ca4af446c453d9fd2086229dc5331a1215bc12491a68a470ddc1ba89988a3711e48e544a582d234ba0d5c8b91e1a09fc2788d6104c634bc1a78401065a35dc28084a5035607241028d72892b003c00a8494845708ac80744f184fe443a26cc34f06b2052a26bc12f06ba052a26ac28906e1134e15f8d0a89a3013c75044c983de06b2257c3791a19129616481db06e1123e2848c42891b30b46148c2b165630bc8c58c1a80f307ac03c448b9e5612ec02b80b11565122600b80bf22a218c2224c16f08c2045a214c3ab085e0f5215acbf1222a0ad440d8d05025e0732211c4f9084339f42628dcc883f111c00a8a7304e20e1c8d086d50d721c6c12c85ad0b1d041633886b5020910460298fbe88030d3c0d88fd3035d08fe2838fec81471434616407983920dcc1e386a9009228540518079047d0fd61f48e64838f08940e343f386ca0db411943e186ee36821efc3c11cd90f3e0b8846b1a9d0f3628183ce86c70fc47f040ab815638ca1a1c3e907a10d0609d8dba867b194c01a4325899a039a191d00f05720d7408843218d422d2a18fca3301d50c761f882030e3105660a6815902a10c6e24b8eea86330db41b7828e862f0ee40ea8dae85f312ac75142f788ae3ca2081c11f0206443a16bc00b0c690b36664901f15690a4e6b090511a850a061b0818882ef19d434a817684e7094c16e837084df186c2998568807f00fc093426b88461cb2120c3070bee0d6c682423f848e035a11bc35f0c45087e2268d7e84231534830855084030bf447e41ff852e39220e9c4f919c639a482641d1869e3f3a064c5770cd203220e1c2811dd106fe27585270a4609140dcc2eb06e106de22b843c82f3122c1be8d5a82d713a42cd415b85da049a0acc3530319051e0848188819310ac064413196f230b410189e8825f0ca46bc411d8d6a33943a9825b086a16242f34103a06a0acc13d80fd9152044207dc4e91cd503d629a83fb1fe9032e0078013121d031e27a925e816f2bbc2348af0814f25bc2848968811b0bf44c1406b95ae2b6c2348ad880d3143464b40638a1a2c02030c76b0315017e276800509e2065c030805f098a131c26490df00d2018c0448553016e029c435880700d6272c046811c816f13c402f84c709da131403480630aa60014264808921be01840cb87b10f423c244e5845b1751029e278805f098e13b4262806900c6154c00284c90112437c25e8061032e029c05b8b7b16fe2e041f585fb20aa2e1429e85f1028e219a05bc45d00bd029e0308197000a017c26284c900d2018c04489c0811b116c02f406980be1144034406389e2017c26484c7098a12f403184ed0336029c195808d0a72153407a85d90be201741aa830d025202dc2ad80c70f661f043d883cd09aa0c8438740c7816e017c26384c500c60c7c0ac868f0d221bd43b186cd10d621cc1e6841f07e502de02f84c9098e12f4031888d0f720c847da406989e2001402f90df0992131c25e80610336065c0a885f500d2211405b8b7505fa2c3202fc05f04d6017c27685a300c200142788197170205e4076816102da13342618b0d01ea0e4c1ef843f0aa62ddc5bd861d16f9018e030805f09da001427881970196018c26684c3099220741c983df16ee0f9c5bd406380be03b407d805f097a018c06340b78336065c5c691eb162d018e02f84c90f4e131425e882909da13c405b853900c6154a05bc05f09921e9c262881d00c200140cb80a70fda02242a0806b1395029e0028197042e0cac05b4069800a13c40cb81510bea2c42030c0fd00d2018429c805f09da001427881970996130426380a7103a0f7c1c982170fda080c09840fd80d2017c07e815b103903f602f80691052018429c81970a76150441387ed049e085c10a83370656031c25e817880d301a4030805f09da09c407e80fb02d604bc2d18179020627c2097c0fb02d603f4034826f04e2018422184c908b6)) (q (ReplayFast.packedGroup 6 0x6a477180810a4e08241b883c9026608d401584cd1f4a408c04585db0bfa1c7c3b087bd0e5e15ca2edc89301921dfa0d4c3310d8206a404045cf86be350a040c00706d20d541b082130102052a2e6c4bf0321172e2978605049e38e48ea83708177001c05d80b5048e04ba2e4c52f09fa181471245c3948a299c51780f714d1124e84984930cf6046a2dcc9a91ba241fa2dbc2710406335c0088cd8809b0f1c73e8a5903ea01320cdc37503360adc90684f2885312ac22041c7856601540be8fdf085234141828371038e089412880b28853057c17f814a857718f437086f10852442a154c2bb05520dc2106c27904190fe627f83f90b6b116c1c9404d81c201322d6c3e71a3916562238589a2ba18f4885458787d23bc22c2c0150a8e276483f84430bf20edc2f38387198e1d2a2bec28d01d915e600e8fe1001e3f922bac04f019a204a2b8cf5d036115460ae8d5e8a9f101c1e480c68a8318143a444dd823e011a229c50310a9109e8898d0c8803003472543df8cae331c039838902aa415a1ecc20307d638aa1a0c4dd06810ebe18185f281530dd41bb80a908390e4600a917c868318946834179884e05e2165cb7d1702111c5bb42b9856605b20cbc19709f612ba016c50d005a13ca143c4fd249d02ae0558f12832b008449241938ba213a483f852904a607ea0c8c52f1211063e25e83da82db098c09d8d04828724e400f8924828313b42748d2882770ca475d909d23f104d627c8a98821f09ec71f40fd87e2080c6fb838881eb015c7df40d787ce3d3c1e940ad8a0e02ae13f840104c50276148921e812f0f041e2897480db13e41ef404b8a06114c6b440398072235c036804a807300e414388f081230ee4007801d07560f542308497070e110c21d407d823e0442025d133059500e601c8e7d0076115447d403989f2235c01d88fb08aa00ec47d803911be3ee40564039803a064c0ca818f1ad20edc02588d919de23dc03e81010cd619c432586df007214341d581cf11ce103470688dc80fb00ec47d84610879012e0c98195001601f201dc03b11e6025c46f85410326025c46f8091031e00ec47980270202355c37d804b11e20dcc04e802d11ce403422184f900f235fc68688d707c6240c0058e9911b20fec47b4097807623cc04b82ca814306440c780a0812f025c47781030155025e06b8097009623c41b981990012024412b810f0156047c07e80e702220ccc09d88e3075e23dc798805325620d9c1b490ad051d02ae04b88d7015603d2087c097009623c407580ed023e235c07a800d0016239446c85071b9202040d840f5807623cc00e804b11e2064c0ca86310c9a3b4c01940d7807623cc15f80ad8a12240204bc04b08b623c2048c03b11e611a4480846b11be024479081cf2136087415f819908c2012c4788373032606540c78db3022e002446b80ad003a237404b865f0c9600c4055c00d0281027601d8142812300ec16588f280eb014c07a403b809623c41e0803b11be012c4788193032a063c04888d70032035c1d983b108c2102408080750cde19ac1c88d150c9623940068031039e072c0e48c9d043a02ac04e889b0162237206bc8e70076237c04888d70032012c4788193032a063c06b839111ca00340ea80310ca219c46fe40d78122235c01d88df1dae01d622180190326063c03a40918096108c478407599e2040201dc04b11e201d473740398076000401c4075809623c421184791202024402588f1032601d44718135021e035c1b9800908b60d0209ac373032606540c7878511360ae40b64075809623c423c890108c202441b98193032a063c1d788f7026a043c2a887851136371400488dd00ea0f6446c41358122064c09a80d7833600b406b878c8a7f01648f740918122238c02588f1023e14fc09a84ed07bd04d646b804b11e20dcc004813508c20ebc47b8dc511ba0f6402988d887b3235c02588f1031e002c7028488875f06440c7849f07b21ce209ac04b11e20dcc0048117026a23641d788dd015e33f21d7c00b032606540c78017091218c4204864d075e0edc0194135832206540c7804f00a6237447b8017026914fe08f804b11e232747374135893e04d433f86611c32026215cc191031e1d740ae879a82db362c06a4091809623c404880e11175024602588f102c2116c076404b8096235c007809111be064c0ca854f0ae200b4473853f11e60dd41d98cfd076e10240b6803b0c9e345437582b911ba488447b91071b16238a15cc195031e005c04c416d8812235c0c98195031e073c0e581c9054e0ae410e80ab02da237400b80331fc602720b6c191032a063c0588225114205b41b845718096235c2b888ff0aea23940c9800f003606540ea8c9a8aeb006c0078193032a3b8c0e78c9a8ae3012c46b801b001e064c0ca84470ae223cc1dc8fef006515c602588d7001e46ea2a9c6d90e15153e04888df0a7e23cc23c89010a16024446f804b0a7e23cc2a788e68aa3064c0c8818f193a327a2a7ce931d122fb41b8816d1f7a064c0c88195031e036444c8ddd114114fe02588d7050f003c0c98195003a0ee403ed03b0065012e04888df00da01f4479804b0886111c47f82cb01fb047c075828b050e03f2025c09111be01b46d9846100fa23cc21986f9198e012c472854f0a1a14fa2a7c1df0595012e00a809111be) (q (ReplayFast.packedGroup 6 0x146c11b85111e2d00167c9853f095a04ec06a84150a6a1b2c8e5846107620edc002821907b60f8c23f8573003e2a245238ced205d15ce20a80d5027612b48e584610a6a0ec41db80050d9608641ed83e31d2e11fe00a8013136e27d44e080f7205e279437c81c3198e38b44f8421988c210b424b847f098612f410c8d91002a004c4db89c101ee03b413f89e48433007c0128a4714ca03dc15a8a78800b105406a8535027612b48e590bd07620edc002846106ee2ae44d88aed094240bc00982190df22ba4663838507e2423c57344ad9cb212b2271c01f00322492256cadf0d9629ec00f813b01aa309c29f8b290942105481591ef00a6472c230897513ce002c6c844398a162bf21dac50b132d0c362858a96827704ec8f78005076908d6682832904c5077600a91da827747bc11a830d082a014c36581dd205604ec61f83f113d90ff610189ec870731142fd8c40864b142c556423781aa105429a856b046e159a11ac235061b0c3454e412d918e22fc09688d4861b105429a91cb087213141ed426b984e353459442359cb2307a06ac4150a6a035425683da8433004c79e418f831e00440058952831f270c006891682170054007895881ab0354862818f098a3e5c19240d5a18a0f8c0c784151336017c29a86cb06ee3e4c25f84c507ee0ff426684cb1b9e17c407382e519fa043408580d50be9052600b8d8e827725ec61f8a8113da463c5be40d58c3e33f423083b101aa0edc6c6826900be0e54194813b02920dc41868d5d046a15fc13f8219183e0e0c36c863f178e25ec5be81d51695086610c826b059636644f3801122d629ec71589748707032c1c2426b859609ac1019177088e3082135c9f1088e279a10cc21904d60e0c271820313ce032c69c44e389c626fc4e1802101963aa2271cb61129e25ac5bb4383935a15cc52a426b9182228c46888cf09c6023c135421988661be466383831841063e10c84150a6a13140c74219882a14d407684c3099a0f6a0eec4f506ee47bc0028f4a829335cc0a4821883b7076c0ee83708eb30f04704474b8a8e44244d4474987ce15223a1c4f704fa3a2415082ad06e208346b0832f0b451d06740825c8e5f18242ce41b9849606e2396cb89161e2e9c07b8ac88e4b0424059471f803e1c620f3c70703cd1c76087912c8e33111c2368e7a8e2f111c95144ed89da3712388c4f513dd1bd622386f48c531c440128629002a1c5c510863d0e061b648b0870b14211c463888a1f1ebe1c6400d80210052246c4d78da714220f1402a8a191c2e26f238cc71714421c4450f84470c5200542868a110e321c5c5108711143e111c3148015076e397c1c347198766118473d47118a1a1c4238bc58322ed1c464d98cbb14211c3e06d83e71bed1c261b2836d060214cc19a43cd85060f32383c27b20e51bf602c8fbe8deb10d437c8f491c211bce02f8d0c8dbf13b42758d8a8c5313ec27a89ca85a7163c19f829f85a60a7a313c6270c52162a366c2bb06fa442a1cdc39b07a11b1e0aa8d2e8d8b127c7e446bf80b2413a35ec0150d5718cc31e86eb0d3f1b6478d41898216062234dc3751af51a56171812e8d2701fc6f0467586d219d2348c52d09ea3e52347c1e703911a3616f82e504c51a26028896c8cff38fc13182a106e10cd668285f51ac20cd416d83708cf7043c1b882770546098a33bc2fd0bf6128c95a467584a2204a04fc01f013d19c600680111229199e333865f804a197a333c667145e006c48e46678042007c333466d85d2400a335c66b18ea128c633466b893e12846364669802e44ea333c017126d197e00f80191245194e201838c8ca313a466e84348c9f387417e8f8a8c930a6490f464589622d12321c00d127919062858c5c8a2b14547e145ef852a17ba316c20319fd0d4e1a980b28c570f8c80845b987ce3b2c1c28443076e16e2312c05f06ea34f2030c47916a6047c0304623857e045a30ec4fb0155185e22a8d4089af0da426b455589d21552306cc09010115e61dc857881fb004407e431d80260c72244c00b09110e2e296838a864f0c9c7c043cd88be0f32303c305103d139627d917083d313dc0f4434d869a1392301c3772579180627b91fc8197005406545ff86ee22b21c3c015070d17f61a7866c8a8f13dc2a341d185ba074201dc03b11f500e601c88f28bab174427b859b066a151a0f4c1e90baa14922f7c29917c5178623e85c48bbf14245f145dd8406388a2e7c3eb0b9b127466a45cb8a1a306a2e4c50d0b87142c618457384062a0a2a7c3b901911396272817a892709c453a4471849e149a16cc609075d0b4616c8492853731942358c7280d701ac14d8bef08d6300214dc46d08de2fa205bc297053602da14ecb09052e2bc2143c35107e60c32109c4710d8d06a62e18a6e810302040c8c05f1a7504ce1a88d42810315ec302828709fa166c17385c90a5e15340408207097e41e41aa8190810302042e48133050d051e1b98375079104ce302852f09fa15341b9837506ee0cc420281330d76153c01586050a5e13f42a68007066214e42c185d904261aec1b48235048601147d29023011602cc40990790bb6051c077890b0bfa095c3ac87610d7a1cbc2b9883b0fce205416881b5068e0a72040c37306ea0a1c2e4833109fa18142cd82e70a5e14e42c185d90252172c2a685cd0b9e) (ReplayFast.packedGroup 6 0xe1231dcb2b165a18ec3f485fd109e2c3231dc7e90d7617f44268b0d085a12ec59687b10c760ad41898b390ae6211c41587cf16991ec615a87b1107521463788518909b2c342fe87e9165a2134595884f802a2d6c55c8fbd148e007c76283e7166121363128b2a90970f8c7a145fd8bfa21262848b34908b0894743484380460aea420c3b9057517f658685fd165520fe00b8cf88bfb17f4594481d802e297a3b2c271001a19a22fec6bb0bfa1fa440e80b9166e2cb43b28b30907b09ec13046f5893a006623680191b2119fe1f3918e8bfb1aec3f48375165a17f459391d10b022cca2fecd47057200542f28b330a663a240b6867f0bfa0cd424b86f490772c9c8e88b328d771aec597483787ce409a35dc6bb165120ce00e89328d771aec59687df161a20cc00a83791572009c3558191166120ce8798b2a906309c489d482f804e008c51548298a2609ba411c27b1d79207e00f86aa903309c489e46bb8d761fac59a46bb8d762ca240ac01711f91aee3f48b0d103a2cb400a8b310d760f9c05c8ec7128d1d0e22787428fd71424595470988a23a9a329cd4702da0a8474484a90e120dc2308ce890a5a15ec27a8e9317da11d41b886530c2215320ccc3790331164606d8f8d0b211fa61c78b188f1f11546818fb90ebd1dbe00d8b48871f14341c78b2a8a1f39f43b786a8871f143c3c78b2d0fae13e41c78b368f7b369422f84cb13511e3e2878781826a2cba3a5c3c71cb5064e21183c10325143e594874b0fd21ef43c78b0d165a143c40c8781002a205424e88290fd6207c4114819903a206424e850d167215cc5a6882b84e2111c6754829802a3eb48488409076e47941ea86e70de2331c7b591df14a1209e0ea8320902b005459e8b5f04e2477455f847921f2252c190450f961a10b425d8b2d102a1e045968b37002a158441190e50886151c593850f1571208e3b88b3b23ae2aea2b0c0af1f5a11e42b09202902b0c4c40a849d0f6214342b9884703212056286881d169d1e3e5868b2d102a1e3c24e8b368f1f00543c7882316622ccc22390e490472d745af881f87ce3bc240acb2d085a12ec40a881f0a1a18ea40fc0150f1e06442868b4d088e3bc443c83e3071520761ba81908d3b080c34e8df290370adc23c9091221a066a40cc50d169d205e010859c8f8709a43e18fc4902b0dd4843478f84ca0a0c2a589d905621e3a3f4cb290e962c343f4878080bf017c691457180be15c2213c05f084d204e02f8d5c86ff017c1bf481180be35f2406c05f1a2d202e02f895c9013017c698480780be3712402c05f1449200e02f8f4a8fff017c65e47fd80be3c1a3fdc05f1e091fe602f8d288feb017c6f847f380be362a3aec05f0eb91fc602f8d668fdf017c6b747ed80be36b2004c05f001113ce02f84f28fd700545ac91fb15791fa63de87e9165a179402f8375002a2cc459983e71a1a145422391b715711fa602f852f09ea35743c041c1837a07047b4459d802a330c0dd8e4884f313d42e886050c1a167418382788fcf111c8db47e5850609942f689d88fc3110c1c347df88ee43ba3a5c74b165d145623c851521211d2e3c090f30f791c3e1f380150e96110c3878d9b0bf21f7613489d8895f017c27b84ae8a7f1934880438d871a11d429f47db80be0dcc27f8f4a8fb3017c6db47d780be3b323e9cff721111f3e02f908e8f97073c0fe87c7818e23b434847c587ce3a0a3e1c1fd0d451f0602f8da88d772cbc65d8ab88b2f013c692458180be3a5213cc52f010209e410685970b0215047d582090d751efe2308db28f7b48a459a45e580be17923ddcf2b02211ee622181048f6b04540e7910083cb3c8484d90991d9e079434a44598ba21ed418a81e50f6611642ea47b780be34f23dace730392157c82647b385520dc489c81cc8f63017c27e83751e951ebe2bd907a8643111c00a8271154e0c8239ac20d1ac11b3e0c180b2815b02b478945558a06117c1c984cd1ba5064e02f83730ba2373c0c988ab05ba15522c9c0d303ee0112052c1f520561cd476e8593014a1b3a3d6c36b1a5d1ea622185468f4f110c3d1c2830a8d1c5e1dc8716815f017c05747a19cfa1314354479d87720e1a3cdc4570a8d185e0f090308ac70f0430b40b980be40ac7eb80b90ac602be27b8d5c80c311e47d68061015e2d4a0f8c28503e10f8602f83e08f33017c45e47979ac60dc20f1c0d303c6011221dc47508751e4e14b8295160d1e3614a80628f1332cc0a9478586520c3a1a6c69706991e062868b2a8eff291c2068b2c8efb143462947798a1a15ca3bac003197e09a41ef4773a1be10fa0ccc199211d1dc6609907716610e3e24e83c1071e22ec3b7c3e308860f4c68c8d888cef09c433b476b9cde39cc23084091fb91d9624e849507ce3a641e984610dce3a741d9476388f2045a3b0c5f90a991be617e825a871b115437c838d0786115423a8d030ebf130c7cd46f988aa10f2365c05f095d1a7e63685fb18d114fe25f853e8ca712fc262843a8ae730348ce8b2a8a7f115421d44ad89f212b228dc44d0ca512b62268e3488ff2a44076404b8782012a20ac05f1b9d0e6602f8b1c86373ee423b8443063611021c2c6f10db20f441cc838487b71bc434f4237a14e17820b9c00d02e50866541801712f903564c18b8513ea2a248c88c4a800b14d420a80050762)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46e2394c809185103a628687d701d200541df83930806306c2d0c75d0f2103a63eb80e8837718f431c82690e061b6435086b70375152693c91a081d31ca40748a7b077e0e4c20185490a1a16843fe8a808b43168401289ad15020fa46dc45a194fa2a047648a308a9316841df8393080614342a4875d14f9152653e85490036009449284dd146115261ba85d90a9201cc3db8a828e5303a41df8a7e81d30efc1c9840301d21ca43ae85ca8e5303a42d083bf0726100c39488170a1a09c43ae8c2b05ee30ba394c0210c7a1b64381878b0d6e1a842ce8269037701440ae86710e620bc4221825d1eae06ec1f190b3199d19c63988ee50ed113761e284dd22b2396a074c3bf01d2279c4f580210ce227b4355839913dd19c601085490a1a27a22a4c63d0db21c0c2f2870b13e103a601085a1077e0e4c20185d90ce201cc07441ff985e020461640e981d2308431285ca80e7000c32b863d0e520fac1018549197e01cc138832681d30efc1c984030b4219c401080030cae192c1f48ea9088614340ff81d5017e2d24018806f04d2046407441ff877e0e4c20183e91d52110c79481ff12f625dc299844706ea10544bf41ff877e0e4c20183e91d52110c79485a10eea07fc7628c2a83ff3aa4221863d0db23db41db86f10c6a111c0ff82951c3e04120ffc1ff198609a4435c16101d907fe0e7819f1cb607fc575903d15d119c63c586b7004230744358671186921ae78782f7187221ec138847703fe30ea338c0210ce21df62868c288ce318f436c870310d516861df839308061684449877d0fea19c400884230a1a27e23bec011002a27dc02888090ef9224e1df8393080616843eb8011002a222c285850d14121d7463e48918a1a303229dc61b168a14ec24b8d0e8ca345dc22386508b4314342d045f58ff2302a2d0c5a114f216841df8393080617d46068c111e1e11cc91945f5912216842fa8c0d18260dd42c080210a6630543fc8c0b07ce41f2448c50d0b4213d429788131819223e29780810c0a2236262854c911714cc185861b1dfd168629983bf0726168420145f58a1a222c1df83930806303c27485a18366361c6ca830b05b63bfc1ad861b099f0b2425885f5099e131c2d080e691170efc4458c6106ea1bca445c8b31851221e687902a9107142c498487d826a25d243dcae31ef230e243bc46116a521ce09a8c1a90db0c645a0486788ea2d4a1c9c7090725164e2868c7a8727164c1c9800d12f614341c98593002a307c2118c2a8b2714342c9462b8d5218ac73e48618c3614cc77e8b448b270efc1c98015001a164c4308097812e385a430c5330ff21e6600a8c1a8b2730a44bc842318390e4e286839289db127c82e427984f21e621c9c4ed07262a02276c3bf0726164c4308c2b06ea008460886390d6e13b42c086f30a2a44bc6204861985630d4010863d187e22cc70591628b270e4c29784f5102630aa2a0c11f04ce164c33d43938a820e4c1df8a7f14fa219c2f28a7b1506462c54245418726189453e43938a820efc1c9886110d921c6138876f12e921b603683bf004218d46728003198e3074435c5e50e1630e21c9c02110d613e46148cd308860e4c1f190f690d730a4010863d0de221966168ccb183515061df86250a811dfe60a8f711815150627a8865004218d46728003198e18e43508c290a5e306c3bf8f710af6073c6178ccf03fa15023bfcc1b1ee2031c61783b70efd21a6660904a90cf0f0470b462b888618aa432c52f06e613ca430c021237d217e1f590f690a318f4428485d852a487a09dc13b10b71434615485986ee1fba427c4471e890efe28683be87df160461743bf877e0fbc02c800516550efe28683be909b2e6400989ce877f0efc419483b9382002c4a74833800a2de2276c2570b0213b223fc4f509e510be221842f08fd0ac615883071a0920be01480110c6219340ea83b902e623ac76f47e98a123172313c2690edd0efe28683be89db30446218ef9188110462858c24877f00141df4195803606521dfc3bf002a13b429b841089db0efc00889e8893709c43b74487803624a2208cc1b07f70fec84684f91ad90efe1f083770a6e105420887f9100a1edc276813102e630bc60d83bf13d10fbe1bb8008877f111c3f487030db21cf46ec84351eae3dac313849b07de0fc42438905077d1fa693b802114f91f861bb87b68f23005400889e6882310443c0c0051855104629b88050ff2001407a8a7d08223ea422191cf13d2306c00891e68eff1f8404047638f22370a35dc46b093a43822fec5d71d720b9c1314403965a1dfc58687630d7617f43f48ab9166e100c595882f164e1e042358f3910a61c0c52386b91fd60a4473087bd166520be3f482b50d75100e59b882f093a1d64523801f14be004400689b7128e100c22d8e12905f393c597477f8fae17f23b1c7e90d761f7c2fe8b2d161a2cbc3eb8b37093a1dfc3b18079128d1d8e3b18b2b001a007467c477f8ec62cac833877e8ec7426c15f8fad1e661d8a3f5c4691b211aee59a87eb00da17f62fe8b288c770dd440145fd961a005431d86bb0bfa1fa4417801520ce08bc41d8fd7004e20ca417c84d105e20ee18a8e8910760aa4892484d9e42426c7498bed048a07ac1b8883b003a008c48f483b8c7a442c22184470baa2cca415c0230f63127467c438587ce) (ReplayFast.packedGroup 6 0x39dc3b8825d18250eb6729897482d705ac5ba91eb170a29546ac8ac282d743cc0b58a89150e29ec53c8a3105fa3adc35b80b91c1e24920b5d0ef08c243cc746816106f202e40c883ad09ee02bc399844f092e13040b590530b460a2c1b8822d0392073428e82910ada487c204883f12710eb61d68429130630643b28c4e885310a48c98d591c161dc20b0c32102c110a656e89390eca2ba21d6cc0b12ea1d9461141c5826a071407d839794ca0de40c88cbb15a6207c5e441c5978203ee879816d1fee43bc3a185fd038a0eb407d855f1d7d03ee1d681c901f6144c2ab90a281f703ec2b441c587620714288851f214615640e441c58ada159c0e284e90a49058605c81611f390cf62558732864311d421440819882020461f43178c56302a074c05500bd034624f840280c301844044097812e03a43fd80d08377142c4c040d181d2025c02a805f01d2034428685f481a303a404b83bf01a211cc29181bb003604a460e85cb0bb2202c4f380730c4a30820ddc09701d20efc1cb81bb03aa006c02a832118560ee441789ed067a0f8c18b8f6d04d21b4429f84908643202c4f6801b248906ee04b80e9064214340dd432183aa006c1ba880b064249142c089f08377006c094868b13d2006c0dd876e8d1717641f480730b271c047544397986a0e5c3be452392ea148c28689771016244c1f4850b1d8a260401291e51271148e4d0850d1332148c6f48e090b0211841db8a73134511ce0688473012e25d42c98c0a88e7034404b868b0d4611cc2868760867b075400d815d1ece02140fe80bd067a388a3b0c09701d2006c3b08c0d101649144f2476183aa006c9128d868e53186c84446a38d46143404b80e912ee25cc312880b1b0e25f4489826905060f9c101897f088e366a351c3bf12f11a2e608830b0a161914621462784d2361a2c9c6271b0d0346074809701a2015440485ca822701540ae91b281a303a404b80d100aa202442d40d18a1a1a8c23980e9012e0154004880901a206cc08989e902ba03342a8808503fa0f8c202868b185a047c570847d052a37fc617870f18620b1c2368834822703a41df805d07d2044c38085390b25044e8db8f5315c2118408f81128e03110c22381fe8d4703a404b805510120344448467b88863d8a2c9c2030cf503462868473012e03a402a880901a227a42588e8a81a301544048c2b1b0e0a0c06880551012306c1f48ae10fce30ba239c09701d20efc28680550e51025e074809708e61c24008859306e601b428687ff141d164e00880151406202c2c9447388e613e4365850d01d2025c2398759185511ce28684728d1703343458f828cf7101c10b87f68ce718f436c8cbf0f96330a239c7090cf619cc2398097183e03a404b897b003638241db863d02e63a5c70581fd07c60fa4348880b143d19ee33984730cf6306c3658977239e006c35e467b812e30aa339c0e923ea306c07484730ce647d404b80e918560de43ff83790d9606448e7919702620f6c138863f0d4519ce07491f508e6025c074867b004a19ca33dcc2b07321aac6164673981a0344570462b8c7a1bc41f48ead0a3111ce1df8097185230d40ecd0ef08e6482204bc3bf080603a404b81d90ce61434036800d002218ac3f689188ce7143404b80e90beb005460d880b0f21076604b8011002a0efc074850d03b1025e3eb850d012d150613881c08a57110c7bd40978a82025c1df840301d214cc29585f51836308c8fa88708beb127c2fa8de923ea382423083b721fa29cc2f645f5885a30bc2468271088e3fe427a857b0e020f8c3b0452b8a66127c27b80af183617d42bd80810c0a14aa2facc1b10ca30b43738cc70e46142c2dc8c308bdb006c4bf45c3888607fa2a0c50d012e0efc0748541183a30a41cbc3750b020e5a2a0d1f518510e5e61c882712f10e1e2bf826e84f311a42358afc83b3076463c87ed14190766036880b1401034608f82670cf607dc0688044812f0efc20180e903b20034008801504f2025c28685c284f330743f689ea83b30efc20180e90a8217d40ec8add004a18f438186f1072e127c1bd8f7119961dfc8c48c130a5e02044098443070e30320ecc5f504f207642e18e570fae2b7a0ecc06d03b22b7a13cc49f0bda09e4014838720d21fac2218447070a19cc72b8ae88ce70a0c0408547189117b60d986250bda19cc87a8ae723162ba2339c7031c163dc4623427986f6127c57080250c7a482c38186f118623dc44328279185d17d660785f515c600940d9877d0c4a30dc2f68c39088e481440589ea8bdb152c13284f7015e0c1c2f687e50ce60b22314ce5715bd17d63eb8c1c8a830efc20180e90bea150424f839706f618a46069069070e1c0c1c284430efe02046094629872e127c2f28c151ff20fa440589e48a83150428685c300da206c20845c38fae306a2a0c50d093e170c42f8625103621ec8c584471ff2334c1f4801b12fa150431488b290f7142c626485f893e30bc2238ff919a60fa400d89e90a8225da2e1c54b09ee0adc45985c28a57110c295854c8beb17d4607477584060fc43ba455380360b5c93b8ce50aa517d63be881b24110e5e24f8c0b0fda27941cb8c0d0052217c2fa852f18250e5e2118e7312e610241cb4431984a1fb44f94397803633e21c3c02920d233e438186d908620e5c1c348178a1a)) (q (ReplayFast.packedGroup 6 0xf0a04eccdf080605b46a3809d0542157c24a88230a49194e025865321e630ea333c04b1789194e329804b2491194e02582c901f6194c04b8bc48593012c1648643800a303a164c04b000a29fc1648005009632ec57142c980960b240028b7a8593190c00f800500960dd416482950cea199c72446758eba157a164c64300960b240258005178a007c00283750c721a8435b91210ccf09a41388c3908ae1ccc40880ec8c87012c0028b7b000a100c02586670c864874337c0151839190e04b801f000a012c321863910ba1adc2308f79036e32ba333c005080619bc02590f305fa007c16486390cce3cfa164c0050592005400680b9132519be025864321e6199c90f846121dd199e00282991875190e00280150e12320a320c2710bf60c722afd16f140200445c843c3975a0ed62858b6885932da400a8bdc8377016c004404b80960f2c40482f900b5012e0258cbb1f3d06ae00683b48203142c2d4404b87861ff40dd90f30e12012c1648f1303560d3c0b6404b80961ff41e581bb203e219c87984030abe3a8c22884c3092e039c08c810115a6142c2fecafd002a2b3a080d0f3009619d48778461000205c4080866f0dd61cfc815455f83761ff41e5816d055a0a842af852488eb19042fe438d96ca00444eb41bb8e1206ea162c6431c5106ee87982c508ea0e3405284750836199c208804b0cce003c0dd46678096258c0078bc088eb199c162847521f1199e162838d0b42012a2b1c563002a003c4a845a18b4217d64ba800d16ed168600a800f129d158e5c3800d13090c3673185a0858b01b42b180a5058901de03b85f4858b158c162804b0836199c186800f1105199e491800f14d1158e2b182c50096199c33ac67521d6005418646678172199a33aca53002a29a2333c2c50096158c32fc65f12420054493465f801a003c52b443988720034008890c8873248400589aa858b10e405282c50096197c036850b15fa003c4a0465f858a10e4308c41b15a50b1621c80a500da1844162804b0a163174007898c8c83003c00989148c230b1421c8f9f0096106c4b2800b13a917f64c2800b13ed0b1621c80a5058a012c03681bb001e104228dc913002625d2162c06d0872146c05285fc80ef3fb40ef8f371ebe072c1ab82c51f1219b403b45fd809617f420d8be48bfb003c24a89708a3710e4052851a8beb077c4f08f371e46072a28dc4390096146c2fa8997092a25ba2fac04b0016003c7cf8a088a370a642f7851b0bea17f43fe89488bfb012c24a87fd128917d602585f50836259a2fac013092a244228dc04b001e146c3fe841b1635146e025800f0016106c4eb44398096146c2fa865f0ac6005421c45f59586158c006801515aa02e449e45a99cfe2e622d0ced116c9146e2b185a087870f0c28d45a1809616a42fa864116ee0a541e58c270b4217f22fac5a9009600542fa45fd880617be0b8858585fa16122d4c04b0b5217bc5e88b87001a02e44c245ef802a003c5b180b912a116a602585fd0bde16a43088299184918461e5821f0ffa100c1358171113e47022d4cc25009616a43fe86108b530a6402580010796100c189818704d605c475b88c30d623fdc75c8d57119223142d481068c2302e406545ef80960f2c1ba82c70bde2d9400889d70fde100c189818704d618422fec5fd009518460b888c28bfb00541e5821f16c22e145c189a70532100c0b891eb0b0b128c8e042c984fe3c4c65d8263069e0b241b5868d062212446a4439788120e5a0e9c0ed029f06bc0a781b082c30a146ba404ba1e617f40e981610b0a0dd43e7804b004230943558c4883a7074c308465f8a162b3a0e9c1d30ff20f042ab83b08c23058420880210d56142c1ba8191189117f655281608beb142c5c145918bf61d222c2c50b02c115b612581c8835706ac13f8f131caa0cac188455f9012208c02d452586e2089c34744d589aa06c21cbc4a31bc60bf437686b50ea643321a1c7ef08050c866e581ac82c3058420d83210c3a0582190c397064201b45e8432182c2106c0b084fb0d9605841a18321014a01b47338a68864314941a1863d0de2157c4968d8d06420f042048b1b1bc62f922afc06d15a915661f38e74868705841a18559002e29922acc0a512c50d0e31e86f10a4a05841a18bcf15a62c646c684091bc50d0e5698d8d1b8210241a189d28a4b14942b18bc08a4b14941f38161014a197c76245258a4a2f2229fc3e923fd14960b080a521e61492052c375014a0022292c0ef09f6199c5328963179a0a6472482692066274c1f48e0103fa06c20b0c70902c1145e28b86ca813b43bc0b684610139148e27e84f28a27004c87d451189fa223a274c4f70ec50cd616e87968483090419a44d7848a19d2255c051148111ce1b384d688b3004c8f3444f8002457210fc79122b5064e22c8192831f0fdc10f40cb8196063a0cdc479033505de1228694812f067404b40f389be03cc0bb8712887713dc2c243df80260f7a214c4fb23f90eb617e874d1bc505862b18160838b128c67c4161997605820b5c5fb0b2105860e2816114ca43cc0e2816102d60de45698bcd16c22f0400f82991c9209c45e587cf0d562f220b5c1c5177e058603683cb02c2100c0b0816b08ea33f420490f917da18440c58cf30522114421d849707aa1bc421483ad14f510a61ea86ed0d6a) (ReplayFast.packedGroup 6 0xf148e883750b023ef42ab85e50cd727c454285ef87d213722f2c3750b02155c7de85dd8216474400a83cb06ea2a14068c7ef01a220722abc10b23a20f2c12b804112fd137600a8f00878b042c1e5825700820f144ba800d1f7a309c53d83f5893a20721e2c3c507ea1d947de8a7a87eb179461143c58796095c020897487671edc61042998af63f120c9c4c30295042e0258b7d0096042c5e38193187e012c1e58257008225ec025837509361f3c620419380960f2c0858bc7012e095c020897b03aa0a641d9875d13da0fac34e850b0706064c62143b380960f2c12b804112f6307c1f383b313da293c2ee43b38096307c1f383cb04ae01044bd800d00361dbc33d8ea8821706cc036810a87631d94620410b8796095c085429980962df402583cb04ae01042018299178e25ec24d8097003600346208c450c7a18d425182fd0eae1ad42f38cdb0df217e43ee8c42853301b41e5825703660ec2085c04b03a60ec414c8bc7078a012c4bd810b002e012c1ba8ec507d21fbc4f643b183a60a64025810b08062f1c4bd83b113da0ecc1e2cfbd15010ece1f48f008763012c5be805d0762202c54043b180960dd420080170eca394c3aa86331c161a0461f87b7188a128c17e85e70e4204da14cc04b183d074e0e98c0f03bf02940e981df053243e4815846108123f745ba809718310a660258c1083bf074c05c8bbe83a70294030c42300822dec0208061165a074c0ef829906ea00543f98a7f004218f438186d90a1630ec3858c39078a40ac057855720fd0a660208c1c83bf012c61a41dd853211b400f86350f7239ea0e9c041178a01040308b2d06ea1fbc7fd4041884601020d4c28d03a50106052804080ef004c428404180ee0ec40ef81a9008220241ba87ef00aa077454480431359077610f802b00420ecc31a80030c7a3394663850b0b3a3b148d0870b04d20fa422189f10a8e27ca03bc0a500960ec41ba81df0fde077402089ed078a40ac1f4840907a2142c3758c4323ea424403b86328353029402083b100c206a41fa809723ea29521fac02106ea1fbc04b802b0767087c4e08a6d0c7a0fa42048e44876302941d881df0082012c1ba87ef0fe6307c613821f14f61274010919521f10ec60208097014a2dda086c3750fe6012c1e284dd1d69010608680b900820dd41d987ef07620fd44e945b38de62f3a1fac3750de6010c5e743b380c22c621d8c04b178d077e03081a9814a100a086c0b91781010e24e83e90d163b6474c40418082018405c8043021a2f041ba87ef1dea3a6c2239198821b0dd43f78711021a0fa474d844722ed043627a8be08087100c58d85050a022c8c7708b208083018402080430dbe012c5974043814a012c1ba84030fde043452e8b9316d627240ee83e91d8a007c56580432121043602583750fde04345ef8a6f13b600541f48ec5003e2b648488fad076e10241fa410d86ea1fbc0d4810d00873c8415f80431fcd06a61ba87ef2122043602580670022307c1f48ec500ef2a0400f8ae480cf012c4f6404186ea019c03087f30096010458f4067878a0dd41d8840900ee1fbc052806680ef0ecc030804b08062c7c0ef8f5900ee04340e5406780962aac27b84f503510186211806700c2303a1f2c2910f7d0ed671b825a80cf01841da83e50b66142c2f780a500c204a402580670e5917be0528bac8b670ed403085b287cb0ed403080b907c90ed603083b50bde025c3358c3d219203dc5718c390a16158461d466b80c230722f7c06101722f122d9c0a517210f960528b68876b108c025806118ce31fc05c8bf3076a02945d343b58096005404b8ca90a16329c90e806716050186211806083532dac5ff8bfd13b609c4101874f002235420bac04f097e130c8d940a180263fca030d1f5014a012c0d4806102ea19ac05c907500962e2c5ea8a8f002a0f92049c01505fa03dc24f83951c2e38741db86870d7218f40508139012609720bac061035202e483a817500962df20bac01502ea0c9425182fd0b663eb4848847908120edc73b83d5076a1bb434186b50ea604dc66b87210bcd16ce17e8015009616cc53791d7147116ce25180150096356456c83e58042221a192c04b188905d6025817507ca0c9453743e585fa128c00a804b205610241ea8cf90dda008435a875324b6300214ed227053a2b620bac04b1806142c65a4093852205bc00a817501263f747f88e7508c216cc22283e5022e23841094061835202e483a81290096321c5498c5717be142c642839300c22bea1c9c2950bdd06a683a869500960dd487c902b0f6e118423c840901721a3c0d48b8b14ba2ec45658b6b07ce05c400f82951a3e0f420d4c04b0d1e04a41c9801517fa2b648e481a88d2b41d4025869501722eca34ac04b072602e45e345878026161a0f1c32303c60dc2347cbdf012e2e4a025ccbb0095114600a8013137d012e02584510ebe3a8a2d3c5a70bd1059e0b381508d1b001460e468b80260ed2025d1f5009519d6009862a8ccf004c45341ed83da06b2329cc4f1cc22e121e1c5190dda1bc434186b5257d0ed61f48ccd0a31076627d8812813b19b4093404b800a027402581d8813b027420d8666813b01b4002809c85932e6c00989d081f70f8410f409d8592012c3298a5b013a43cc5d6409d813a03ec1da409d972232ec564809d21e6))) (q (q (ReplayFast.packedGroup 6 0x304461589ed186a0bf42c280110946097446986b70d660d2c51d8751044617a41a686ac8457304461a82fd0946211a0d0cb7d01f33ef407c8093256209e415a822f1fd63834779840305660ab40d0832f074a30cc5708c29186208ac4f443a5802a0e9425090e70e850e9600a8c3d1cae2bb2197c04f0aea135c1b8827b09490686241840309762c445bc832f0a121ffc0d08ace865f0dec1978509159e213472b432f8abe439c564427981264ac425d80f91fd60c4c14882790cb615cc42387ff185230344f4825d0e8a146213cc0f9065e4ac404984031fd60a4413c843120ce128400a90e715ba0bf412e86b7074a2b8a218c015086214241d286b70d86305a218cc0f0e9230ea13cc0f9065e4ac4049840324fa419c61e827901ee2bb213cc0151cae2b720bdc01d0c7103e67de80f9056a024c95884bb02f6100c7f582b3090610c459f8c1b05660ad413c887f0b2e0acc26f8555002218a22aac5091411137e2af90e715f110c67f582b3056a1fb426f84a1086230c457089e900220064295c07912ed10c6295850908621d34575452b8942142450e852b160d137e26f8c328a57004487344df8ada1424514874d16150686235887e82f703e415a8f0281f33ef42aa80930a564ac425d808b03660c4c358822f1fd638342018291039e03e46068c0f13ca004472b8add21364a9207cc4a105fa09743a391c111a61adc35784df0696088c3428ce70d321ab409b901d0d2e191c242817b089611ac07c81a11a0227a22aac0930a564ac43588c2718662cdc61e8c1913ea127c0088e5715da3fac833829118a211a46c8843719c20074381808d0d72155432946b1862612ec02787ed001209ac59f88468adb1424658452b9f7a0cbe0498f032512419c3e484030ebe2de2115c46d03cd08960658b91158a254c5cc86f51735079e1f48e98827f14246124093812604fc7f58e0d055a079a0e3c05502ba181c0b6870705420dc4112856d09a104fe0498feb055a38340e382b5066a09ec0af852a819f1ac45c540939f7a459c0678c112562033c02a805f027e024c1178feb1c1a3a7c14881cf045605746978269183e12547b4422b983e27b461a8c2b12f60fa476f409382fa024c1178bed1d3e1dc425f88450d123f347b3413f96fa033e7de9167027e033c83387b90f95033e09f805500be033c6068563045e1dc40b7906712763fac1488add08d6484209fc7bf045e3a7c422879102fa024c115868906e212fc1958f66819f459c19780cf027e419c3dc413f892e015402f9067045e3fac70687710522073c0b7813f0a5609a412c86b70d5e1a6436f87e51696306a3f2cb8f12aa383c56346df81961b7c7b48ac28a5708bc74f8d2e819f0cbc24b80550f7e057423d852b097e021411780cf0f2114ae0be822b19a21a2414882f1061e0ca412e87310a561ada3dfc22f0f071e0c0be8770865f015402f80930f96032c3df87e516f208bc7f58e0d1d3e0a440e78f6904d209c4617928900aa21144ec8371065e0cec0a847e581261f2c3df87e500aa4a2402f80930f96032c422831506e2057c0a882f106520cbc4ec8feb1c1a0a440e7825d1ed21adc138893f0c711f9602a805f01261f2c06581ab1fd60a44760825d05e205440af87dd9d120aa23e5c15d0ed23aec3cb47bf812608bc3c147b9897a027453847b5897e02123cbc30f06521eb23c8c1cd1d3e38ec81683590d111e0e0e68e3b06b21dc23bfc4bd0ec51dc602a80b30f0607223b1d289108a0c542ea83708ec31fb44f447019d121c021d2c6ef19ce18e41d28de28ebf2e145ba8feb20ce0a448658ac28e9b004472b474988d21d1a3a1c50915d51cfe2848ca6812705f402a80931b251c4e15a827d8e2609f239ac509160d1cb606680448e43007401389428e270ab41508701a05a1cd236fc02708d62922049c14d065a024a358c10b174d1a8e00d8a5e8137005c04d4695a5822e6a348c3790bc91a3e8528cf88d0f12d43b941498772052233dcbaf176e1d3c4e84623801633e2307c63d01231b8437886d9012117be3ff80ca8bcb015c00445dd88ee426c79586228aaf08341314449857e1ed4790441f86ee14c484143c58522112204dc00b013506ae00e8027126904b63ff89c4817b02f404240939d760c3a020c06d0126042c285812d002a010400d8e1b0a16006c00a809702e63b140fe83e307ce1a4465c40418796095c0208980825b024c285809702160f2c12b80410356265c64680d18036386a049c0d10796095c0208093061a04b408583cb04ae01044b183c510162f3c02189d2878b299426e881d078a0fa424e89e2878b0f2c0258375103a1fbc5b8412d81a20f2c12b804101260c340968bcd02160dd42c08e09076e107c5e54219888e48f2096ca65025a042c1e58375002e137440e863d07d2127c38186d908061c2c3f7858113bd04b61e582570082258a068cbc10127155c08583c51f7a024c0688015025a1274021881d135904b64fa85ef151103467de809300ba3ef4744810b23a200541e582570082012c1ba85dd01a2127440e87ef08060c4c25d80f71c3a385c17e8a5f14621a1c1db81371d262fb409c80d702aa1c841b8816f0432183c09640d187960dd40688a888127042c1e582570082024c4c180431225024e08583cb04ae01041ba8983124a024c1a145578216) (ReplayFast.packedGroup 6 0xc0c29244b984e232fa226c44d1f5110c605f8c988767005400889fe865f042c55042a787d20f9c4e5407380e63034039806d16ea302c53c8015000a303c0e98973002e0a9c4a68dab18250a9e0e98973002e2dd46058015009630448dd8c1484230f8c10841dd802a00344c8407380e62de452a804b16fa07745bb883316f601844a78495002e18f438186d90e162e044a68dab16fd0776039806d16f101ce039806d00e6077415387d9185d0a9e4bb876514f9077603c80738e1201cc0ee8375054e0c5c19787ef07c2100c1d98a7b12ea17d49238c1c87670dd41f087ef0806474407b858108610cbe4f389ad122647444f8894d13de0cbc00289ea865f0f9c26e42a781f20f844f641dd8e1201cc60d8a7d185627a40ee82a6864712e40ac42a792ee0a9c57080f71656005472586a10d6e42ec19742a7802e00541f08c291c961d94319863d0d421adc375870306462cac8908269092219c409082f1054e38e2191ccd31996170a0eec7091856005453e81e315c203dc00f91c703ba2cac31e86a10d6e30c4381912104d219c417883af054f0974148909c83c70f84614811f03c630bc0af828b85163eba0f1c11f0b06111c0f18dd91ee210d42308b2b092e36cc2488769054e28da0f1c271002a45e20afc11f23c6078a039c7090022057c1ba832300e629ec4ba80170eca18cc61183b30cb20f6411d8c1c80e7001400885d901f247442b680f709c6164c4a6858514fe01cc54145858022000c31e86390d32468435b8443224209a42f7858512f117be2a380408b27017461c866b12fd15b6218894d0ada2d6c020897914fe16168c88c368adb2b8c51889390cfe2b9a218cc3915d22d6c020432382be0c5e00281d282bf1c2460d8a7d1856057c4bb8317185208ec3b28c2e862f004400b86330cb20fa41ec859282bf1c246158c1b02be0ddc4068b2b01ee2b8418b8c2f023e004402e91e306461edc616813107e214941b6828b200203940e7815522da412a18bc11f002201742c1827110da40040e78b4b1ed21a841488ce71e8236ca0afca7d002230a41f4815f15c2007c117859282bf30a41f4801100ba047c5f691e30a4a0db480081cf109e30bc14580e501d6057c22186c5080501be22180ed01d6055408c806f06fa00ca115c3e900960c6c315801f15c106ae115805506f206ac3ff89e4835701540d187df04562b7401392b1181e06ac0088317002238340e787db10d2304a115c1a300aa08ac218422f80221dd2115c379045e08ac7064431845e3f5c2c28055034606ac1bc84310c0a1ffc02a87df25623fac1488e0d039e0de42f785f1004e08bc304877102de0154013856d07464842304cec30805181602a8379086217bc0d181ab1c1a073c7f5829125623da41388c3908ae1d8a2f8cf6904d209c43cd8ae88b0b08bc7eb8055034606ac3ef872125620de461e878f0ffe1614613862b13e9161600a8011141515b63479210835708bc7eb81a300aa0de421885ef16ee06ac1f7c19116fd06ae83381ab07de1aac02a443183461e3c02a43efa5622dea0d1c0550096068c60692a5034708bc7eb8055034638340e78feb052210c402583790ada2de47b4827107dd10c61178fd700aa068c3658e0d039e3fac1488533086215b49498f6904e20de4759841522ee25fc611801d0d5515b602a86cb06f213e42f741a3834601540258c0d254a068e02a804b0ada30cc70681cf1fd608bc2c2843107960de43e98fd7185a25dc00687ff026227a43c181a307d6100c90086a08adb38340e78feb052208bc2c28431079601541bc87d30ada100c3ff927d05fa097435785090d32312482589f28b2f0de420a458580aa012c781456d845e3f5c3c180550aab0de43ff44df82fa052a252d2a1185110c69588c3b0a1201540258c28866b114c60e40559f7a0152139cc7f0216315a129c3b701ad059e2588e3902cd088e00a825281270044006891880ab024c02a8feb055a0ae481c8e0d021e0cd202ac055182238340e78feb052201540498b7d1856123c3eb8c1f044600546748c4084a700344ca4055812601541298431254a3032129c0552562024c6068c0f18262dd41298c150fae302c00a83e7230e142456e9067182d094e95282238a6638347f5822f251209bc30d82730efe18242f841d1839e3c8202ac093044601547f58e0d0522073c0e88b79185e09c47b4801500221d8460d405584464ac402a809308063fac1488c291c1a073c1178e9f16f230b4129848d1836160c00a80f721c63da4570844304d22fb48cb85a3108a1b8a129cfeb05221fb43ec813113d23d446174055812608bc7068e9f00aa09bc1298e390c8910c61178728875f0c0c71c82a914590746297860d09fa18140e88e2484f3182c1d742518a1232b2111c2792562024c1178e0d0446419c137822b0a3a1a6c7e14223845e015420192a11fae14241d2898080ab08bc1118fd7045e3a7c02a8e0d0166094471c814b02ba1dc21d2c00d003a43f41a6c3a3155105ee006817a865f0574248866d1a5d088e117822284f3024c706822f0a122e0c833826f0c36147423e85bc845714cc4148f46844705f471e41a1862a0dc2049cfbd012503e6608810b1869024e0d0809301f24ac42018223056a123c615422389760c4c11187ff04563112111cfeb052208bc04581b3188a)) (q (ReplayFast.packedGroup 6 0x249400e8635000633943a98cc702162a140c78a8103a2114c53d41d18772368c0cc8a82831f29fc87e917f093e11842348a31150e0afc68585c5151218546f2417b865e00e406a817b124a2a1400e827103a229ec0c78517135a18b41cc8a8283a3249400e844d031d05ee5408925150a09c40bd8a7b01ee1c5c53a8a3103a22a1a0bdc01d02f6063e1008a8882f709c400e853702f62a0c31683fb135905ee1bb84ff1d21035601c80d5080605ec0c780230c7a1b6437881dd095e078c03089830772368c0cc8c4a83c7008c31e84af21da1adc36c839512f230f43ce86f9088609a42a384a483bb008c31e86f1095e0cd40308453184d063e0bd803901aa008c20186350d0643b435b863d0de21c0c0ee81e3031e30d461e80f702722b8a0f1c40303ba160c011863d0db2078c276897b07721e746d18081888602020f1c403186a142407b8c3b15c6186c15f920e83bb43b435b80230c7a1bc40ee81e3031f01840c741e3986a30f417e86f904d210ba0eec0230c7a1bc40ee840d0fb2441c60f41dd8fb230720bdc03901aa100c0bd80230c7a077440c8c3912fe103404841dd804618f437888191872308c03087d7189d01ce0118c39188201cc4bf417b807203540bd8402831f13b4622417ba1da1adc3509129187213b4620414389ee078a06ac0d5013a050c0bd8946828700e406a818f013a050c011863d0db21e742218fa9077243b435b86a12252313c17e825d0522072c1f081cf078a27c20c7c039013a43b435b86a1031e44a46114143813a050a06ac0d5165e00e40ee80d51652251c1bb8273157214d42848b351e4210540e78493166509ce1dc802308d63b7c8738a9b07c6125c374422b888e1e720afc93901ee25d206ac03903ba08ac06a83770762307c29a83e113da46442918c3e81ab0ddc0af80d50a6213f47a340d5804618d434190ed0d6e18f4381827307c204e41da823b01a90ed611d8c2684e744f4134827301ee3b7c57383e107e226c2139cadf0a1242dc3d48c2482bf008c31a868321da1adc31e8703076a14e413981390eca45dc0af43b587c21d941a0cc23188e46444f842738eca308c07b8ae8845725ec01c90ed0d6e1a84011863d0e06077431a868312ea03dc49c8139130644a411d897e83c714d427941dd8a6a3aca0bdc7651665057e4028c4e8287008c89d827112fd042e0bd915480e710344204061881a378a01cc03916f2018401c8b7480c30c5c03983750fde00e4002840300da2dec03080cf929e003c5bb4073862e012c01c8073000a033c4a78a550216002c4e0410b87ea2dea039c03900e62e12049c81d129d01860858e1d14aa394c4a7403980c200e4606406f8d061ad40a1403980c229f403082730072024c614806f134e15844d389e902be09c485c81e30de21b641f485191e323d5a0afc37903ba30bc3998457036e08ac4088dd3090101be01c8379012601cc0308273185201bc50a85730806016c1a084a31ab22b843ef811f02be30c40b4828b1f5e374c6178269088642e41da87570b4d077661784531835024e01c837900c207741ec87ef01250f66030803904e630a420080170006195c0ee83d9185a06642968c2f04e232fc8e781fd0af648dc27143d986f201841ec87ef13d11006030897683bb01cc0308273007230cc61485730806102c0ee84530801102e2518d5912ee392c35b875504ba17a42d88c310bba2b821a2c74f0cba0f620bcc05102ba05e43b484bf1f4105e675d830f06560db4255403980c230ac030803900de05e41a0c01503c701e460d417980c209cc6148079183605e44f481e308622b820bcc49d0a32199c37884430c7a42e400f82691dde2b8201cc061185601bc0308273185200e40068976807325dc00b863d0e06362424e86f107a636442428cf9081e102c7258755007223d4364875b0e0a0d0472586b70d421d9489081790896035c6cf4341893a178c2f383450b5e0d022b0c079076510c600f91c7242e18f435086b708061c0c890815d20b23622139c3e104e510be31986810942430c2178d9086330c64255821515161eb218cc36f063234ba200c977102a30ba139c273065f13dc1bf427380c209cc03c83b322660a440f58c2f183609c46ff90b903fa04c436c87c684e701844f4806107960ddc4bb8273183646449438c2d0eca148c617427386ee1d9461785350a4630b48c783e31b49027629a859680df01840398c3280c3018453c8061009601bc00281d312e6303c608800d07e901be030807318310186039806f000a0184139832f23a22a2453f8a851d12010402185610ba20c544d6809d05161eca197c273151229ec3b58a7e84e7012c197414399ca04e2037c073000a09cc00a8143002e01bc08580410eca100431e86a10d6e4684890844304d2151c1fa8c4e80df012c07c8c3d086201bc4f54431802e00541ba87ef080603dc72984010c6a2b8c38186b70d0604e2037c017002a02fc200863d0c66000c35086b723421964325912104d201ba09cc2fd094240bc09c825c82870054030843112f2042c020849d16b6050c52f456d88c21d1a218c061130509ce002806100da012c039827312ea003461383f518390f1600b843082730f1409c405f80b2017a0d0c227034114be06982430aa1138e31c8cc30e76073c2c685c7133d09e6297827889bb) (q (ReplayFast.packedGroup 6 0x32220bcc02321da1a841f086311aae203411181cf0392089c0bc4223a096279a0bcc1cb20020a4408c811f15be418c59440db81b6020401c8c1102f2302c011863d0de208ac1118c68845718f41c28c0e82f3302c1f08c130046000c4f2820322ca0fc413483de81b700e404080db02f230d4011863d0de23a0c60f83e7187d05e601190ed0c7a1bc40bc910b088606e4111c40d0d9a3a0a0dcc6a10d6e448413491290a1230e42a38c3a82f3008c87686b70d4244a460e840d19f21274611822b184d036e06d853506ee00e487686a10d6e44a420a8c4081b7036c07ec37700b2285206dc039006614d41bb8023010243b431e86330d421adc32c9129224209a406d910b07c2110c07680eb02aa047c07e80f7136e144c59840fd9362144c57340db882a308a040c079006501863e78c3880670184019808108721fd432f408180c2036c01987fd0101036e01c80db006600540068061044603f44c9840d019614244cb81790196014430d827317da0afc790909d0b7e12ac1758167037109ce065815d00a20b142358fd503c7125c0ac40fd90b2032a06dc03301020dcc3f78060810300340088912806700cc53c80db0f8200cc60880390066020407e8973081a0ee44214081807203f420680db0102008c019806118ae078c3d88c5e83c700e42848c5d0c3609e42bd8191211234d40a381be81fb00cc60780db06ee064206dc0810072008c019806101fa103417b80db03c6183c62c41e380720184019808101fa0bdc06d81dd0632078c13987e883c70de42ec81e2863301840408033007203f417b80db03ba10341a289f70fd236f40ae831881b726144c483e71d061b9c663872301b6110c794898f0a1226342dc898b0b22080c4d3891485ef103401182f7066a31644208c6e866b077460542f7930a26244c383e70a123a0c4c686e7198e1c8c06d85b9088e262a07ec033181e0cbc019806101fa023460740fd80720184019808112e60bdc19a8c6b18aa31a4633869f088e03f40bc89fa866b14d46058c11182614241dc802318320cd41a08c15088e3dac2fd86d10daa193438d858b05a200dc0e78f21182d0d0602c80231a222bd219ace0718290bde607803900460ddc4cd899d08120f8c60583b91eda1b4436e83ab0a120bdc2358c1085ef2b742138c168533118436d41a7881a20aa048c57b0a5a3f12040c039010200cc03087db081a25cc3fa8c13068a2792040c033034e303a019c091010200cc030803905320cd417b8509033209cc5434335924a29ec54082bb803a0ee415d8edf074622da14cc0330a0621540488081006600e43ec8925003a142414c87bd15590a6628480f30f7a2ada139c4f708ae09ca048c08100660cbc53f4081806600e40408091081a008c44f8cf884e717442cd85d50f99020601c8023006602440018cc7010209cc4bd8509188644ec134854708861ef43ce8c1e84e7008c31986eb0c7a10342848cf907a212743668c510f7a309a040c0230006331c2c1822b12f61f6460f81dd01021e72115c0230c661bac31c86b70c7a10342848cf907a2125c36687d9184a186c5a285d103af47842df410b89a62b7a048c039004600cc0488979072a000c66384a5227609a42a3844308be1e7460e4091865e00ca039c5330ba2186c16c87dd0b7d00ce04880730066018401c8a7f021629fc28481d70a1209c41bc8925003a2a245438dbd03222a0c8b289ad045612b453d422b82d6110c0ae8f9a83af12dc7948a87005f131c017410b86f224bc00e8191155e1aac09a8a94812300e440c8039021601cc20680230c7a25fc0488c23081a008c67c84971a05042e01c8819006630e2079c63519ca127479c83a319f101ce01c8073150a042c492407381e600e40198023106201cc61140f381e6206401c40f3807200cc3eb80231872103462087b1189d00ce030808d0065026e02c8686811b016429a86868067069c01c803303662a044928a8501e629ea019c03900c2069c0198859011a026c0d980f304e2008c4f691910ce630fa079c3b904e208ac2238e070e2e29cc36c86d508c61ae438d8cd705a6398204dc59512f50236046809b0a6209ca04dc02304e2279c1398cff03fa13d414c408d84e2008c8b289e6806700e403081a710b201644bf8129011a308c623853113e20ee401180bf078a000c31e8edf03ae192c37083e300660f74204848901360eac1a580f2811b14e41a08023011909ce138866912f9069e02f8060811b000c34c897f04e2069c101891280c30234030800d12e50806253877283bb10341dc855883a30ee40c74061811a2c9c0468a79011a00e40e881dd0046303c2068201181625cc1dc82bb1822434c25786f100c23062100d0d30de201843ec8c1883c7160462f41dd83a200e4011808d181e25cc60a840d03ba302c1dc818f1822434c04841dd811a074401c81dd1822303c86986f100c213e43658c1883bb13b460741d1811a07442c183770a6a46247a341d1811a25cc01c817b1816008c60a83b9031e304486986d90f3a110c54e418f9cbe3daa06ad0d31495023606a800d031e0234492418f81aa00344a3408d81aa00e40c7800d002200542fa8913011a140c22f8e34811b25e4206887d12fe25e44bd91070fae1bb40468f90831f00542fa817b8a6a1fe206ac0d5148e035401c817b14fe) (ReplayFast.packedGroup 6 0x1f5c07e40739d1201cc1b840fd8a1230ec0d38c5081b700cc04dc5351ce100e601c809b18360034295409b807201b405c85f48103351c087816d00b30a842924039807229f401c806d14f500e602c8c2b0072017e15a80328073016401c8c1b0066017c159816d0065017e02f8079186630c46148ae10dea25da02fcc3315c2020402f8b2a8103128400f920b1861016602c806d183d0166036803900b21a3424e80b9103a25d2039c2ff107901660368c26807300cc6a3816d05421c72019c03316ea00cc52a80db007200cc040807300b2026c5bb849506f22e145bd821f081a1fbc0f4840281b700cc04d8059010200e45bb802316f618f41bc86f10f8a0fba04dc53500b2026c04080fb007200cc02c807301b6177458690ed0d6e47ac011825d04b62b0c1488269062a05c489986c719ed036e019808116ee2c340198073007243b48f586b704ba0a440e681cb2266073c06d87bb023205244a740dba3d6036c568922f1779036e5c19231158501660198b7d006601cc06d815700b2125401c92931f322dec5c2915710a5036e02c808101f501660ab8033007201645be817916f5016601c803302ae01cc0408b7d0a6a0ddc01180db2526105407e80590a6a0ddc20a8ac305963e64827892b129e195420483b90532112207ec0230c7a43b431a87030d6e1a0c2ca8b15159a04e45dd40db81fa03dc5864073807200cc03984a9252600be017843e80e700cc5be80390066020406d853302ae041424a801322663f5c744822d034206e430d810b00e63e6415483af0bee17cc24b833b031a052c028855f139a0a9c68e41b9807200cc94941a1807200cc20180f725263e64561410582ae00e4019808101b614cc0dc8403039244cc7eb8e89045a068430d8f9905520ebc08285f3092e0cec0c6814b000e13cc2ca90e722f50726011817912ae0e041dc863d00e61b647b58baa8373055c01c80330102036c01180f70c7a1c0c0d0861b039206e47cc8179159107262e892030b7e118415f8739159106e6011817912ae07445d541a182f20e020abc03301022dda085c61b0af6422413c8d350341036e5bb87e10476008c1f089c1059648145bf408180f204d40198b7d0fae020402e8373007200cc06d87ef08062c448f5810b081a441c37686830d6a04dc12e825b059e2e1408e82748217036c0198b7a81b735c4040c033107600cc04080db0216272401c8023006618cc37581c90fb62ec2085c039081a008c01987db0c661bac1e587b10cf5036e01c80810066008c31986eb06f60dcc4e081c91ec21bca040c0330fae2dec0198b7d007200cc87683f90eaa14d45c28b7f1d562e04040880d161902068f584a1229500ce01980db0102005453d403381b600540198081181500ce01c803301b6055c08580810cde103400a81b9134e100c3848c2703d33b6c1d641b981b6020410f410b82ae036c00a80330072042c0408c1f002a19bc613885308d604fc7cc8ade821700e401980db02ae0204337821f002a07a460f8015021606e4201410b881a38542a28461021507a600a813e837344cc18a8f99042238bc344415781b600cc1f08079043d036e06d8a7902ae06e406d8081006600e40f58a7b0446269c53f81e9135a009c315422388060de40c88a7f151207a45418c0507ce1bc48ff41eb83720de40f5853108fd07ae06d81b902ae02341f08a4715122a0c4d6832f05fa16dc5424157806606e411182270d963b540ab837901b600e40c88a7f150607ac51842278d961bf42598fd90b7644ca111c0db226a00e20f5c0270d7906e60f580db006600e41118a8101fa44d42d28a7f15121aec0dc422383d600cc0ab80db00722a0429991331d1244d430d8f99075e0aa42fb82d9092e16548738a3c84230c2426e41eb81b629e40ab80db006600e454081eb04220cbc542421184e2111c85c91230e061b6431c839f1bb107ae20180f703d314240dcca311f322a1a0abc0db010229ea082c3031689036e019810501b600e40118081181618f436c852d03d644cc7eb84f50af6031c4cf87c706ae0edc1708e9704120842082c0db0f82055c06d8081006600e4111802321da18f435086b70db244a408281b903d644cc7eb80c7133e1f1c1708357076e082405089ec837332940dc873e820b04140bcc40d02f104160f481b9004618f436c90ed0d421adc89481e90c6a14b40f5913309ea15ec7448f990f8e0a441548b05067211ac446810483d343b489182690d421adc89480230c7a1b64296825109fa07ac8998fd70af63a243e3835703d20dc419c888d0b45088e87686a10d6e44a42848c25184606e60f587ae82f3008c31e86cd2051055e06d80390a7243b435086b7225245dc1bf40db82f2036c01c8023010206e41118c69081a391c67c8157092e27f44d38403088211842848e0318ee17745794223804618f43788c0b0f8a303a0dccc1318160f84011822f13c905e606d8039010205e40dc802321da1a8435b9129186e103467c84970e66311a0dcc223004643b431e86a10d6e1bc489487c51872115c0dc4223804643b435086b7225230742068cf9092e1ccc61141c9881a1d3a0bcc03901b605e487686a10d6e14d48948597188d05e601c80330102036c0bc802321da1a8435b853522520f84117859713e105e60bc90ed0d421adc29a91290b2e))))) (q (q (q (ReplayFast.packedGroup 6 0xac45f883711036186c24f85330afe3bfc1378d0905e208742048aa919ea38a2049c30b1dfd023624e850e810301645bc805f011a01b40108081013e1274049409f97762e6c4e882c907d241f2040c05f011a01b42858b8501022e645dc844724823fc486c85a881030f2c04081d3019e027a040c3750796206c5f88191010241d41a14081813e0f2c077808101f60574201918b16ed03ee0408d2f04d20b2c82340ef972a003c4ad409f893a008452f409385962ddc33389c0811b2dec02c8832810349cc5cb405f80962de402cc033253900e6259802e806700cc02c82b50071016602c801916fa017c00c807280bf006402f929280f32b2c0258ac680e7012c5bc405980660ad400c8a5500322e0c284842d00f200640198081011a01cc0778059171e0dd40048051082e089202cc07300b212540498b9d12aa1bd45d24093892a007c0778719012605245d5409381de4944744871317750166039846d01262e745d281e700b22712049c0ef085a105a039c09300e62b12049c093092a01cc563893515920fd45684093885a027a046c42d003202345bb809301f61252049c019085a01e40408b1101fa2dec0498b7881fb0064216808d01f700cc04fd1330566105c563408d803201e42018081162203bc00f846d02e210dc37d86611aae041c1488b79039a0874081809e810300e400c803301020ae45618b77092a2de4459871f09c901e62848019106500e601c8019170500e603680190a122de200cc033056a00e400c804b226d00e601982b50072006404680790046012c1bc8509094a064462481350d7a309201cc03900660ae43a18078807300e403c801901f6100c011804b026a1294206850918a2309400a81c481f700e403c8023006600641bf80fb01fa1184237843d08822cd46288443092e05c48c991ad0c621cf417882f505f6355c6828d61052209a42cc80ff198632fc626823d1b0503f6019803901f601e401180fd109103ee1bf814101f500e6019801900f2008c1bc80390a121f5c0c88c250d7a312201cc039020b012c25240fda43e0a441318d05046a09a41888cc306a22a3203cc0790066006415c80b980962b8203cc01900f202e400f804b01b70de435e8191185902e600c804b10e501e600c804b00f230a41bf804b239e012c00f83e1045e27a203cc019009630a41bf804b09f2306a01cc2b9009612cc44e401980322a0401982b5003200e4621406781a6154201cc509003200e406d8032807300e403382b90065019e00c8ae48073006461580fd003e02e400c807900720414201801900720dd400a8ec507d21fbc033410581de00548c986f10b4a31146f1810388123ffa07ec01900f230d205cc019006602e415c8ae4817300e403c8019186a007c61585332146005476283e722e9006600c803301fa02e428481188173040c00c80fd00720054019802708d6142405c863d0e063ce415a8ab68173006428480fd006640e45434019803203f401982b91461006601982b501fa2a1c01c80fd0206041400a8a7d1512127405c80191249041608180fd007201e400a8033150e11b453e862515060f9c7c28d81150a389c201410381fa01e453f40fd8072005407e8179020503f608180fd00720054019810502160ad400a815715d630c41598bed213a155c92081388217005415a810518a249446184105a07214cc15c8aeb1862007c1ba863500063394663870b0209040e07e807900660ad461d40fd8a1200cc01c8079021604fc07e8033007201e4085813f002a063c0dc84030392068400b810306ea313c02187ef13e107262d2816d055a0a841598700834300e400a81c9088e06820e4ce1b189d06e61ba8015093e46fc00b810303721f3c0b682b31c2e094c5734103a482040a0dcc0b912fd063e019803900f2042c09f8ae305662fb484e8df90aae30e4039818e834300542a4418f802a1eec8dd8017023e25e209fc015027e007c6148d53186504fe1ba801f002a04fc201818f24a21c6462787cf1b56312a0c7c015003e03bc2d2871918720526744827c827f11b400f86ff24f5042e01982b902162b840858033007201e409f840305722b8c6c38269061622cc0a48017017224e20a4c0150c6a3b14672871b07ce194209fc033057201e401c801515c646ac3128ae6821700cc01c807908da007c00a816d0522487c201830b1b0e09a429980152416330c24b81cf1c62090203cc03300f2036c03c85090f01036e15a8c4280f300cc06d80790215046651881e5150d042e28482b5150d01e606d807900720054019810b027e14240a4811900e60ad4575415795da07946284149888e008c0c790c30772040e4c1810315d904fe29a83770a12388409ccae903ca313208ccab903ca2cd2085c0db004600e400a918d01b600cc29a8377056a1424082ce211899036e0028a7d000a00e401980db01fb0ae457040db80660ad40028c31000a14d400a83770e3e38846174079807200cc81c8079226a40e400a82b90e86434c284870322c208ec6264079800a29f400a8005101a40e415c8c3116562b840b8801f08da1c7c9088c2f0522152a01cc033056a00e202cc05102ba05b4383860700b100e603c813f007101ce1598bed1d2601ca03cc03901b601e401982b5001a0bca06dc033056a00e42478033056a00e489a803901b6) (ReplayFast.packedGroup 6 0xa3428584291875017e27d805e80eb13ac6ce405f815601d409c805f02fe31046088c35036601d461f83e70a1a30ac40581d3150225ec00781c90b2207f40d8810b04d202fc59741c98f161c9a0bfc1b300be01d40bf8139093a14340e48c47185e0f9c40581d3032a25fc0078cd48393111c2d68435185a1c0c0e9880b12fa0654881417f80be06cc03a8c39088e1434614880b03a606544bc800f218605fa0d9c0750366017c0778c45187a313c0e48139189507262d6918b092e2cdc0e0c15d00a22bfc3b441b38512082c0d8405f836601d40188c1f0a1614346128c1b1016017c09cc20f0121017e01880ef184e18746058a7b00be09a46e0864f1651017e018861d1816017c0778c27035e06c4693862103822b7c1c981391651070623c9091057a47120d9c031183901d627d80ab00e9052624e866680eb01d428680ef036630bc0a481d30bd906ce0d989ed186a30ac00983e903a647dc4bd41b987d23c420d9c0ef006206cc0dc89e913ea074c08792408373111c0778587093a48f461941b393d630a400981d30aa625e20a4cc4f188230e44f8811987d212740098cd480eb03bc018850d00ea314c62f8c5518ae074c24e898508ea1a8a03ac50d0062046461180ef0062307460f8c1b13ce309c24e81d3034625d413580748233143407780310366307460f8c1b13ce309c53d81d3093a00844ba8623023210246108fa700be05247d240ef89f61b2c07741ab88ae15f20d1c3750fe50686286861d1819066e2eb899e831f00c420840ef916203ba0bfc75d165905de69381ac82cf004c1ef800282c3006c5d0414f985e29f46168c1b13d2111c22c414184621b3a09cc1f500be13ec6958d2f0922053a077c0ef0b923b8c0f7828d00be13ec2e88fc30e5e186c1b885bf057a11f2077c4fb0a6603bc1bb84f281df00c428681410272172402f886101de09bc2bf8e390919050627d8805028217220abc76d03ea0f8410d414989f6081c2648232828314cc30d886101de04fe20e856e8273017c27d81390c3e081c0d68d6b036104e609c908881df017c27d835101de05dc09981ac8273017c27d82310452081c26a410f801e146a018c7d700610436012801b1271041e1028d271c7205fc34440bfa3fe1d1437c4031826a00c204dc4551cf9016e01480251469013601080be80631f6c026819d0062041a026c06d0146026c026805b00da14342e48c0d0f7a35c461789e904e200440e091648137026c02dc06d009a016c08683c71cfa42ac221850d185a30cc6158c29181a30bc1389046821b016c036804d0a1a17244bb8c0d0f7a126c617405b80da01341e6805b0f4214346168c3313d230bc614810d12ed016e03683730ffe14342e48c2d1852016c53e410d87d607542fd869c820f01b405140e987ee116c6e44075823a006c16b403180620134086807501d20dcc2f240e98a1a01b453e407580da216c03a806d015a043c2868a7d185e30346148ae10bf6127414a80e90ae61d042f3407580ea01b442d40bf8052121a03ac06d06e6041c087850d14fa1ffc4bb8c2913d2006c08c404d80da3b9a018c03100da1722018c08b00b20434087813900da04fc2d2808b009a141c010850d185230bc4bb80750bf605044f4873b001602fc318864d006207f470083e30b6900c60d881ad04d2073c8ee858d05a200c20a0c977191e27a209fc0ad112104e6087808b004214340368c2b0a1a02b424e83cb009a14e40868507185e25dc2fd811913d204e410586130fea12ec2b9831311a904e60d8810b051212ec2b983130c26235208cc00b0b9d043e286806d18650136354876d0d260132086c45f21563b8c6d2828d0a42132c2cf410b835a07bc255410783ea1d2a081c36b02cd03e602580f88203095c14e40ff80160f1207ec04f236503ee228838c81df017c4524041833a0102065c05516d5027e0d580328127068c01940818796077a02fc1f302c100660ce801880ab0154019405b80b200cc02d805f010230ac04689768103108c3b5897a80bf2fc401581730ede080c1348d6104c64264697834f065a0c440ae89ed0ed627a202dcbf10796311461984f90336108c75788bb00b60f8c221876f231e4044093826913ea12441c7405b986610844c1405994aa017c5be805900662d8202cc05916f20dd402d8581000a2dec002805b0126032c20180ef03a602042b181010d2a027c23c83971f5903be132854b05060d3c188832d08ba03b2065c0050196074c3ae883a81970f343ae821e81270014010805f01262c4452f409380b602043ae837500421f3c31e86f101260f4c24e8b8481270a9c5bb408180b60f04855405b80b22de404083bf16f6024c04083bf00b6074c03680cb0042017c5bb82cb1b622702049c081077e016c0e9806d0042024c3ae8403093e040452f409381020efc02d81d300da0dd402f86f30a2a1fbc2018093013f158c71480f716ed024e01082cb19a5016e0498081077e027c404805b06161914086409f812601b404083bf0042032c04f840301de43dc5cb83e91399027e0408033013e0c2c8288d950a663bfc30f84ce813f02046ca830b012601b40658021006614ea049c0810a6601b41df802101f6142c5dc861b0126100c83a809e81f70204459806d077e3ddc201907501df008404f850b173216a46cb409f821e)) (q (ReplayFast.packedGroup 6 0x100c07e837312be2f02106c37904e62d820bcc3770092100c07e837904e60dd476781790d4a2d9a0bcc37904e60dd40bc8bc283e70de41398375178505e668282af1d9e358416d837904e60dcc0bc8be31fb610242068a65198a350c23491851b0105e67678d6106f209cc00a85950a120a0c60340fd86ee01242018d611a0a0de4139837516d203f4767822681fb0de4139837306ee2f7400a837517ce0b6c148800715a611ac90f8a65019a03f40a7c35706b202ca07ec37506ee0de41398be715a6009c1b98bdd002a09a42ba8d4303e6330a024c0fd009204f61bb837904e62f12024c37904e603f41b98bc106f209cc07e83751786012402c801506f209cc07e8a6502f20de41398bc701fb012402c814f06ea094409e825306e60dd42e584ef04c603f40108d61069e41cc1bc8375002a14346158c330f6210242b5857f0b920a941b8413d809209440a7837506ee09e409e877d08120de41b9837509de103460d8c2b186615bc2b5849d0b923e942bf8621185a08342d68c2e84f301241ba825306ea0ddc3be827900420124128805906f20dd400a850d18561ec4619427986e60dd42e5413d86ea094a07ec37506ee1df2024c14f09de0de4139837306ea001c06680b304f20a4c185813d01fa13441f181fd0496093c0248569076e131443590a904d200a414ecbc11b3205ea14cc383187d0a4e0ae827d800e054425f80fc84f3053c00380cd0166060413c8d6120a20dc40b18331009d09e60a78007019a02cc17f813d01fa013c2028214829f0de4139814f04f20dbc1b5823304fa08540b2840501f909f60a7837904e60dbc11980cd000e021c2668d5e84f3053c1bc82730a5e08cc1b882ff02c60a4c02742759d4a30020a7c357029d09ce2758fed00a909be141860082c30a5412c825d04d20bc40b042538a1a29f2128c04d012e0162120d2b1006508f617e8c3c84772b8c6078c1d01ee30d211ac167178508ae15c822a802f007400b422d849a3902115c03320ce024a113cbf90a122f9a112c2e505d206ba111c2db1041086e07a8213883600ca108c3670546048c0c58110819f025c02683bf019e2dea103c3e31f1d08160be81bd82ea136a0bdc05516c1033e286804d012e01642ec82570796059c0e9894f003618943ac8b7f04ae0f2c0e98b77019e36aa00bc01714d504b600a812c82cf01345bc80971865050e58c8ad301ee2f0200fc023003e2b5a077c68b074201da06dc5df17b500a601482010a1a30a40bd841f06ee17fc60d8143232e005406d8c2b00ae0f8407740db8a1a17fc8cb841f02f6306c0ef80970a1a30cc61685fb009a27a409883f1063a1a7413481bd02cd00a61008097006200a42868c1b1866005424e80db185a473c0c8857b040a0a0c13282f1087508162bd852d186612746178ff9088e0f8c1c5854d098221e206dc49d21ca16b422187a3185d00a601882010052143460d80db185500a6014802518561f7c5704201809a3b9a085c731040203b202bc44700ae042a100c169062104b602c8013025907ce0e781f283d707ac13b8125092107ce00a8e5d2162379a0f7c575022607b6262873083bf014c0ef41eb8e0e057430383710412019a0f4c04d0805079e11a8d05022e33440c1831083cb0324444419b893a066a03cc04d0052009403c41df8a6a08020e6c0250b9d072e2fd8df50e6d072627587fe809f013c86a41bb8052006c4bb41b38a16143463e41ab87ce2ac48ff41a193de143431d89e88337128459641938a0204e20c7c35102ff0dc469381ec829f0c14682413b83ea14f43b640ef829e30aa02fc06f0c69013602f804b0062143460d84fb00be012c0d0804d01de017c0ab804b06f204ec3ff860302fe07d43b68a59212a07f4134850d185230cc6178ae1185a0a54721859082ff013402f8379001300240fa83208277017c0c7880702fe14340258ae1004a04ea0bfc04d00be055c3ef81f502fd063e02f8379031e0be40dd418f80be054e29a815282bf14d40af417f823e07c40cd81ad1fd2376c02241618d1212440b7911c82bf0de4279404d80be012c018850d1836017c1bc804d02be1ffc286804b12ee006c09d415f809a1a4402f404d89f6017c0258031009a172a0abc733098606aa026c50d00be012c026837912ee054c401800f0a6a30b43558c2882a70de445a413b823a1434025867513d10476025877c8157064c0a9405f8c3a02ac09d805e8157017c05580050a1a02fe0188c1a8157017c055850d0796043c403850d05aa055c05f40ab80be02ac282837e8157143402f83cb0156043e3218c0c821714d452140ab80be1434285803b0c0602aa05fc00515c102ae018810f05aa03bc40381950c7a18d438186d9000a30bc4bb8c3311ea02ac7b5811d1bb20ef41dd8499042502ae617814f0ae6111c29886be80bf017c0e180ab00be0a3405f40ab80be02ac28580ef19f6083c146803114b210a40b0898118763094624849d0036003c1f38fc921ee110c3988b348157017c14680ab017f142c2148c42815702ac02f828d01de142c0b0817f017e10a460b40bf893a0a3452c8031017e043c0af810a82ff10a44f94161885231420afc5190de218f40b09069032a068c4bb410b893a146437686f102c2251c037815e817f0a3452c803113ce25d40b0818f0e0639e42a340ab80be) (q (ReplayFast.packedGroup 6 0x4dc81140dd86ee02c42018049009e007c1bc827306ea01740158483058e01ac40780dd0116033406140dd86ea0de4035848315a629940b881870fa1022604490228163012406e80a90161030e1bc8375090601ac3bb88350472030c1a382210cc90376811811307c615440fe8049000e02cc0c08e41009e0de4139837303de09a43608e5d076e0a72058c15d06ea0ddc05e8dbf06ea001c04280b307ad012620480b1009206f4027801f06ee100c09e837904e62f1c1b9837904e6127c5df814310ee3f52024c37904e602c420480dd0466034c02440dd809e0de41398a6500b208741b9837506ee0d5c1a8807d0d122b4c2018663025e00545ee854517b5012602c837904e61594027801f000e13bc1199097048a15440418045050e130c06e85f7009102c61ba83770162107205ec0071d0901261bc837709762dc4024406796e2299456981850fa9013e027801f06ea2242027c0cf00ce013c00f837906ea0ddc0ba820508060c4c07180bd047a106442340e386f20dd442d4069803e01a204cc37906ea11ec08b4089819a0de4139872d204a0454044814f058501a61bc827306ea047c396847b00d1019e03383750b91022609182dd022901a66d9871516a5019e027801f00ce0d941b382bd00d20a3c03e8361241d01a6027811f2255019e027806700d2019c027808906e20cc404c408980ce0944027801f000e174c11182e31f56062c2bd8165151602243c284bf02a102de2628f668133047c00f800706d60a2c0b4831f010f13140444069823e3ebc1b882ab0ba60bba033c0d3000e01a4125806680d3034c726804e80b7001c02d80d30486019e04384cd0105016e1bc82730465013e286804f00b6018c128806300ce0b7c16e82db00b201141bc837506ee377c24880e5097a196c071804880cf174c1bc837514ed018e1bc837500c6083453b406385d60bb4396405b8a160dd4031837904e6007c16383750906013c1b9837700ce14346328ba318fa0a5407b88350806016c0fc81250e59019e1bc837500d1013e00f837904e60dd402782c700ce0264285810100d2007c1ba83770a1a31946508c93052a12740ba8838813303ac00f8379009e019c13982c706ea120c02c80b7106a04a404c810308de11b4631410386ea040a094c50b00b70dd402d8379020201a41b9837508d631f454f8015238e18c435b8d5702c104061ba8062816f0de41ba8377016e04a414b8793052a04045808a3f10a62c2a094c375102d040e2848aee816f0de41b9837506ee02dc04c8793052a04045808a3f161617f40d340eb803e0de4027806704e60b1c1ba848306ee12ec099883910fe02dc3c6809986f20dd414d8af680cf007c04c8251019a001c0338181046202ca033c067000e0db4081406784a2019c09480cd011617641bc8273003e013c16384ef00560dc4114824b049e15a40ae81ef04fa0a3c2f585830bb60c9c3d2879f036a1eaa033c0cd0aa1013e00f837904e60dd400380eb00ce051402c80cd0166060416085e10c360334003804e828b019c0038097028a0334027c179009e033400f817903810516033801f06f209cc00381450582059426c4145812e019c00f837906ea001c11b814502c60dc4069878902f3001c0b287b482c7001c0b1814b029a0cac0aac4bf011105161bc8375046e019c00380ab06aa1782033c0eb026e0944033413786f20dd400380cd0aea02cc0a782810bc1019e00f837706f212ec18980670266211a033c3750ef10196032806682670de41ba8377083103ae00f80eb0132019e1bc8273026608cc84b806682670de41ba80fd86ae18842f040eb81d601960038229046205d41b8804f82c6019402740eb803e02661bb840301320de41b98375019e08ec42d80bd86260ddc1bc84bb06ea127c3bc884681330de41b9837506ee08ec6088c0b15ba2dd44af8c0c809320943f1819f1001007e00f83750b920dd4014401f86ee0124201837904e60dcc1ba80fd01d60164532801f0422026405e8bdd17ce00542ca8bf70a1205145fc40bd86ee012420180fd01d601641bc827314ca007c108809905e20dcc1ba849f017a2f6c20685090c6e2f8c0b782b700f902f604c82f106f209cc1ba801509da04cc1f183e717d6001c08f8267017904ce24f83d31dd61bb42218683026e05546e9409986f209cc1b9837509d6001c1bb8bdf17d2005404c40bd8412021c04480d323a502665f9840d0046417431e8b710de20c0418383d10f8a0dc41f18bfd222208246a2401f94ca0bc41bc837306ea001c1bb8d2115a6007c0b8813317be2fa45f98015081a301467b86310de2055433083d101320f8c05e413386ee0dd41b9837905e22b4c0bc821d02e204cc5ee8be7002a165423583cf17ee487c3e88bfb0522120c18383870aad05e60978bc50267127c2a291ad002a2f6a097cbdf17d20e445f940eb81fa012409783690266097c0bc836f06d2001c26b8fcf023e379c26280ea826703f4097804904c607dc1b783690e5a089c099811f0ae9089e06e804e82f31cb411480cd000e1c942ba412f825e098c0bc820d85be0b743964179869e35dc1b8832b009d04be0668007065205e4097835306e105e617282e30e5903f607e817883e70ccc027417986f209cc5e340fd81fa07ca0a7c007029d03f6106837904e605e456983770092) (ReplayFast.packedGroup 6 0x1fc035803f02ba014442c8bc50e0e181c5bd8c37183a30d404b806f002a30f4134827705060dc461c807b1df6111c10340838a1a0014617407f810601fc248815d00a21c1c303826305be0dc2041c07f0e62131403d407f82ba014413b827b0c0e0dc403d807f01c2057402884bf029a020c01e817d1f35020e1e5805104f60da4022875d1a4a13bc0a3841d0afe06fc2b5407f94e209ec13b803f02ba01442628f6700f6181c104821480fb063401e8f9a80f705740288085049a3d9a037c05102ba01bc0a684bd0e6101be131849105be35840848127000e1fc2035c03f038e00ca033c05100d6070202dc04b0a8500ee002803780ba012c5e38bc500762d8427d80a5006e258c5e58cfb1dc601b40fe8bc107d2070c5df8e0114ca068c58c8143224e404470b86ed0886147c03781a90a222f3a01dc03b00da2f0201dcbc500962f1c1ba803b177e010491e8443088e2f2c4d485470bf209a418e87cf179100ee5e283e900ba012c5e3803b179e12740a48e511a3a110c3768bcb23321d4c13282830b460bc490c403b80962f1c1ba87b722a600ec2c08bca8077111c68d8d9b0c4e2c6201bcbc500962f1c0368219178100d65e38bcb088e0dec01b9187071200d428486d90daa05ec31f86b919ca1c6c01d8bc91bb22f345698bcb088e118c02d8bbf00ce426202dc27100f900ee5e38bcb006e14245e6837b006a05ec29c807b00b62efa01bc015001e004c5b0896313a613ec52c876d000e49a413481fd179216cc0e58efa806b2f045e3803b006a18745df40359796111c1c486d50e36339436c86b90da21934284844f230e13ec474843308ca0e74231807d04d209b452c89631aea06c40e781fd006e046c03f80350cf22f2438681390182274a03fc5790da610ac33e857680fb096c169825880b7111c00a8f2d04e23d5c8c3846322161b5435c871b00b6163a03dcbc917822f1c5e5807b178a462c2d68b19093a222c5e7407b978217fc0028bc3178e13ec0bd80150b2a2f2a03ac0290b9101ae1b583651a4e0a242b8406982d2374c55180ec80cf14b42bd84f50f85019600781dc80c71ffc0ae812b0179016e7308cd7067e16ac14f404f8ff62992024c2fd1b6a10ba023c04702de01f45a982910ad9011e6a783e52381011600387ee807f01440ae827f00ea06bc24881b105d2349c18284d904c100f600387fe803f06340a5400789d6007c0f8837506ee0114027805b000e429c1ae8064800f007c026837904e6016c5328375008a01240358483009e2b4c1b984eb000e1f440b8806310de0254047880f0eee011c1ab883501e21e5401f803d10ae06bc0d680e100f601fc43a814b10c60df458d4063a046016e0278231019a013c0a7808b06ea01141bc8273003e0134024806b0906017401580c3101d01260278045000e0124066805b0166060409b405b809208c40274049809e0de4022837501fa0124027c4eb009e007a022c4eb003e013c022805b00c60d741b084ef204615ba031c04500b60dd41bb8063022e0d5c1ad8065883a13bc2b74063808a409202dc0cd0306053c04c4045800e01140668141003e13ac693817f03e606c2022c01f09d60114024804f83ea05da024c37509de0ddc310813e808b007c1bc827309d60fcc0bf835d0089011e275801f06f209cc1f9818e808b0af403e401f86f209cc2778049008a022c00f856f0ace092411991a706ba01f4024801f008e0de41398045011613bc2b785670492469c2e2837508f9007e022808b008e013c1bc82730c42186c03180d3003e016c1b88065023e007a032d0a702c6019a02dc37906ea048c2e982df14ed007e023861b0c420114045804f003e0de4139800700ca0dac187805b0556429c055806786f20ddc20184bb00cd016e00f80470c361884032836b061e174c03180d309de012402d856b008a022c1bc8375000e170423e81110af63ff410a816502aa0542032c06301a6011c310801f000e0dc414581691f5e039c69f808680c713bc024805b0ad6001c2bd857f1d62001c26284cd0106085419880ec80b7011c31080450116016a022c0470092013c1bc8273000e13bc1bb802b14ca033466280b500c637ac022861b00ca122c5b8877a808b018c0248007019a02d4277856700d20424022406989de01242b380cd008e375c2df406586ee0de4277861b0aba122c5b881e480c701246628231000e033405a8047003e0de4139837500c60b042f080650501011e024804f003e0de4139837500ba00ac023808b019a33140348483058e01ac43788350eee109406286650ece1bdc04488850aba0324440408989c20d2430c8509082501a603480478162022400f804706c20d6c03e4047823e0de4139837508f604545a982c305b612447fe4045808e147c02240b18112013c1bc827314ca01241ba848300d6429c43787d1012a023c407877706be034c1194089809e0de41398a6500920dd427783770ade159c12491a704660d441ae868900fa100c569848300d605c43e84049803e0374024811f0111012606e80b10092013c00f837904e6001c277805d2046022c06680b30306035c2b480e30312139c396851d0b7d035e1bb840306f20dcc1ba855b0c3612ec1898b71108e1dec444826b105a15cc6c2854f17a6035c5b140e3819a13bc2b48dd70b790376058804901ba)))) (q (q (ReplayFast.packedGroup 6 0xbe0068c0e8007000c009805d0f8200bc1f8806b009a2b4c0138edf1d2e258c1db808503ea13ec238876c80d7000c017850d15a62d84013822e805f1f048c04003856a01ac0398013004e000c6638509005e0902039c2b5020901ae15a873506fe13ec1204069814a43ba019c7ed00650146025802880330d3c085400d84ae003400c804f8836027a017d00b115e26041b18c488033012c006806b001a0064025804f13d200440178c1b08a630bc1388051039e45047b4405180a20032017c04b001a00bc02780b904ae06744f48c2907d200641bc87f3080601440e78073092e01a42b983c280e7012c399843f185e110c7a240698022012c28c86670dce110c34c81a5209609c40ff40519c1a0062027c00d0aaa0062017c00d033a0902006c0b9001a00bc14a804f00a2077c016804b009a0cbc6178dff0f8204c2028c04d00e5013e286802f801a02e4017804f16c2274c00880510a6a1f045e48597179619043fc8bc080a30f2c05e8bcf14ca3efc7ec896108c2192401c8bcc809f054c006402f87c20032016c04d00960de4096803107660142006c00d00962f0c11a8c29005a02a405f402d809601345bc8c2906f201e40c88c2f185a19dc00f8402801b00342868bc512c600bc058802d007a29940278bcf0f421db49348079178207f45e48bcb0b223dd43e2404f805e065c058402d801a14344b18bc50172009c4e9802d179e01a431e86f10f422f041f4853f1d06013c58c4069805e02c42868013018500b628689d3005e02c45e280b9004e0de429986751782141c016402f8172143401789d3004e0de403c81911796454c6f7402f8a1a00344b180b9004e00f40178bcf00d2005404d8bc080d32f14532840d004e071400f8b18805f2f14532840d00d233e42848497005e2f32034c0150fae2f02015c095002a0162006c079017201a4006804d0056003c061402b817201a4006804d0056030e5e080c18a0e2a62015c0b900d2003402680270cea274c0c980b4801b14340158027001a030409a830c81830de40c88b6d0c7a0f6c09a8b64801b14345e58027001a09c431e8cbf06f206445e4915307b612b45e040bd978a03d45e740b98172013430840b984ae02e404f918280a3012c216805100622e3a05dc31b0d4d02a60258bc315c227a4012867480f30cf40ab80bb00f200cc02c845306f202a400a850d032202d205dc0790066100c0258a7d178630a411a8ae1072602ae2858c0d005230c203cc453009613a403c81991fd6027c14884af0ae6306c04f804b06f204b405b80ab185102de0258c0c8157012c616825d0d720f6a03cc42d08a60de405587cf016e01e404a8bc500a22b040598b6c80f310b405580b706f21f3c02580790a1a2e7409686ab173d02de1bc87cf0096005405a811d0146012c1ed90f520d22b8205ac04b178a2f0c5698bc90167009c35540b180963bb2055c4530153012c2e58bc0814b012c24040a193d6080c61b4099855a05b204ac30d007a03ea048c49f012238541d38d9081230ea41a6408f804e19d2038c01300e2333a045cd5514c902261f480130dae1bbc31c839b0141021e1978bca810b13ec09d40018002150200bc01b002d01fe0268bc480fb003c15d407b89ea0242037c1f509f6031c293857f027501ae20d8b7880d314345e240679ca217ec3174063802a0f9c2e640518196012c5b340458836015201fd1ff01be1bb200fc051003e3d9c25f8045007e1da419481c0808b007c7b384bf0089014600f81ed1ecd0116028815d029a007c2a880451bf6091c12a87ef09de02a42b54045816e007e01f801f06ca01143b483090381011600f815d00a212f425f873108e6018c022815d00a23e6c3728fa080c701440ae8067003e0d941b482150fb621641b387fd00aa00fc031880b007a0f240fd80c680c73e8418b841c803f00fc0ae805100c601a400f832b061e0c8c034815d00a2018c01f87fd00ce015400f82f106560c3c128806f07c62f140f1806a80df018c0ae8051008a3e82035c3d30dd62efc82d8bc680d3018c0ae8051008a01ac898806880d70114031815d00a201ac090913114e101ae3fe806700aa018c84b837100f6093c1ff875d007e107425f806b0381018e0288063066201bc0be822306e2350c116406f80a20574037814d007a00fc34484b10f2d01be3fe806700aa00f40318d4b0662202c0ae806f00fa01ec22d837107921fbc173807e80d714cc2b5406380d605f4031406b8fea124401e815b1a56202c1e4807f0fdd019e0ae805100ce01ac0a68181010a349c142849103920892042c06b02ba019c028814d007a05f40378f6680d7125c42c8067007a013401f815d097e3d9c10784b1097a29c43988f9b05ca09a414687f300d605f469382f101763aec2048bc517960f5437686b50ea6021a033c05102ba019c042803f0112357c10584bf0381019e0458089007e12fc033408b80f6011406c408784b6021a044c0450112022c083855124c23ddc0d6408b82420a14248408982ba01447cd84bd02b1021e5eb914b17b101fe275852880df13147cd406b808a057402884df1f4101965e08bc912c601945e1403f8ffa01fc035803f02ba0144043808900de09a413b827b050621645e2860703d62dec60e8c3518720dc44bc844700f60754425408980620fe45e240878fea) (ReplayFast.packedGroup 6 0x2f0c5e08013033a16545e5828d0a0a3b8c0e780090a124a0c1dc8edf00fa03fc1f1808b1789001e0058007178100262ca8bcb051a151c2218588800f000c00b8bc30022002c5e38bbf13a613ec00f8143003a003c4b18007007a002200ec003178e007c58c809107c22f1200bc0031786002c5e38bc113a600ac00f8b19012216540438bc48023002c0088017005e2f1200bc0110016143460d803918510046005801d002206cc06d4011803a17241bb801d0a6a388400880371796029c007801703a22f0a00bc057002d00760148bc30052002c5e080290022002c1378bcb003a1874186401d8b2a000c0148bc6802301d40018807001629945e38bc30a862f04509841f04de01645e48bcb006a005429a83f113a6014c06a400b8f42000c0228011001603a44038058801701b40118031004e1f5c5e789631786002c00e803280230044013c0270062274a008c4f9004600c41b9801112c600ec5e18509003a2f3437987bd179e2f2c0168bbf04e200cc1fc862d179100ce0798bc4805b00c41bd85ff00322f12013c0270fda0164019803109f2007c1b986f31ae22f3c5e28403000600b45e340278a0e009a01bc00304e9009e22d8e348033000c1e5800d003e009c01b8019004500de056800300620f3402a8bcb003e274c1e5817b06e613e401b8bc30a122f344458803179e2f248a983eb00cd009e1e58027005e279c026821f009500e6017804d001a00e400f821e807300e40178027001a143400f8e270506013c4f48c3300a21722027c2831c4e142c027860118a1013e1ba850b009a1f3c02740518a8e110c0a4404f8506007c203804f0c023122027c49d0506007c87283e70886085c27b86010b462e0c4f984c10406232a01cc02f004e0034026801f043e00e44f3804b809a2ddc04b8c270a1a142c60d8c2506ea206c0c88adf039a308201cc04d00722e044f88097189e1274286868b185e0edc7048375150a06440108063188d00e602684470072270404b89f521ca1c440d04039888e0524286923d02cd00be001802f00322f02017c027001a000c00f803900aa274c1f4803b005e2f0c7138283179e052428484430a8e2f3201cc01f04fe070c3c389d307d200be001803513a600ec5e140278006009c00c8bc6804f000c60f8c35001a007c4f683e9009a2df404b850d0a1630ac621837503221c1c61f8217080e0ff438782990c262332006c003001a006630b8054801b000c0068027003230d45e2807f16f623e460e850d0a16025c00a8c29187630f41ba881b033606445718c37004a00bc1f683f113d6202c53f90af1b2234b48d6844508ce1caa017c003186a3fe47e487a718710066001800d004e006460f8bc7009a14342858b7d1856310c04b801506ea206c192819115ca06ac61f4019801a009c00c8533005e204c057907503b2168401c8097178240648cc403996ee40645c04019801a00bc83a803917822f3c01d896313a6003c80c8e8f1796110c2a582830032099201cd075093e013428585a10072206c0868a5e807301342d0849f0d462602017c07500062f045e1861d02f600540484027804e008c3eb80ad000600c40bd800d178a2f3c016c08d0ed6258c1d28bc2804f000c02a8507047e3c34278827f200e06c469783370132076a011c00300622f1a006c1e91631000e001850d005a012c53e804b0006172400680b700a2000a006c04b000602fc00680391f72110c02580030042008c90289e9001a00e47dc844308ee009c0258235004600bc0db8c2f04e205ac0ef8c288073012c2e4800280471f040258c2d0a1a000e011813503be000a011c02f026a009c5e08015005a29940258bc300461f045e48837178900be0168059004e00b40268a650f82012c0608003005e077c5e280650fbe00345098bbe805b012c01c804d1dce00e4286804b007202fc025855513d200e40b3804f005a30bc32080aa805b012c01684e9181900b6025855513d2013c1f88027007200b4006809d18520c6c2e4404f8072012c3e080a2807304d42aa8003804e012c0018bc2805f016c013c02f0426383401381e1013d009e013802f0836024a017c2b9056a01a2001cbc10006274a013c04b056a1f7c0068c0c80073a8c01384970006027c07784fb02be012c60784a50fbe0032001c50d092e000c58c84b501de2f12013cea3092e009c25a850d01de012c25282b51789009e0018509166a0ad489f400380261f04286806b000600bc5df8509179a00e401380b4805f00bc15c804e805f000c10d806b002600bc15a807900261424037402f8f8200bc0398c1280f31f0461b808f15cd01ce0598c0e80df30ec0598aea800701ac286800318322f3c15a927c80d7143400187c1001a01bc035807318962f3c1f88edf2016260a039c00d0a1a01bc0cb806a80df003412b850d0006004c3e0819d013e2f3c5e483f100de008c53280bb017901be0098ea90cea110c7d48bc48007000c25180ee805f003456e40278fbe01ba001c5d90006009c017850d0a1201be15c8bcc80d708ac5b0402f859a0adc23b81e6804f000c01387c10fbe4a7a013c00307e2009c76f850d005e01ac3ef900b05e501ae0a98bc4805f027c5b08bc50c82021a013c0030fbe4a92001c01300ba1f040068003005e304c56e83f1004e3a5c76f83b712e614345df806f0481)) (q (ReplayFast.packedGroup 4 0x13400081d30b4203e42858007019e003c201801f13d627044f9891313ea1dbc24d8e8f04d21ea44f8400f8002002402680f90016074c2d0850b000e03dc00780110026202c8f289f2802729fc0ca91be802328c440589b0801f0004004804d01f2001c07b80cf0016074c2d0802123be003c0248aec801f017c70e8c3c8013000c003800100162f1c0048bc5007600bc04089d312c6007c405800f1632491c5324009800a0002003c00b1782002c000868d0016001c00c8c0a800f0f2c026800b0002001c12b81d3019e309c2d080d112e9001e0018c1e8003001c10080070a1a002c60d80070a1a00246178011000e1434606800104e21672004c013000e00242868011181a002c00a85cb0b0607f404b850d009a30cc8cb832f1852127403d8c2d026243941f3801f088600fc59540158a1a1e62009c0070a1a002c60d80070a1a00446068009000e004404b850d186600546148013093a007c4f483e90a321a2c03b86e7076e06ec32b869900e1005600a83770a6a105404180010971004e2868097186630a424e804d080615cc07b8ae102e6011c4bb4009800e000c42d400780062f1c0058bc10026002c003805d001203ec5e185430b2a2f2c27b85d106fe2f1404480ef0d6e125c24e8bcf0c36075c5a2401380222efa004c0070016) (q (ReplayFast.packedGroup 2 0x3c00880cf002625e402189828027013400d801303722dea009c05d06ea004c24d817300c20282009c01b019e010491e821900ee1dbc221849d04d2151c6274011809a0e540878b7512e6025c00d81191831003e0058009009a00040e985a101f20e54007810f16ea25cc04b801b1c363062007c00b0012) (ReplayFast.packedGroup 1 0x1804500020014004850b009a001c00083750016003c0068039003e30ec5bd89eb10362b8c0c88025045e30da007c009009a001c00081d301f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33936 : (runProg 6 (evenMask 217) (s33936,get4 s33936 0) p33936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h66 h67 h73 h74 h85 h110 h116 h119 h121
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s33936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4352,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z6993,Z1108,Z1108⟩,⟨(R u110 Z1967 110),Z7616,(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R Z3182 u46 46)⟩,⟨⟨Z293,Z4680,Z293,Z293⟩,⟨Z1342,(R (R Z7111 u21 21) u85 85),Z1342,Z1342⟩,⟨(R (R Z2240 u108 108) u111 111),Z7743,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3445⟩,⟨⟨(R Z534 u9 9),(R (R Z6485 u21 21) u85 85),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1499,Z7368,Z1499,Z1499⟩,(R u113 Z2555 113),Z3704⟩,⟨⟨Z764,(R (R Z6827 u21 21) u85 85),Z764,Z764⟩,⟨Z1730,(R (R Z7509 u21 21) u85 85),Z1730,Z1730⟩,(R u116 Z2879 116),Z4050⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4446,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1173 u55 55),Z7028,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2035 48),(R (R Z7647 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u119 Z3255 119)⟩,⟨⟨Z328,Z4751,Z328,Z328⟩,⟨Z1388,Z7145,Z1388,Z1388⟩,⟨Z2314,Z7796,Z2314,Z2314⟩,Z3495⟩,⟨⟨(R u74 Z594 74),Z6734,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1532 32),Z7418,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u116 Z2674 116),Z3787⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6856,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u51 Z1775 51),Z7536,(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R Z2996 u121 121),Z4130⟩⟩,⟨⟨⟨Z186,Z4526,Z186,Z186⟩,⟨(R u32 Z1221 32),Z7067,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z7670 u21 21) u85 85),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3331⟩,⟨⟨Z366,Z5215,Z366,Z366⟩,⟨Z1407,Z7307,Z1407,Z1407⟩,(R u112 (R u110 Z2377 110) 112),Z3613⟩,⟨⟨Z653,Z6777,Z653,Z653⟩,⟨(R u32 Z1574 32),Z7446,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2754,Z3859⟩,⟨⟨(R u51 Z956 51),(R (R Z6947 u21 21) u85 85),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u116 Z1847 116),(R (R Z7568 u21 21) u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R Z3049 u115 115) u121 121),Z4182⟩⟩,⟨⟨⟨Z261,Z4598,Z261,Z261⟩,⟨(R Z1301 u73 73),Z7092,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨Z2189,Z7697,Z2189,Z2189⟩,Z3384⟩,⟨⟨(R u74 Z501 74),Z6287,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1446 96),(R (R Z7334 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2409 48),Z3651⟩,⟨⟨(R u110 (R u74 Z704 74) 110),Z6805,(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨(R u96 Z1608 96),(R (R Z7489 u21 21) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u119 Z2827 119),Z3877⟩,⟨⟨(R u116 Z1019 116),Z6969,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1923,Z7592,Z1923,Z1923⟩,Z3121,Z4294⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4366,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1137,Z6999,Z1137,Z1137⟩,⟨Z1977,Z7631,Z1977,Z1977⟩,Z3191⟩,⟨⟨(R Z298 u66 66),Z4696,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u74 Z1350 74),(R (R Z7117 u21 21) u85 85),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2249 48),Z7760,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3451⟩,⟨⟨Z544,Z6705,Z544,Z544⟩,⟨Z1508,Z7381,Z1508,Z1508⟩,(R u51 (R u49 Z2589 49) 51),Z3713⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6834,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1737 u33 33) u50 50),Z7514,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2965,Z4062⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4462,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u119 Z1184 119),Z7036,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2045 48),(R (R Z7652 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z335,Z4915,Z335,Z335⟩,⟨Z1395,Z7153,Z1395,Z1395⟩,⟨(R u110 Z2327 110),Z7802,(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3510⟩,⟨⟨Z618,Z6739,Z618,Z618⟩,⟨(R u96 Z1546 96),(R (R Z7424 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u116 (R Z2678 u115 115) 116),Z3817⟩,⟨⟨Z920,Z6882,Z920,Z920⟩,⟨(R u51 Z1785 51),Z7541,(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z3005,Z4142⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4538,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z7071,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2159 u10 10) u46 46),(R (R Z7680 u21 21) u85 85),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,Z3339⟩,⟨⟨Z378,Z5267,Z378,Z378⟩,⟨Z1411,Z7312,Z1411,Z1411⟩,(R u112 (R u110 Z2387 110) 112),Z3618⟩,⟨⟨Z664,Z6783,Z664,Z664⟩,⟨(R u32 Z1579 32),Z7453,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2759 u50 50) u53 53),Z3864⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z6952,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7573 u21 21) u85 85),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z3073 u52 52),Z4206⟩⟩,⟨⟨⟨Z265,Z4610,Z265,Z265⟩,⟨Z1307,Z7097,Z1307,Z1307⟩,⟨Z2203,Z7707,Z2203,Z2203⟩,Z3397⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6403 u21 21) u85 85),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1456 96),(R (R Z7340 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2507 113),Z3663⟩,⟨⟨(R u74 Z714 74),Z6809,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1645 96),Z7493,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u119 (R Z2835 u115 115) 119),Z3881⟩,⟨⟨(R u116 Z1024 116),(R (R Z6973 u21 21) u85 85),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1931,Z7598,Z1931,Z1931⟩,(R (R Z3131 u53 53) u57 57),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4402,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,Z7004,Z1141,Z1141⟩,⟨(R Z1998 u55 55),(R (R Z7636 u21 21) u85 85),(R Z1998 u55 55),(R Z1998 u55 55)⟩,(R u110 Z3204 110)⟩,⟨⟨Z310,Z4714,Z310,Z310⟩,⟨Z1360,Z7123,Z1360,Z1360⟩,⟨(R u48 Z2260 48),Z7773,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3456⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6718,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1516 u85 85),Z7404,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u116 Z2666 116),Z3735⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6839,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1762 u66 66),Z7523,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R (R Z2971 u50 50) u57 57),Z4080⟩⟩,⟨⟨⟨Z162,Z4486,Z162,Z162⟩,⟨(R u119 Z1194 119),(R (R Z7056 u21 21) u85 85),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7658 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3319⟩,⟨⟨Z346,Z4930,Z346,Z346⟩,⟨Z1399,Z7165,Z1399,Z1399⟩,⟨(R u110 Z2331 110),Z7817,(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3555⟩,⟨⟨Z634,Z6746,Z634,Z634⟩,⟨(R u96 Z1556 96),(R (R Z7429 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2713 113),Z3830⟩,⟨⟨(R Z934 u66 66),(R (R Z6920 u21 21) u85 85),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7547,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u51 Z3017 51),Z4154⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4554,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1244 96),Z7079,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u110 (R u74 Z2169 74) 110),(R (R Z7687 u21 21) u85 85),(R u110 (R u74 Z2169 74) 110),(R u110 (R u74 Z2169 74) 110)⟩,Z3355⟩,⟨⟨Z385,Z5490,Z385,Z385⟩,⟨(R u32 Z1418 32),Z7319,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u110 Z2399 110),Z3633⟩,⟨⟨(R Z669 u73 73),Z6795,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1600 96),Z7465,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2783,Z3869⟩,⟨⟨Z990,Z6958,Z990,Z990⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7578,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u116 Z3080 116),Z4232⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4630,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1316,Z7102,Z1316,Z1316⟩,⟨Z2214,Z7715,Z2214,Z2214⟩,Z3427⟩,⟨⟨Z518,(R (R Z6453 u21 21) u85 85),Z518,Z518⟩,⟨Z1466,Z7346,Z1466,Z1466⟩,(R u113 Z2517 113),Z3670⟩,⟨⟨Z735,Z6817,Z735,Z735⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7499,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2840,Z3990⟩,⟨⟨Z1029,(R (R Z6979 u21 21) u85 85),Z1029,Z1029⟩,⟨Z1943,Z7604,Z1943,Z1943⟩,(R Z3152 u121 121),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4426,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u85 85),Z7011,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u119 Z2019 119),(R (R Z7642 u21 21) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z322 u5 5),Z4733,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1376,Z7137,Z1376,Z1376⟩,⟨Z2307,Z7781,Z2307,Z2307⟩,Z3488⟩,⟨⟨Z565,Z6722,Z565,Z565⟩,⟨(R u32 Z1521 32),(R (R Z7411 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u116 Z2670 116),Z3760⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6848,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u51 Z1771 51),Z7529,(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z2992,Z4114⟩⟩,⟨⟨⟨Z166,Z4496,Z166,Z166⟩,⟨(R u32 Z1209 32),Z7061,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R (R Z7664 u21 21) u85 85),Z2110,Z2110⟩,Z3325⟩,⟨⟨(R Z351 u67 67),Z5062,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1403,(R (R Z7295 u21 21) u85 85),Z1403,Z1403⟩,⟨Z2341,Z7848,Z2341,Z2341⟩,Z3561⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6767 u21 21) u85 85),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z7435,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2734,Z3847⟩,⟨⟨Z944,Z6936,Z944,Z944⟩,⟨Z1822,Z7564,Z1822,Z1822⟩,Z3035,Z4170⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4570,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7086,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u110 Z2179 110),Z7692,(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3375⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z6053 u21 21) u85 85),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1432 32),Z7325,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2405 48),Z3641⟩,⟨⟨(R Z695 u46 46),Z6799,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u96 Z1604 96),Z7480,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u119 Z2817 119),Z3873⟩,⟨⟨(R Z1014 u52 52),Z6962,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1901,Z7587,Z1901,Z1901⟩,Z3105,Z4254⟩⟩,⟨⟨⟨Z277,Z4656,Z277,Z277⟩,⟨Z1337,(R (R Z7107 u21 21) u85 85),Z1337,Z1337⟩,⟨Z2235,Z7733,Z2235,Z2235⟩,Z3434⟩,⟨⟨Z530,(R (R Z6463 u21 21) u85 85),Z530,Z530⟩,⟨Z1479,Z7354,Z1479,Z1479⟩,(R u116 (R u113 Z2551 113) 116),Z3697⟩,⟨⟨Z748,(R (R Z6821 u21 21) u85 85),Z748,Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7503 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2866 u52 52),Z4030⟩,⟨⟨(R u116 Z1035 116),Z6983,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1956,Z7610,Z1956,Z1956⟩,Z3158,Z4338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4354,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1114,Z6994,Z1114,Z1114⟩,⟨(R u110 Z1968 110),Z7617,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R Z3184 u46 46)⟩,⟨⟨(R Z294 u66 66),Z4686,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u74 Z1343 74),(R (R Z7113 u21 21) u85 85),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2241 u111 111),Z7747,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3446⟩,⟨⟨(R Z535 u9 9),(R (R Z6489 u21 21) u85 85),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1502,Z7370,Z1502,Z1502⟩,(R u113 Z2556 113),Z3706⟩,⟨⟨Z767,(R (R Z6828 u21 21) u85 85),Z767,Z767⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7510 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2946,Z4052⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4450,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1174 u21 21) u55 55),Z7030,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u48 Z2038 48),(R (R Z7649 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z329,Z4806,Z329,Z329⟩,⟨Z1389,Z7147,Z1389,Z1389⟩,⟨Z2315,Z7798,Z2315,Z2315⟩,Z3496⟩,⟨⟨Z599,Z6735,Z599,Z599⟩,⟨(R u32 Z1533 32),Z7420,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u116 (R Z2675 u115 115) 116),Z3810⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6860,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u51 Z1782 51),Z7537,(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R Z2997 u121 121),Z4134⟩⟩,⟨⟨⟨Z187,Z4530,Z187,Z187⟩,⟨(R u96 Z1229 96),Z7068,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R (R Z7671 u21 21) u85 85),Z2136,Z2136⟩,Z3333⟩,⟨⟨Z374,Z5247,Z374,Z374⟩,⟨Z1408,(R (R Z7308 u21 21) u85 85),Z1408,Z1408⟩,(R u112 (R u110 Z2378 110) 112),Z3615⟩,⟨⟨Z658,Z6778,Z658,Z658⟩,⟨(R u32 Z1575 32),Z7448,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2755 u50 50) u53 53),Z3860⟩,⟨⟨(R Z957 u17 17),Z6949,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1848,(R (R Z7569 u21 21) u85 85),Z1848,Z1848⟩,(R Z3050 u115 115),Z4186⟩⟩,⟨⟨⟨Z262,Z4600,Z262,Z262⟩,⟨(R (R Z1304 u73 73) u121 121),Z7093,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,⟨Z2191,Z7698,Z2191,Z2191⟩,Z3385⟩,⟨⟨(R u74 Z504 74),(R (R Z6301 u21 21) u85 85),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1450 96),(R (R Z7335 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2410 48),Z3656⟩,⟨⟨Z705,(R (R Z6806 u21 21) u85 85),Z705,Z705⟩,⟨(R u32 Z1642 32),Z7490,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u119 Z2829 119),Z3878⟩,⟨⟨Z1021,Z6970,Z1021,Z1021⟩,⟨Z1924,Z7595,Z1924,Z1924⟩,(R (R Z3126 u53 53) u57 57),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4378,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z7000,Z1138,Z1138⟩,⟨Z1981,(R (R Z7633 u21 21) u85 85),Z1981,Z1981⟩,Z3193⟩,⟨⟨Z300,Z4698,Z300,Z300⟩,⟨(R u74 Z1352 74),Z7119,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2253 48),Z7762,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3452⟩,⟨⟨Z545,Z6707,Z545,Z545⟩,⟨Z1511,Z7397,Z1511,Z1511⟩,(R u51 (R u49 Z2590 49) 51),Z3716⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6836,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1749,Z7515,Z1749,Z1749⟩,(R (R Z2967 u50 50) u57 57),Z4070⟩⟩,⟨⟨⟨Z141,Z4470,Z141,Z141⟩,⟨Z1191,Z7053,Z1191,Z1191⟩,⟨(R u48 Z2050 48),(R (R Z7653 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z336,Z4916,Z336,Z336⟩,⟨Z1396,Z7155,Z1396,Z1396⟩,⟨(R u110 Z2328 110),Z7809,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3536⟩,⟨⟨Z621,Z6740,Z621,Z621⟩,⟨(R u96 Z1547 96),(R (R Z7425 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u116 (R Z2679 u115 115) 116),Z3823⟩,⟨⟨(R Z930 u66 66),Z6887,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1787 u33 33),Z7543,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u51 Z3008 51),Z4144⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4542,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z7073,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2162 u10 10) u46 46),(R (R Z7681 u21 21) u85 85),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,Z3351⟩,⟨⟨Z379,Z5476,Z379,Z379⟩,⟨Z1412,Z7313,Z1412,Z1412⟩,(R u112 (R u110 Z2388 110) 112),Z3619⟩,⟨⟨(R Z665 u73 73),Z6792,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1580 32),Z7454,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2776,Z3865⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z6954,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1871,(R (R Z7575 u21 21) u85 85),Z1871,Z1871⟩,Z3075,Z4210⟩⟩,⟨⟨⟨Z267,Z4614,Z267,Z267⟩,⟨Z1309,Z7098,Z1309,Z1309⟩,⟨Z2204,Z7709,Z2204,Z2204⟩,Z3422⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6413,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1457 96),(R (R Z7341 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2509 113),Z3665⟩,⟨⟨(R u110 (R u74 Z715 74) 110),Z6810,(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨(R u96 Z1648 96),Z7494,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u119 (R Z2836 u115 115) 119),Z3974⟩,⟨⟨(R u116 Z1025 116),(R (R Z6974 u21 21) u85 85),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1934,Z7600,Z1934,Z1934⟩,Z3135,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4406,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u85 85),Z7006,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2002 u55 55),(R (R Z7638 u21 21) u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R Z3206 u128 128)⟩,⟨⟨Z318,Z4716,Z318,Z318⟩,⟨Z1362,Z7130,Z1362,Z1362⟩,⟨(R u48 Z2261 48),Z7774,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3458⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z6719 u21 21) u85 85),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1517 u85 85),Z7406,(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u116 Z2667 116),Z3756⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6840,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1763 u66 66),Z7524,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2984,Z4086⟩⟩,⟨⟨⟨Z163,Z4490,Z163,Z163⟩,⟨(R Z1195 u85 85),Z7057,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7659 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3321⟩,⟨⟨(R Z347 u67 67),Z4934,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1400,Z7166,Z1400,Z1400⟩,⟨Z2338,Z7825,Z2338,Z2338⟩,Z3557⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6764,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z7431 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u119 (R u113 Z2718 113) 119),Z3831⟩,⟨⟨Z936,Z6927,Z936,Z936⟩,⟨(R (R Z1815 u67 67) u115 115),Z7550,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u51 Z3019 51),Z4158⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4556,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1245 96),Z7082,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2170,Z7688,Z2170,Z2170⟩,Z3357⟩,⟨⟨Z391,Z5537,Z391,Z391⟩,⟨(R u32 Z1420 32),(R (R Z7320 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2402 48),Z3635⟩,⟨⟨(R Z670 u73 73),Z6796,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1601 96),Z7466,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2785,Z3870⟩,⟨⟨Z991,(R (R Z6959 u21 21) u85 85),Z991,Z991⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7580,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u116 Z3087 116),Z4234⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4642,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1322,Z7104,Z1322,Z1322⟩,⟨Z2229,Z7716,Z2229,Z2229⟩,Z3430⟩,⟨⟨Z519,(R (R Z6457 u21 21) u85 85),Z519,Z519⟩,⟨Z1472,Z7348,Z1472,Z1472⟩,(R (R (R u113 Z2521 113) u115 115) u121 121),Z3674⟩,⟨⟨Z737,(R (R Z6818 u21 21) u85 85),Z737,Z737⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7500,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2862 u52 52) u55 55),Z4006⟩,⟨⟨(R u116 Z1030 116),(R (R Z6980 u21 21) u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1948 u46 46),Z7605,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z3153 u121 121),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4430,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1146 u85 85),Z7013,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u119 Z2022 119),(R (R Z7643 u21 21) u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z323 u5 5),Z4734,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1380,Z7140,Z1380,Z1380⟩,⟨Z2308,Z7790,Z2308,Z2308⟩,Z3489⟩,⟨⟨(R Z588 u10 10),Z6726,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1522 32),Z7413,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u116 Z2671 116),Z3761⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6851,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,Z7530,Z1772,Z1772⟩,(R Z2993 u121 121),Z4122⟩⟩,⟨⟨⟨Z167,Z4500,Z167,Z167⟩,⟨(R u32 Z1210 32),Z7063,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2131 u73 73),(R (R Z7665 u21 21) u85 85),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3326⟩,⟨⟨(R Z352 u67 67),Z5071,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1404,Z7302,Z1404,Z1404⟩,(R Z2347 u111 111),Z3566⟩,⟨⟨Z646,Z6768,Z646,Z646⟩,⟨(R u96 Z1561 96),Z7439,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2748,Z3848⟩,⟨⟨(R u51 Z945 51),Z6939,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1831,Z7565,Z1831,Z1831⟩,Z3044,Z4174⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4582,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7087,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u110 (R u74 Z2180 74) 110),Z7694,(R u110 (R u74 Z2180 74) 110),(R u110 (R u74 Z2180 74) 110)⟩,Z3378⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z6055 u21 21) u85 85),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1440 96),Z7330,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2406 48),Z3642⟩,⟨⟨(R (R Z697 u10 10) u46 46),Z6801,(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨(R u96 Z1605 96),Z7481,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u119 Z2821 119),Z3874⟩,⟨⟨Z1016,Z6964,Z1016,Z1016⟩,⟨Z1918,Z7588,Z1918,Z1918⟩,Z3108,Z4270⟩⟩,⟨⟨⟨Z287,Z4666,Z287,Z287⟩,⟨(R u74 Z1339 74),(R (R Z7108 u21 21) u85 85),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7734,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3437⟩,⟨⟨Z531,(R (R Z6465 u21 21) u85 85),Z531,Z531⟩,⟨Z1482,Z7355,Z1482,Z1482⟩,(R u116 (R u113 Z2552 113) 116),Z3699⟩,⟨⟨Z749,(R (R Z6822 u21 21) u85 85),Z749,Z749⟩,⟨Z1712,(R (R Z7504 u21 21) u85 85),Z1712,Z1712⟩,(R u119 (R u116 Z2867 116) 119),Z4032⟩,⟨⟨Z1036,Z6984,Z1036,Z1036⟩,⟨Z1957,Z7611,Z1957,Z1957⟩,Z3163,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4358,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,Z6996,Z1133,Z1133⟩,⟨(R u110 Z1970 110),Z7624,(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3189⟩,⟨⟨(R Z295 u66 66),Z4692,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u74 Z1347 74),(R (R Z7115 u21 21) u85 85),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2243 48),Z7752,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3447⟩,⟨⟨(R Z536 u9 9),Z6581,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1504,Z7374,Z1504,Z1504⟩,(R u113 Z2557 113),Z3708⟩,⟨⟨(R Z771 u80 80),Z6829,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7511 u21 21) u85 85),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2958,Z4054⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4452,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1180,Z7034,Z1180,Z1180⟩,⟨(R u48 Z2039 48),(R (R Z7650 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z330,Z4904,Z330,Z330⟩,⟨Z1390,Z7149,Z1390,Z1390⟩,⟨(R Z2319 u46 46),Z7800,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3500⟩,⟨⟨(R u74 Z605 74),(R (R Z6736 u21 21) u85 85),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1534 32),Z7422,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u116 (R Z2676 u115 115) 116),Z3813⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6868,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1783,Z7538,Z1783,Z1783⟩,Z2999,Z4136⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4534,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z7069,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2138,(R (R Z7672 u21 21) u85 85),Z2138,Z2138⟩,Z3335⟩,⟨⟨Z375,Z5265,Z375,Z375⟩,⟨Z1409,Z7310,Z1409,Z1409⟩,(R u112 (R u110 Z2385 110) 112),Z3616⟩,⟨⟨Z659,Z6780,Z659,Z659⟩,⟨(R u32 Z1576 32),Z7451,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2756 u50 50) u53 53),Z3861⟩,⟨⟨Z967,Z6950,Z967,Z967⟩,⟨(R u116 Z1854 116),(R (R Z7570 u21 21) u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z3051 u115 115) u121 121),Z4194⟩⟩,⟨⟨⟨Z263,Z4602,Z263,Z263⟩,⟨(R (R Z1305 u73 73) u121 121),(R (R Z7095 u21 21) u85 85),(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,⟨Z2200,Z7703,Z2200,Z2200⟩,Z3392⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z6353 u21 21) u85 85),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1451 96),(R (R Z7336 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2411 48),Z3660⟩,⟨⟨(R u110 Z706 110),Z6807,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u96 Z1643 96),Z7491,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u119 Z2833 119),Z3879⟩,⟨⟨(R u116 Z1022 116),(R (R Z6971 u21 21) u85 85),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1925,Z7596,Z1925,Z1925⟩,(R Z3128 u57 57),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4386,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,Z7001,Z1139,Z1139⟩,⟨Z1990,(R (R Z7634 u21 21) u85 85),Z1990,Z1990⟩,(R u110 Z3201 110)⟩,⟨⟨Z308,Z4702,Z308,Z308⟩,⟨(R u74 Z1353 74),Z7120,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2254 48),Z7768,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3454⟩,⟨⟨Z548,Z6713,Z548,Z548⟩,⟨(R Z1513 u85 85),(R (R Z7399 u21 21) u85 85),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u51 (R u49 Z2591 49) 51),Z3725⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6837,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1760 u66 66),Z7521,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R (R Z2968 u50 50) u57 57),Z4074⟩⟩,⟨⟨⟨Z151,Z4474,Z151,Z151⟩,⟨(R u119 Z1192 119),Z7054,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2083,(R (R Z7655 u21 21) u85 85),Z2083,Z2083⟩,Z3317⟩,⟨⟨Z340,Z4919,Z340,Z340⟩,⟨Z1397,Z7156,Z1397,Z1397⟩,⟨(R u110 Z2329 110),Z7815,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3542⟩,⟨⟨Z622,Z6743,Z622,Z622⟩,⟨(R u96 Z1548 96),(R (R Z7426 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u119 (R u113 Z2708 113) 119),Z3826⟩,⟨⟨(R Z932 u66 66),(R (R Z6889 u21 21) u85 85),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1796,Z7544,Z1796,Z1796⟩,Z3009,Z4146⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4546,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1241 96),Z7075,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u110 Z2167 110),(R (R Z7685 u21 21) u85 85),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3352⟩,⟨⟨Z380,Z5479,Z380,Z380⟩,⟨Z1413,Z7317,Z1413,Z1413⟩,(R u112 (R u110 Z2389 110) 112),Z3620⟩,⟨⟨(R Z666 u73 73),Z6793,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1582 32),Z7458,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2781,Z3866⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z6956,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1873,(R (R Z7576 u21 21) u85 85),Z1873,Z1873⟩,(R Z3077 u52 52),Z4212⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4618,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1311,Z7099,Z1311,Z1311⟩,⟨Z2205,Z7711,Z2205,Z2205⟩,Z3424⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6415,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),(R (R Z7342 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2510 113),Z3666⟩,⟨⟨(R u110 (R u74 Z716 74) 110),Z6815,(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R u96 Z1649 96),Z7496,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u119 (R Z2838 u115 115) 119),Z3976⟩,⟨⟨Z1027,(R (R Z6975 u21 21) u85 85),Z1027,Z1027⟩,⟨Z1936,Z7602,Z1936,Z1936⟩,Z3140,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4408,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u85 85),Z7008,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u119 Z2015 119),(R (R Z7640 u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3211⟩,⟨⟨Z320,Z4722,Z320,Z320⟩,⟨Z1374,Z7134,Z1374,Z1374⟩,⟨Z2266,Z7775,Z2266,Z2266⟩,Z3460⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6720,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1518 u85 85),Z7408,(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u116 Z2668 116),Z3758⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6841,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z7526,Z1765,Z1765⟩,Z2985,Z4100⟩⟩,⟨⟨⟨Z164,Z4492,Z164,Z164⟩,⟨Z1201,Z7059,Z1201,Z1201⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7660 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3323⟩,⟨⟨(R Z348 u67 67),Z4935,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1401,Z7170,Z1401,Z1401⟩,⟨Z2339,Z7832,Z2339,Z2339⟩,Z3559⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6765,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),(R (R Z7432 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u119 (R u113 Z2719 113) 119),Z3842⟩,⟨⟨Z941,Z6932,Z941,Z941⟩,⟨(R (R Z1817 u67 67) u115 115),Z7551,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3031,Z4162⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4562,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1247 96),(R (R Z7083 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2171 74),Z7689,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3359⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5745,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1425 32),Z7322,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2403 48),Z3637⟩,⟨⟨Z671,Z6797,Z671,Z671⟩,⟨(R u96 Z1602 96),Z7469,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u119 Z2815 119),Z3871⟩,⟨⟨Z992,Z6960,Z992,Z992⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7581,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u116 Z3093 116),Z4236⟩⟩,⟨⟨⟨Z275,Z4652,Z275,Z275⟩,⟨(R Z1333 u10 10),Z7105,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2230,Z7717,Z2230,Z2230⟩,Z3432⟩,⟨⟨Z522,(R (R Z6459 u21 21) u85 85),Z522,Z522⟩,⟨Z1476,Z7350,Z1476,Z1476⟩,(R u116 (R u113 Z2549 113) 116),Z3675⟩,⟨⟨Z739,(R (R Z6819 u21 21) u85 85),Z739,Z739⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7501 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2864 u55 55),Z4014⟩,⟨⟨(R u116 Z1031 116),(R (R Z6981 u21 21) u85 85),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1950 u46 46),Z7607,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z3156 u121 121),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4434,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z7014,Z1148,Z1148⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7644 u21 21) u85 85),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3250⟩,⟨⟨Z325,Z4738,Z325,Z325⟩,⟨Z1381,Z7142,Z1381,Z1381⟩,⟨Z2312,Z7794,Z2312,Z2312⟩,Z3491⟩,⟨⟨(R Z591 u10 10),Z6732,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1523 32),Z7415,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u116 Z2672 116),Z3763⟩,⟨⟨Z883,Z6853,Z883,Z883⟩,⟨(R u51 Z1773 51),Z7531,(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R Z2994 u121 121),Z4126⟩⟩,⟨⟨⟨Z184,Z4506,Z184,Z184⟩,⟨(R u32 Z1212 32),Z7065,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z7666 u21 21) u85 85),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3327⟩,⟨⟨Z353,Z5072,Z353,Z353⟩,⟨Z1405,Z7304,Z1405,Z1405⟩,(R u112 (R u110 Z2375 110) 112),Z3572⟩,⟨⟨Z647,Z6769,Z647,Z647⟩,⟨Z1572,Z7443,Z1572,Z1572⟩,Z2749,Z3849⟩,⟨⟨(R u51 Z946 51),Z6941,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1833,Z7566,Z1833,Z1833⟩,(R (R Z3046 u115 115) u121 121),Z4176⟩⟩,⟨⟨⟨Z247,Z4590,Z247,Z247⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7088,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u110 (R u74 Z2181 74) 110),Z7695,(R u110 (R u74 Z2181 74) 110),(R u110 (R u74 Z2181 74) 110)⟩,Z3380⟩,⟨⟨(R u74 Z497 74),(R (R Z6121 u21 21) u85 85),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1444 96),(R (R Z7332 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2407 48),Z3644⟩,⟨⟨(R u74 Z702 74),Z6803,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1606 96),Z7482,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u119 Z2822 119),Z3875⟩,⟨⟨Z1017,Z6966,Z1017,Z1017⟩,⟨Z1920,Z7589,Z1920,Z1920⟩,Z3109,Z4278⟩⟩,⟨⟨⟨Z288,Z4674,Z288,Z288⟩,⟨Z1340,(R (R Z7109 u21 21) u85 85),Z1340,Z1340⟩,⟨(R (R Z2237 u108 108) u111 111),Z7739,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3439⟩,⟨⟨Z532,(R (R Z6473 u21 21) u85 85),Z532,Z532⟩,⟨Z1485,Z7360,Z1485,Z1485⟩,(R u113 Z2553 113),Z3701⟩,⟨⟨Z761,(R (R Z6824 u21 21) u85 85),Z761,Z761⟩,⟨Z1723,(R (R Z7505 u21 21) u85 85),Z1723,Z1723⟩,(R u119 Z2870 119),Z4042⟩,⟨⟨Z1095,Z6987,Z1095,Z1095⟩,⟨(R u110 Z1958 110),Z7613,(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R Z3179 u46 46),Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4362,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1134,Z6998,Z1134,Z1134⟩,⟨(R Z1973 u104 104),Z7630,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u110 Z3190 110)⟩,⟨⟨(R Z296 u66 66),Z4694,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u74 Z1349 74),(R (R Z7116 u21 21) u85 85),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2247 48),Z7753,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3449⟩,⟨⟨(R Z538 u9 9),Z6645,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1505,Z7375,Z1505,Z1505⟩,(R u113 Z2558 113),Z3710⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6832,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1736 u33 33) u50 50),Z7512,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2959,Z4056⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4454,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u119 Z1181 119),Z7035,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2041 48),(R (R Z7651 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z334,Z4910,Z334,Z334⟩,⟨Z1394,Z7150,Z1394,Z1394⟩,⟨(R u110 Z2326 110),Z7801,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3505⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6738,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1535 32),(R (R Z7423 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u116 (R Z2677 u115 115) 116),Z3816⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6875,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u51 Z1784 51),Z7539,(R u51 Z1784 51),(R u51 Z1784 51)⟩,(R u51 Z3004 51),Z4138⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4536,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),(R (R Z7070 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2144,(R (R Z7679 u21 21) u85 85),Z2144,Z2144⟩,Z3337⟩,⟨⟨Z377,Z5266,Z377,Z377⟩,⟨Z1410,Z7311,Z1410,Z1410⟩,(R u112 (R u110 Z2386 110) 112),Z3617⟩,⟨⟨Z660,(R (R Z6781 u21 21) u85 85),Z660,Z660⟩,⟨(R u32 Z1577 32),Z7452,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2757 u50 50) u53 53),Z3863⟩,⟨⟨(R Z984 u115 115),Z6951,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u116 Z1860 116),(R (R Z7571 u21 21) u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3052,Z4202⟩⟩,⟨⟨⟨Z264,Z4606,Z264,Z264⟩,⟨(R (R Z1306 u73 73) u121 121),Z7096,(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,⟨Z2202,Z7705,Z2202,Z2202⟩,Z3395⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z6401 u21 21) u85 85),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1452 96),(R (R Z7338 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 (R Z2471 u46 46) 48),Z3661⟩,⟨⟨(R u110 Z707 110),Z6808,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u96 Z1644 96),Z7492,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u119 (R Z2834 u115 115) 119),Z3880⟩,⟨⟨Z1023,(R (R Z6972 u21 21) u85 85),Z1023,Z1023⟩,⟨Z1930,Z7597,Z1930,Z1930⟩,(R (R Z3130 u53 53) u57 57),Z4300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4400,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,Z7002,Z1140,Z1140⟩,⟨Z1992,(R (R Z7635 u21 21) u85 85),Z1992,Z1992⟩,Z3202⟩,⟨⟨Z309,Z4706,Z309,Z309⟩,⟨Z1355,Z7121,Z1355,Z1355⟩,⟨(R u48 Z2255 48),Z7769,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3455⟩,⟨⟨Z557,Z6717,Z557,Z557⟩,⟨(R Z1514 u85 85),Z7403,(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R (R (R u51 Z2600 51) u52 52) u55 55),Z3733⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6838,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1761 u66 66),Z7522,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R (R Z2970 u50 50) u57 57),Z4078⟩⟩,⟨⟨⟨Z160,Z4478,Z160,Z160⟩,⟨(R u119 Z1193 119),Z7055,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2084,(R (R Z7657 u21 21) u85 85),Z2084,Z2084⟩,Z3318⟩,⟨⟨Z341,Z4924,Z341,Z341⟩,⟨Z1398,Z7164,Z1398,Z1398⟩,⟨(R u110 Z2330 110),Z7816,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3553⟩,⟨⟨Z628,Z6745,Z628,Z628⟩,⟨(R u96 Z1549 96),(R (R Z7427 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2712 113),Z3829⟩,⟨⟨(R Z933 u66 66),Z6896,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1812 u115 115),Z7545,(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u51 Z3016 51),Z4150⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4550,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1242 96),Z7077,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u110 Z2168 110),(R (R Z7686 u21 21) u85 85),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3353⟩,⟨⟨Z382,Z5481,Z382,Z382⟩,⟨(R u32 Z1414 32),Z7318,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 (R u110 Z2390 110) 112),Z3632⟩,⟨⟨(R Z667 u73 73),(R (R Z6794 u21 21) u85 85),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1599 96),Z7460,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2782,Z3868⟩,⟨⟨Z989,Z6957,Z989,Z989⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7577 u21 21) u85 85),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R Z3078 u52 52),Z4218⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4628,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1312,Z7100,Z1312,Z1312⟩,⟨Z2209,Z7713,Z2209,Z2209⟩,Z3425⟩,⟨⟨Z512,(R (R Z6449 u21 21) u85 85),Z512,Z512⟩,⟨Z1463,Z7344,Z1463,Z1463⟩,(R u113 Z2516 113),Z3668⟩,⟨⟨Z724,Z6816,Z724,Z724⟩,⟨(R u96 Z1652 96),Z7498,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u119 (R Z2839 u115 115) 119),Z3978⟩,⟨⟨(R u116 Z1028 116),(R (R Z6977 u21 21) u85 85),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1937,Z7603,Z1937,Z1937⟩,Z3147,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4414,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u85 85),Z7009,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2016,(R (R Z7641 u21 21) u85 85),Z2016,Z2016⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z321 u5 5),Z4730,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1375,Z7135,Z1375,Z1375⟩,⟨Z2295,Z7780,Z2295,Z2295⟩,Z3465⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6721,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1519,Z7410,Z1519,Z1519⟩,(R u116 Z2669 116),Z3759⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6846,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,Z7528,Z1770,Z1770⟩,Z2988,Z4102⟩⟩,⟨⟨⟨Z165,Z4494,Z165,Z165⟩,⟨(R u32 Z1203 32),Z7060,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7662 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3324⟩,⟨⟨(R Z349 u67 67),Z5036,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1402,Z7172,Z1402,Z1402⟩,⟨Z2340,Z7847,Z2340,Z2340⟩,Z3560⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6766,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z7433 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2724 113),Z3845⟩,⟨⟨Z942,(R (R Z6934 u21 21) u85 85),Z942,Z942⟩,⟨Z1818,Z7560,Z1818,Z1818⟩,Z3032,Z4166⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4568,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z7085,Z1254,Z1254⟩,⟨(R u74 Z2172 74),Z7690,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3372⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z5981 u21 21) u85 85),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1431 32),Z7323,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2404 48),Z3639⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z6798,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u96 Z1603 96),Z7471,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u119 Z2816 119),Z3872⟩,⟨⟨Z1003,Z6961,Z1003,Z1003⟩,⟨Z1899,Z7583,Z1899,Z1899⟩,(R (R Z3101 u108 108) u128 128),Z4246⟩⟩,⟨⟨⟨Z276,Z4654,Z276,Z276⟩,⟨(R u74 Z1336 74),Z7106,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2231,Z7725,Z2231,Z2231⟩,Z3433⟩,⟨⟨Z529,(R (R Z6461 u21 21) u85 85),Z529,Z529⟩,⟨Z1478,Z7351,Z1478,Z1478⟩,(R u116 (R u113 Z2550 113) 116),Z3680⟩,⟨⟨Z747,(R (R Z6820 u21 21) u85 85),Z747,Z747⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7502 u21 21) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2865 u52 52) u55 55),Z4028⟩,⟨⟨(R u116 Z1034 116),Z6982,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u110 Z1955 110),Z7609,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R Z3157 u121 121),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4442,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z7017,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u48 Z2032 48),(R (R Z7645 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z326 u5 5),Z4744,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1385,Z7143,Z1385,Z1385⟩,⟨Z2313,Z7795,Z2313,Z2313⟩,Z3493⟩,⟨⟨(R u74 Z593 74),Z6733,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1531 32),Z7416,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u116 Z2673 116),Z3764⟩,⟨⟨Z894,Z6855,Z894,Z894⟩,⟨Z1774,Z7534,Z1774,Z1774⟩,(R Z2995 u121 121),Z4128⟩⟩,⟨⟨⟨Z185,Z4518,Z185,Z185⟩,⟨(R u32 Z1215 32),Z7066,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z7668 u21 21) u85 85),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3328⟩,⟨⟨Z354,Z5146,Z354,Z354⟩,⟨Z1406,Z7306,Z1406,Z1406⟩,(R u112 (R u110 Z2376 110) 112),Z3579⟩,⟨⟨Z648,Z6776,Z648,Z648⟩,⟨(R u32 Z1573 32),Z7445,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2750,Z3854⟩,⟨⟨(R u51 Z954 51),Z6946,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1843 u52 52),(R (R Z7567 u21 21) u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R (R Z3047 u115 115) u121 121),Z4178⟩⟩,⟨⟨⟨Z258,Z4594,Z258,Z258⟩,⟨Z1281,Z7090,Z1281,Z1281⟩,⟨(R u74 Z2182 74),Z7696,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3382⟩,⟨⟨(R u74 Z498 74),(R (R Z6245 u21 21) u85 85),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1445 96),(R (R Z7333 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2408 48),Z3647⟩,⟨⟨(R u74 Z703 74),Z6804,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1607 96),Z7487,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u119 Z2823 119),Z3876⟩,⟨⟨Z1018,Z6968,Z1018,Z1018⟩,⟨Z1922,Z7590,Z1922,Z1922⟩,Z3115,Z4282⟩⟩,⟨⟨⟨Z289,Z4676,Z289,Z289⟩,⟨(R u74 Z1341 74),(R (R Z7110 u21 21) u85 85),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7741,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3443⟩,⟨⟨(R Z533 u9 9),(R (R Z6481 u21 21) u85 85),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1498,Z7365,Z1498,Z1498⟩,(R u113 Z2554 113),Z3703⟩,⟨⟨Z762,(R (R Z6826 u21 21) u85 85),Z762,Z762⟩,⟨Z1725,(R (R Z7507 u21 21) u85 85),Z1725,Z1725⟩,(R u119 (R u116 Z2873 116) 119),Z4044⟩,⟨⟨Z1107,Z6992,Z1107,Z1107⟩,⟨(R u110 Z1959 110),Z7615,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R Z3181 u46 46),Z4350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33936 ok33936)
