import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s17000 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 945863679390810134) (lf 1335443) (lf 1335443)) (lf 94905178124558541550600218) (lf 132507192074417) (lf 1134999476013858856)) (node (node (lf 117110136316053) (lf 9224317877447106904090) (lf 117110136316053) (lf 117110136316053)) (lf 1630279) (lf 69827243729007) (lf 963882483530252364)) (node (node (lf 1026915284316102818) (lf 1107994367903711270) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 8929206032956583854226) (lf 3309875) (lf 108861046964236)) (node (node (lf 16174686381) (lf 15972810802) (lf 16174686381) (lf 16174686381)) (lf 1679517) (lf 3473789) (lf 81366679339028))) (node (node (node (lf 13423149208) (lf 1044950569250865174) (lf 13423149208) (lf 13423149208)) (lf 8389107741) (lf 139104933028021) (lf 918829992434565166)) (node (node (lf 12416393365) (lf 891802890870800420) (lf 12416393365) (lf 12416393365)) (lf 50033081294923) (lf 3252619) (lf 1080983768276009050)) (node (node (lf 128105521160357) (lf 16375513126) (lf 128105521160357) (lf 128105521160357)) (lf 14295802005) (lf 3244363) (lf 945833992576483342)) (node (node (lf 103915996881045) (lf 9224317900536851087428) (lf 103915996881045) (lf 103915996881045)) (lf 1925315) (lf 1134996725959720976) (lf 115458653700116))) (node (node (node (lf 43432789811215) (lf 84665214222362) (lf 43432789811215) (lf 43432789811215)) (lf 8523341855) (lf 2039929) (lf 981883685752750132)) (node (node (lf 15944730714125) (lf 9224317882944665042980) (lf 15944730714125) (lf 15944730714125)) (lf 112713566560397) (lf 3424537) (lf 9150548930943806783542)) (node (node (lf 846773498580074636) (lf 13153894442) (lf 846773498580074636) (lf 846773498580074636)) (lf 5973401685) (lf 3408225) (lf 1125977980355788814)) (node (node (lf 65424633159703) (lf 137452242026566) (lf 65424633159703) (lf 65424633159703)) (lf 1117024664621449416) (lf 774708756574732316) (lf 90162772344854))) (node (node (node (lf 11879456909) (lf 909811792090644506) (lf 11879456909) (lf 11879456909)) (lf 1548465) (lf 13946306040904549089338) (lf 981886984287633466)) (node (node (lf 86441664369572614550765582) (lf 108856349179942) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1071970524325265550) (lf 3260709) (lf 693631311784656908)) (node (node (lf 130854635831471) (lf 15972810794) (lf 130854635831471) (lf 130854635831471)) (lf 14698569883) (lf 3309941) (lf 81367216078868)) (node (node (lf 16711622839) (lf 137455329034356) (lf 16711622839) (lf 16711622839)) (lf 69826572574767) (lf 1144003926019784732) (lf 111055640805398)))) (node (node (node (node (lf 319503) (lf 945864778902454294) (lf 319503) (lf 319503)) (lf 137451705696443) (lf 16846332147) (lf 900814494413422636)) (node (node (lf 954862087250813074) (lf 9076870025646728658970) (lf 954862087250813074) (lf 954862087250813074)) (lf 113263121064130) (lf 140204578889967) (lf 1135019267223158860)) (node (node (lf 3154452519) (lf 1071967769371164710) (lf 3154452519) (lf 3154452519)) (lf 64327135158341) (lf 3375425) (lf 127552744914956)) (node (node (lf 32439284441139) (lf 7453376426261984362564) (lf 32439284441139) (lf 32439284441139)) (lf 6376087631) (lf 3383707) (lf 1098959680723795988))) (node (node (node (lf 42334217707533) (lf 15972810774) (lf 42334217707533) (lf 42334217707533)) (lf 12685058221) (lf 9150688575524852891828) (lf 981880387217866798)) (node (node (lf 50029859676187) (lf 891802890870865956) (lf 50029859676187) (lf 50029859676187)) (lf 120410416455883) (lf 3482023) (lf 1135039058432458864)) (node (node (lf 32438747504683) (lf 1108016358136594470) (lf 32438747504683) (lf 32438747504683)) (lf 1761367) (lf 3457357) (lf 1125977980355657742)) (node (node (lf 1098981675520925860) (lf 7748542346939895201862) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1089999767986520226) (lf 810737553325326360) (lf 738675003700232214))) (node (node (node (lf 113810124972175) (lf 10335076378) (lf 113810124972175) (lf 113810124972175)) (lf 17114325179) (lf 113643749955257345633878072) (lf 1144013272338382900)) (node (node (lf 10478020867438799912972) (lf 3355787302) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 1695823) (lf 3277083) (lf 1125984577425514522)) (node (node (lf 103365704188044) (lf 945864778902454314) (lf 103365704188044) (lf 103365704188044)) (lf 5973385241) (lf 3162467) (lf 9529868302)) (node (node (lf 16510337207) (lf 127556905664586) (lf 16510337207) (lf 16510337207)) (lf 1925227) (lf 819744752848519196) (lf 945846087204503574))) (node (node (node (lf 14161240211) (lf 1125984577425653786) (lf 14161240211) (lf 14161240211)) (lf 1630403) (lf 140204578660539) (lf 1116994973108994106)) (node (node (lf 104464276209806) (lf 134148203626534) (lf 104464276209806) (lf 104464276209806)) (lf 7583965261) (lf 3424553) (lf 90169349013516)) (node (node (lf 3288719405) (lf 891820483057057842) (lf 3288719405) (lf 3288719405)) (lf 138003407855819) (lf 3408249) (lf 945837291111366676)) (node (lf 12416524441) (lf 140203907735727) (lf 918823944785068062) (lf 130849266024470)))) (node (node (node (node (lf 581671) (lf 1126008766681628694) (lf 581671) (lf 581671)) (lf 4094124085) (lf 16846315731) (lf 954870334929666092)) (node (node (lf 3691192343) (lf 891802890870767652) (lf 3691192343) (lf 3691192343)) (lf 57729259987013) (lf 140204511772862) (lf 1135020366734786638)) (node (node (lf 1384489) (lf 14093533222) (lf 1384489) (lf 1384489)) (lf 12544308436063486623764) (lf 3506497) (lf 666610811652964366)) (node (node (lf 1482805) (lf 9224263857341322543172) (lf 1482805) (lf 1482805)) (lf 6376054815) (lf 878297594512916496) (lf 882786895388819476))) (node (node (node (lf 112710479126669) (lf 1108016358136594454) (lf 112710479126669) (lf 112710479126669)) (lf 16980091053) (lf 1684412239320891446) (lf 819754099167117364)) (node (node (lf 1270064576834289691) (lf 7748524313849688014884) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1053962173263995074) (lf 3375377) (lf 6641539521041959993372)) (node (node (lf 1342130966965370923) (lf 107756703334442) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 65426780905495) (lf 3227987) (lf 90169483231246)) (node (node (lf 1499191) (lf 9002920943954426413126) (lf 1499191) (lf 1499191)) (lf 16443547845) (lf 927848735823216664) (lf 882790193923571734))) (node (node (node (lf 113260302041231) (lf 882790193923702810) (lf 113260302041231) (lf 113260302041231)) (lf 12819226783) (lf 136905708339384) (lf 963877534855512118)) (node (node (lf 10537361549) (lf 115454224187430) (lf 10537361549) (lf 10537361549)) (lf 61028197523471) (lf 3391773) (lf 137447141163041)) (node (node (lf 61026049810471) (lf 1107994367903711274) (lf 61026049810471) (lf 61026049810471)) (lf 1794139) (lf 3309923) (lf 111060204470286)) (node (node (lf 3825639465) (lf 9076870052035007725642) (lf 3825639465) (lf 3825639465)) (lf 8255266891) (lf 918823944650850332) (lf 108856349081622))) (node (node (node (lf 46731190542357) (lf 9224254827052323602458) (lf 46731190542357) (lf 46731190542357)) (lf 1459212463857270853) (lf 2072701) (lf 918844288233209928)) (node (node (lf 270361) (lf 13153894438) (lf 270361) (lf 270361)) (lf 50033618231379) (lf 3309867) (lf 945832893065019404)) (node (node (lf 3288703017) (lf 945864778902454322) (lf 3288703017) (lf 3288703017)) (lf 1794261) (lf 3219847) (lf 1098959680723664916)) (node (lf 34638576115755) (lf 1080995317913600174) (lf 774711505823563816) (lf 108856349179926)))) (node (node (node (node (lf 13490266265) (lf 1071967769371164694) (lf 13490266265) (lf 13490266265)) (lf 4094074909) (lf 66528305913909) (lf 1135001675037114412)) (node (node (lf 5838921751) (lf 1071946878649942052) (lf 5838921751) (lf 5838921751)) (lf 15638012103) (lf 1056893) (lf 1117009268907638868)) (node (node (lf 10920724719606218145828) (lf 1126015363751493670) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14295916693) (lf 3293509) (lf 78067875889166)) (node (node (lf 64324987297813) (lf 115461874925636) (lf 64324987297813) (lf 64324987297813)) (lf 1925349) (lf 918823943845543952) (lf 9932521492))) (node (node (node (lf 112161729937549) (lf 7453223280784909303834) (lf 112161729937549) (lf 112161729937549)) (lf 4228341791) (lf 140204310192311) (lf 927840490224205876)) (node (node (lf 837756402579759250) (lf 7748542328248197529636) (lf 837756402579759250) (lf 837756402579759250)) (lf 42336231399437) (lf 3277077) (lf 8043591150937750011934)) (node (node (lf 26941055082509) (lf 137447141163050) (lf 26941055082509) (lf 26941055082509)) (lf 135254360342726) (lf 3424597) (lf 891790796242862094)) (node (node (lf 30239992635415) (lf 9002956972751445442630) (lf 30239992635415) (lf 30239992635415)) (lf 66528037642281) (lf 1134996726496591896) (lf 10334978070))) (node (node (node (lf 82209907429036952849072140) (lf 1098962979258712090) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1564861) (lf 69827377979451) (lf 927843788759089210)) (node (node (lf 1302559) (lf 134148203560998) (lf 1302559) (lf 1302559)) (lf 131405532717199) (lf 3522845) (lf 81373255860236)) (node (node (lf 91277957943850287122137102) (lf 1126010965704917034) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 67626072694811) (lf 3457393) (lf 693635708220522516)) (node (node (lf 8120639513) (lf 137453047332946) (lf 8120639513) (lf 8120639513)) (lf 16040943819) (lf 981874339434151964) (lf 130849265991702))) (node (node (node (lf 86321931657363) (lf 111061009776666) (lf 86321931657363) (lf 86321931657363)) (lf 954875284611965122) (lf 16980599029) (lf 927853684363739212)) (node (node (lf 29140078370853) (lf 909835981346619430) (lf 29140078370853) (lf 29140078370853)) (lf 185823505596499) (lf 3162419) (lf 945832893065084940)) (node (node (lf 11879702697) (lf 13556596786) (lf 11879702697) (lf 11879702697)) (lf 1745101) (lf 3375485) (lf 84672327663636)) (node (lf 32439015923739) (lf 13577380161132323209264) (lf 927848736896958504) (lf 130849266090006))))) (node (node (node (node (node (lf 1597587) (lf 13153894422) (lf 1597587) (lf 1597587)) (lf 138001394393243) (lf 16175186096) (lf 783720904101576748)) (node (node (lf 117110136348821) (lf 130852219371546) (lf 117110136348821) (lf 117110136348821)) (lf 5839069255) (lf 115457138711704186634616894) (lf 981896879892283468)) (node (node (lf 1026919682362613922) (lf 1126008766681628710) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 8929206034056095482002) (lf 3326259) (lf 9224263826554996965388)) (node (node (lf 11879653521) (lf 16375513138) (lf 11879653521) (lf 11879653521)) (lf 2072733) (lf 3506557) (lf 882786895388786708))) (node (node (node (lf 1155085) (lf 14093533206) (lf 1155085) (lf 1155085)) (lf 12685107381) (lf 136905641074869) (lf 927848737299611694)) (node (node (lf 12349284500) (lf 909817289648717860) (lf 12349284500) (lf 12349284500)) (lf 1486246156383649867) (lf 3318163) (lf 1117012565295038554)) (node (node (lf 15637749925) (lf 16509747238) (lf 15637749925) (lf 15637749925)) (lf 16443416725) (lf 3260747) (lf 9529638926)) (node (node (lf 134702859460773) (lf 134153572876356) (lf 134702859460773) (lf 134702859460773)) (lf 1925283) (lf 1135014318145765392) (lf 130851816718356))) (node (node (node (lf 43433863553039) (lf 882790193923670042) (lf 43433863553039) (lf 43433863553039)) (lf 12819325111) (lf 66528440393833) (lf 1080962877555081268)) (node (node (lf 85835946946058649289785356) (lf 130852890460196) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 13758980237) (lf 3490073) (lf 9396297740)) (node (node (lf 103365905588388) (lf 1071964470836232234) (lf 103365905588388) (lf 103365905588388)) (lf 5973401673) (lf 3440993) (lf 882783596853936142)) (node (node (lf 12752191671) (lf 9224471024023693590598) (lf 12752191671) (lf 12752191671)) (lf 1117024664621449384) (lf 783715955829489692) (lf 90163309215766))) (node (node (node (lf 96766755192972) (lf 945840589646479386) (lf 96766755192972) (lf 96766755192972)) (lf 1515697) (lf 140204713140459) (lf 981891933633462330)) (node (node (lf 105014032031887) (lf 111055640870950) (lf 105014032031887) (lf 105014032031887)) (lf 5436465229) (lf 3309861) (lf 7748326142271943819276)) (node (node (lf 130853696299150) (lf 16375513130) (lf 130853696299150) (lf 130853696299150)) (lf 16846119115) (lf 3211639) (lf 882786895388655636)) (node (node (lf 12416622761) (lf 9224480053213180903534) (lf 12416622761) (lf 12416622761)) (lf 62129856700463) (lf 774708756708950046) (lf 115454224187414)))) (node (node (node (node (lf 581647) (lf 1044943972181000214) (lf 581647) (lf 581647)) (lf 137451571470490) (lf 16443662547) (lf 918828892922937388)) (node (node (lf 954862087519248530) (lf 9224470999834437779482) (lf 954862087519248530) (lf 954862087519248530)) (lf 117661167575234) (lf 140204578889919) (lf 1144026466477916236)) (node (node (lf 3691323431) (lf 1107996566926999590) (lf 3691323431) (lf 3691323431)) (lf 46734814781461) (lf 3408193) (lf 134149814779916)) (node (node (lf 168228903354419) (lf 7748524331441874059332) (lf 168228903354419) (lf 168228903354419)) (lf 6376087583) (lf 3539327) (lf 1107966880112754708))) (node (node (node (lf 42334217805837) (lf 16375513110) (lf 42334217805837) (lf 42334217805837)) (lf 12685058205) (lf 9298262528114529304756) (lf 1080971124630487086)) (node (node (lf 50031738724379) (lf 11006263332) (lf 50031738724379) (lf 50031738724379)) (lf 8634058124478226456770) (lf 3514795) (lf 1135039060579942512)) (node (node (lf 58827831877675) (lf 1126030756914511910) (lf 58827831877675) (lf 58827831877675)) (lf 65426781003847) (lf 3359055) (lf 693632410490978318)) (node (node (lf 1098981675520925844) (lf 8560199086184591867974) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 16443580645) (lf 837759151089598488) (lf 84664945688598))) (node (node (node (lf 113811198713999) (lf 1071941381091803162) (lf 113811198713999) (lf 113811198713999)) (lf 12819292335) (lf 136905775554793) (lf 837769597188259894)) (node (node (lf 86322065875085) (lf 107756703268902) (lf 86322065875085) (lf 86322065875085)) (lf 61028197556295) (lf 3293467) (lf 1125984577896005658)) (node (node (lf 1433647) (lf 1044943972181000234) (lf 1433647) (lf 1433647)) (lf 8120901705) (lf 3195235) (lf 107761669537806)) (node (node (lf 1515577) (lf 130855440597066) (lf 1515577) (lf 1515577)) (lf 8255299691) (lf 878301993364799516) (lf 11006148630))) (node (node (node (lf 115459056894099) (lf 7453367395972985421850) (lf 115459056894099) (lf 115459056894099)) (lf 1663171) (lf 9372081034555501134042) (lf 1135009371618508858)) (node (node (lf 12751986830) (lf 891820483057057830) (lf 12751986830) (lf 12751986830)) (lf 5436448785) (lf 3506473) (lf 945832893064986636)) (node (node (lf 3288719401) (lf 945863679390810162) (lf 3288719401) (lf 3288719401)) (lf 138003407855771) (lf 3424633) (lf 1044916484389912596)) (node (lf 16711622825) (lf 132507191861423) (lf 963877533244899358) (lf 134148203560982)))) (node (node (node (node (lf 11342651537) (lf 945866977925742614) (lf 11342651537) (lf 11342651537)) (lf 4094124077) (lf 2007157) (lf 981879287706239020)) (node (node (lf 3691241495) (lf 909817289648685092) (lf 3691241495) (lf 3691241495)) (lf 12101532535098593321030) (lf 140204511707326) (lf 963886881576763476)) (node (node (lf 26940786663461) (lf 1071972167417741350) (lf 26940786663461) (lf 26940786663461)) (lf 12544308436063486509076) (lf 3522881) (lf 81373390077966)) (node (node (lf 29140480991253) (lf 7748542345840383574084) (lf 29140480991253) (lf 29140480991253)) (lf 8523603999) (lf 810737552788455440) (lf 9932455956))) (node (node (node (lf 112711552868493) (lf 1126030756914511894) (lf 112711552868493) (lf 112711552868493)) (lf 1564735) (lf 140204444672215) (lf 837768497676632116)) (node (node (lf 87421711769747) (lf 108862657576996) (lf 87421711769747) (lf 87421711769747)) (lf 1053962173398212802) (lf 3440913) (lf 6862999529118679597084)) (node (node (lf 1417261) (lf 108856349179946) (lf 1417261) (lf 1417261)) (lf 103367511432038939215151126) (lf 3277139) (lf 78068144455694)) (node (node (lf 31339772796967) (lf 9076707920249398837318) (lf 31339772796967) (lf 31339772796967)) (lf 16443547813) (lf 954870333587488792) (lf 891797393312530454))) (node (node (node (lf 113261375783055) (lf 891797393312661530) (lf 113261375783055) (lf 113261375783055)) (lf 17114325167) (lf 136905574121656) (lf 981884785264377910)) (node (node (lf 12684861595) (lf 127550328487974) (lf 12684861595) (lf 12684861595)) (lf 100949364644900102929465358) (lf 3440925) (lf 78074720927756)) (node (node (lf 61026049810447) (lf 1126008766681628714) (lf 61026049810447) (lf 61026049810447)) (lf 52232909905995) (lf 3342691) (lf 130851414065166)) (node (node (lf 3825639449) (lf 127557442535506) (lf 3825639449) (lf 3825639449)) (lf 8255266859) (lf 927831143905607708) (lf 111055640772630))) (node (node (node (lf 46732801187861) (lf 7453376403172240179226) (lf 46732801187861) (lf 46732801187861)) (lf 178125984563269) (lf 14020102025499227619388) (lf 927851487487967304)) (node (node (lf 270353) (lf 1071964470836232230) (lf 270353) (lf 270353)) (lf 1522266157846528083) (lf 3326251) (lf 9395585036)) (node (node (lf 7583703085) (lf 13288128562) (lf 7583703085) (lf 7583703085)) (lf 1794253) (lf 3244411) (lf 1107966880112623636)) (node (lf 67624193450035) (lf 1144046262788145326) (lf 810740302842593320) (lf 111055640870934)))) (node (node (node (node (lf 11275534480) (lf 1098989367538040854) (lf 11275534480) (lf 11275534480)) (lf 8389107765) (lf 68727329169461) (lf 1144008874291871788)) (node (node (lf 84628054252200188107210772) (lf 1098968476816818212) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 15638012101) (lf 1056889) (lf 1135023665269669972)) (node (node (lf 10920940896786848227366) (lf 15570108454) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 134704470319301) (lf 3342661) (lf 78068144324622)) (node (node (lf 101716973625493) (lf 8781596042767016542276) (lf 101716973625493) (lf 101716973625493)) (lf 1990885) (lf 927848735286345744) (lf 107762072190996))) (node (node (node (lf 112161730035853) (lf 7748371185964799000602) (lf 112161730035853) (lf 112161730035853)) (lf 8523341883) (lf 1144050661371822294) (lf 927848737702264884)) (node (node (lf 981871590655615122) (lf 111061680865316) (lf 981871590655615122) (lf 981871590655615122)) (lf 44535388872717) (lf 3293461) (lf 7527109346167288709164)) (node (node (lf 11068316686594672508940) (lf 891820483057057834) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 14430126278) (lf 3359063) (lf 909805195020779534)) (node (node (lf 65424633258023) (lf 9224317901636362715206) (lf 65424633258023) (lf 65424633258023)) (lf 136905372803241) (lf 734173611149213724) (lf 1071941381091704854))) (node (node (node (lf 10035389090458612408334) (lf 1107970178647670810) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 1564857) (lf 68727731871803) (lf 954865386523361338)) (node (node (lf 17044242358287) (lf 135247849406502) (lf 17044242358287) (lf 17044242358287)) (lf 131405532684431) (lf 3359007) (lf 9224038646573628030988)) (node (node (lf 131403519221903) (lf 14093533226) (lf 131403519221903) (lf 131403519221903)) (lf 67626072629275) (lf 3482023) (lf 738671705165316116)) (node (node (lf 12416639157) (lf 9224471030620763357266) (lf 12416639157) (lf 12416639157)) (lf 16846250187) (lf 1080953531236483100) (lf 135247849373718))) (node (node (node (lf 99516071190675) (lf 9002920919765170602010) (lf 99516071190675) (lf 99516071190675)) (lf 1026932878649893058) (lf 16980549821) (lf 927853686511222860)) (node (node (lf 160531650773029) (lf 945864778902454310) (lf 160531650773029) (lf 160531650773029)) (lf 118211795902611) (lf 3195187) (lf 9395650572)) (node (node (lf 11879702673) (lf 1126010965704917042) (lf 11879702673) (lf 11879702673)) (lf 2072789) (lf 3391869) (lf 9224065672569438814228)) (node (lf 67623924949035) (lf 13577380161132323012656) (lf 954855490918711336) (lf 137447141163030))))) (node (node (node (node (node (lf 13020446866) (lf 1126007667169984534) (lf 13020446866) (lf 13020446866)) (lf 138001528610971) (lf 16175136944) (lf 810742501865848876)) (node (node (lf 810733705035423890) (lf 134150754304026) (lf 810733705035423890) (lf 810733705035423890)) (lf 5839118407) (lf 115457138711704186097745982) (lf 1080976071694614604)) (node (node (lf 1026919682631049378) (lf 945866977925742630) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1744981) (lf 3359035) (lf 111060070252556)) (node (node (lf 16174686377) (lf 16778215474) (lf 16174686377) (lf 16174686377)) (lf 1135026967093543068) (lf 3539325) (lf 945837291111497748))) (node (node (node (lf 24740957921293) (lf 1126015363751493654) (lf 24740957921293) (lf 24740957921293)) (lf 12685107373) (lf 9298276040563618513108) (lf 954870335063883822)) (node (node (lf 1269787) (lf 11006197796) (lf 1269787) (lf 1269787)) (lf 1486246157188956235) (lf 3350935) (lf 1135026963804553306)) (node (node (lf 15637881001) (lf 16778215462) (lf 15637881001) (lf 15637881001)) (lf 134704470204565) (lf 3293515) (lf 1071934784021905422)) (node (node (lf 134702322458773) (lf 137452107808836) (lf 134702322458773) (lf 134702322458773)) (lf 1990851) (lf 734172511369134104) (lf 134150351650836))) (node (node (node (lf 43433863667727) (lf 909811792090546202) (lf 43433863667727) (lf 43433863667727)) (lf 12819325103) (lf 113643749955258445950812216) (lf 1116991674574110772)) (node (node (lf 10478020867438799962132) (lf 134151425392676) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 13758931085) (lf 3522841) (lf 134149076582422)) (node (node (lf 96768634421388) (lf 1126007667169984554) (lf 96768634421388) (lf 96768634421388)) (lf 5973401625) (lf 3514795) (lf 9529802766)) (node (node (lf 135252682408119) (lf 115462277578826) (lf 135252682408119) (lf 135252682408119)) (lf 1080992018976014504) (lf 878297595318222876) (lf 882795691481792534))) (node (node (node (lf 10403094675) (lf 10335174682) (lf 10403094675) (lf 10403094675)) (lf 104466222612656) (lf 140204713140411) (lf 1080966176089964602)) (node (node (lf 10671571086) (lf 115454224252966) (lf 10671571086) (lf 10671571086)) (lf 5436465225) (lf 3326245) (lf 84671790792716)) (node (node (lf 130854635823246) (lf 16778215466) (lf 130854635823246) (lf 130854635823246)) (lf 14698504347) (lf 3252619) (lf 891794094777614356)) (node (lf 12416622745) (lf 69826438094895) (lf 837759151492251678) (lf 127550328487958)))) (node (node (node (node (lf 319511) (lf 13288128534) (lf 319511) (lf 319511)) (lf 137451705688218) (lf 16846348531) (lf 927836092177694764)) (node (node (lf 954862087519273109) (lf 90162772361252) (lf 954862087519273109) (lf 954862087519273109)) (lf 117661570228418) (lf 140204310388927) (lf 954876383787122766)) (node (node (lf 3691372583) (lf 1126010965704917030) (lf 3691372583) (lf 3691372583)) (lf 64327135158293) (lf 3440961) (lf 137448349712396)) (node (node (lf 168229171789875) (lf 8781541999571487998020) (lf 168229171789875) (lf 168229171789875)) (lf 6376054863) (lf 734172510832263184) (lf 1125981278890672148))) (node (node (node (lf 1207006484530167821) (lf 16509747222) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 16980091061) (lf 2023543) (lf 1135002774548742190)) (node (node (lf 50031738740763) (lf 7305793448880598712356) (lf 50031738740763) (lf 50031738740763)) (lf 981897982156300482) (lf 3547567) (lf 1135043456478969976)) (node (node (lf 1342130966160048171) (lf 1108019656671526950) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 47834326425623) (lf 3539279) (lf 84671925010446)) (node (node (lf 1098979476296204436) (lf 111063962566726) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15638241477) (lf 878304192119652376) (lf 84665214124054))) (node (node (node (lf 113811198828687) (lf 1107970178647638042) (lf 113811198828687) (lf 113811198828687)) (lf 12819292319) (lf 1121531563521933496) (lf 918834390481076278)) (node (node (lf 10537361557) (lf 108856349114406) (lf 10537361557) (lf 10537361557)) (lf 43435743043599) (lf 3326235) (lf 107760797122602)) (node (node (lf 34637770743847) (lf 13288128554) (lf 34637770743847) (lf 34637770743847)) (lf 5973286937) (lf 3228003) (lf 8781532962685419290638)) (node (node (lf 3825655849) (lf 134153975529546) (lf 3825655849) (lf 3825655849)) (lf 7449960523) (lf 837759151358033948) (lf 1098968476816801814))) (node (node (node (lf 1220629) (lf 7748515301152875118618) (lf 1220629) (lf 1220629)) (lf 1728707) (lf 9372081034555501134010) (lf 1144016570873266234)) (node (node (lf 270367) (lf 909834881834975270) (lf 270367) (lf 270367)) (lf 7583965201) (lf 3244331) (lf 9395552268)) (node (node (lf 3288719377) (lf 13153894450) (lf 3288719377) (lf 3288719377)) (lf 138003407790235) (lf 3449251) (lf 9932292116)) (node (lf 16711622809) (lf 140203773255855) (lf 981874339568369694) (lf 135247849406486)))) (node (node (node (node (lf 13490135185) (lf 1044946171204288534) (lf 13490135185) (lf 13490135185)) (lf 4094124061) (lf 68727597867093) (lf 1080958479508570156)) (node (node (lf 5838725143) (lf 945846087204519972) (lf 5838725143) (lf 5838725143)) (lf 128106595147973) (lf 140204243271870) (lf 981901277938794580)) (node (node (lf 31338833174565) (lf 1098993765584617510) (lf 31338833174565) (lf 31338833174565)) (lf 14295916741) (lf 3547567) (lf 693632409685639182)) (node (node (lf 64324987412517) (lf 111063828348996) (lf 64324987412517) (lf 64324987412517)) (lf 12987084340326780502048) (lf 837759150552727568) (lf 1098959680723828756))) (node (node (node (lf 94568470151309) (lf 1126034055449444374) (lf 94568470151309) (lf 94568470151309)) (lf 4228341815) (lf 140204444672183) (lf 900818892459933748)) (node (node (lf 102815008792731) (lf 8781541981979301953572) (lf 102815008792731) (lf 102815008792731)) (lf 1679437) (lf 3457297) (lf 8043591149838238384156)) (node (node (lf 26941055131685) (lf 111055640870954) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038939215052822) (lf 3293523) (lf 78068681326606)) (node (node (lf 34638307680295) (lf 9224281872839343685702) (lf 34638307680295) (lf 34638307680295)) (lf 15369543845) (lf 963877532842246168) (lf 909811792090447894))) (node (node (node (lf 113261375897743) (lf 945840589646413850) (lf 113261375897743) (lf 113261375897743)) (lf 17114325151) (lf 2056315) (lf 1135007172595253302)) (node (node (lf 103914386137229) (lf 344102) (lf 103914386137229) (lf 103914386137229)) (lf 131405532717255) (lf 3473693) (lf 5682263784414951669772)) (node (node (lf 61026049777679) (lf 945866977925742634) (lf 61026049777679) (lf 61026049777679)) (lf 67626072694859) (lf 3285391) (lf 134149948997646)) (node (node (lf 8120639541) (lf 130855977467986) (lf 8120639541) (lf 8120639541)) (lf 7181262891) (lf 954852741669879836) (lf 115454224154646))) (node (node (node (lf 1243039680132481045) (lf 7748524308352129875994) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 178126521434181) (lf 1711438235534573628) (lf 963880284506996808)) (node (node (lf 1351843) (lf 1098986069003108390) (lf 1351843) (lf 1351843)) (lf 185823237144659) (lf 3457325) (lf 1125976880844193804)) (node (node (lf 7583703057) (lf 1098987168514752562) (lf 7583703057) (lf 7583703057)) (lf 2072795) (lf 3277179) (lf 693635709294297108)) (node (lf 34638576050203) (lf 1144045712696787118) (lf 837761900606865448) (lf 115454224252950)))) (node (node (node (node (lf 13423018128) (lf 1107996566926999574) (lf 13423018128) (lf 13423018128)) (lf 4094009373) (lf 1675405039931916340) (lf 810743601377476654)) (node (node (lf 10330573028833030774806) (lf 1107975676205776932) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 127556839325892) (lf 1056881) (lf 981902377450422358)) (node (node (lf 11879653541) (lf 1071984262045827110) (lf 11879653541) (lf 11879653541)) (lf 117112149942421) (lf 3539273) (lf 882783596853772302)) (node (node (lf 134702591025317) (lf 9002956971651933814852) (lf 134702591025317) (lf 134702591025317)) (lf 1876163) (lf 963877532305375248) (lf 108861583835156))) (node (node (node (lf 1171471) (lf 90170288537626) (lf 1171471) (lf 1171471)) (lf 4228309039) (lf 1117028513516011702) (lf 954862087988478004)) (node (node (lf 981886983818403986) (lf 9224281854147646013476) (lf 981886983818403986) (lf 981886983818403986)) (lf 1495239061920104460) (lf 3326229) (lf 8043618184630142189620)) (node (node (lf 97318390243469) (lf 909834881834975274) (lf 97318390243469) (lf 97318390243469)) (lf 16510542034) (lf 3539287) (lf 9529769998)) (node (node (lf 65424633258007) (lf 127556637229126) (lf 65424633258007) (lf 65424633258007)) (lf 132506789159081) (lf 756694358065217564) (lf 1107970178647539734))) (node (node (node (lf 9731956877) (lf 1125984577425588250) (lf 9731956877) (lf 9731956877)) (lf 1564849) (lf 69827243499579) (lf 954870335869190202)) (node (node (lf 86441664369572614550798358) (lf 137447141097510) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 130855776895174) (lf 3522847) (lf 76968632696844)) (node (node (lf 131404458745999) (lf 1071972167417741354) (lf 131404458745999) (lf 131404458745999)) (lf 14698569931) (lf 3506545) (lf 81366410772500)) (node (node (lf 12416639145) (lf 9224480037820018114642) (lf 12416639145) (lf 12416639145)) (lf 137454927306954) (lf 1116982328255512604) (lf 107756703268886))) (node (node (node (lf 117108525670547) (lf 115459056353306) (lf 117108525670547) (lf 117108525670547)) (lf 1026937276696404162) (lf 139105000128700) (lf 954875282128011340)) (node (node (lf 160532187643941) (lf 13288128550) (lf 160532187643941) (lf 160532187643941)) (lf 8929206034056162730178) (lf 3227955) (lf 1125976880844259340)) (node (node (lf 11879686313) (lf 14093533234) (lf 11879686313) (lf 11879686313)) (lf 1745053) (lf 3416479) (lf 738671705299648532)) (node (lf 67623924949019) (lf 111225898279995991730552880) (lf 954870334661230632) (lf 891820483057057814))))) (node (node (node (node (node (lf 188431) (lf 909835981346619414) (lf 188431) (lf 188431)) (lf 104466222637210) (lf 16577896691) (lf 837764099630121004)) (node (node (lf 954848893111279762) (lf 137449289236506) (lf 954848893111279762) (lf 954848893111279762)) (lf 118211393167559) (lf 115457138711701987074490430) (lf 1117004868713644108)) (node (node (lf 30239724216359) (lf 13556596774) (lf 30239724216359) (lf 30239724216359)) (lf 48933972369477) (lf 3350935) (lf 115458116829196)) (node (node (lf 16174686353) (lf 1126034055449444402) (lf 16174686353) (lf 16174686353)) (lf 6376087639) (lf 3359103) (lf 9932423188))) (node (node (node (lf 42333143965709) (lf 15570108438) (lf 42333143965709) (lf 42333143965709)) (lf 16980091067) (lf 9298276040563618513076) (lf 963877534318641198)) (node (node (lf 32437673631771) (lf 1125990074983727140) (lf 32437673631771) (lf 32437673631771)) (lf 1486246157188972619) (lf 3449251) (lf 1144034163059310682)) (node (node (lf 1044936280432255140) (lf 1099009158747635750) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 1098995421161226388) (lf 3342667) (lf 1098956382188781582)) (node (node (lf 846777897163456660) (lf 9224444001326417690692) (lf 846777897163456660) (lf 846777897163456660)) (lf 1990819) (lf 774708756306296856) (lf 137448886583316))) (node (node (node (lf 96217938927759) (lf 945840589646381082) (lf 96217938927759) (lf 96217938927759)) (lf 12819325087) (lf 113643749955258445145505848) (lf 1135006073083625524)) (node (node (lf 10478020867438799962124) (lf 137449960325156) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 112713499443340) (lf 3244315) (lf 84671052791834)) (node (node (lf 103365905588364) (lf 909835981346619434) (lf 103365905588364) (lf 103365905588364)) (lf 8120901717) (lf 3539297) (lf 945833992576712718)) (node (node (lf 16510288055) (lf 9224317903835385970762) (lf 16510288055) (lf 16510288055)) (lf 1117020815994978472) (lf 810737553593761820) (lf 891802890870751254))) (node (node (node (lf 14161191059) (lf 1098962979258777626) (lf 14161191059) (lf 14161191059)) (lf 1614019) (lf 140204578791611) (lf 1080971125435793466)) (node (node (lf 12751986842) (lf 409638) (lf 12751986842) (lf 12751986842)) (lf 5436448841) (lf 3326247) (lf 9224065668171392303116)) (node (node (lf 1450033) (lf 1126035154961088554) (lf 1450033) (lf 1450033)) (lf 16846119067) (lf 3277175) (lf 909808493555531796)) (node (lf 16711622837) (lf 140203907735759) (lf 878304192522305566) (lf 344086)))) (node (node (node (node (lf 581655) (lf 1107994367903711254) (lf 581655) (lf 581655)) (lf 1548349) (lf 16577880275) (lf 954857689941966892)) (node (node (lf 30238650343447) (lf 882795691481808932) (lf 30238650343447) (lf 30238650343447)) (lf 1646665) (lf 140204511772910) (lf 963883583041880142)) (node (node (lf 1324087980348211239) (lf 1044950569250865190) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 64327135043605) (lf 3473729) (lf 9224470992137856385036)) (node (node (lf 168229171806259) (lf 9002902928456405270596) (lf 168229171806259) (lf 168229171806259)) (lf 8523604055) (lf 774708755769425936) (lf 81367216242708))) (node (node (node (lf 95118293082253) (lf 16778215446) (lf 95118293082253) (lf 95118293082253)) (lf 12684992669) (lf 1684415537923153974) (lf 1135014320159031342)) (node (node (lf 1270064576834273307) (lf 107763145932836) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1053955576194228418) (lf 3178765) (lf 1144052854756982908)) (node (node (lf 1342130966965354539) (lf 1126035154961088550) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 65426781003799) (lf 3162451) (lf 738668406764765198)) (node (node (lf 1098981675319459988) (lf 8781560015069509140550) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15638241445) (lf 918823944382414872) (lf 84665750994966))) (node (node (node (lf 95668115996815) (lf 1125984577425555482) (lf 95668115996815) (lf 95668115996815)) (lf 17114325175) (lf 136905708437688) (lf 927848737836482614)) (node (node (lf 103914386186381) (lf 111055640805414) (lf 103914386186381) (lf 103914386186381)) (lf 61028197556239) (lf 3375389) (lf 344097)) (node (node (lf 25841409253391) (lf 1098987168514752554) (lf 25841409253391) (lf 25841409253391)) (lf 8120901657) (lf 3260771) (lf 108861181181966)) (node (node (lf 8120639543) (lf 137452510462026) (lf 8120639543) (lf 8120639543)) (lf 7449960491) (lf 900809546141335580) (lf 2818883606))) (node (node (node (lf 29139004497941) (lf 107762474844186) (lf 29139004497941) (lf 29139004497941)) (lf 46734412161093) (lf 9298289549712696230074) (lf 918844286085726280)) (node (node (lf 270365) (lf 945863679390810150) (lf 270365) (lf 270365)) (lf 1728595) (lf 3260715) (lf 1107962482066243596)) (node (node (lf 7583703087) (lf 909835981346619442) (lf 7583703087) (lf 7583703087)) (lf 1126020317460381850) (lf 3187075) (lf 1071938082556788756)) (node (lf 1531963) (lf 1144046262788374702) (lf 1134996726899245086) (lf 107756703334422)))) (node (node (node (node (lf 13490266257) (lf 13556596758) (lf 13490266257) (lf 13490266257)) (lf 8389107771) (lf 68727597867061) (lf 1116987276527599660)) (node (node (lf 47832447049751) (lf 11006165028) (lf 47832447049751) (lf 47832447049751)) (lf 13490512069) (lf 1056895) (lf 981901280086278228)) (node (node (lf 57727112241189) (lf 1108000964973576230) (lf 57727112241189) (lf 57727112241189)) (lf 16443416787) (lf 3178821) (lf 738668406630432782)) (node (node (lf 64324987412501) (lf 9224281871739832057924) (lf 64324987412501) (lf 64324987412501)) (lf 2900074) (lf 878304191582781456) (lf 1125981278890704916))) (node (node (node (lf 112160656195725) (lf 1126035154961088534) (lf 112160656195725) (lf 112160656195725)) (lf 4228341807) (lf 136905775308983) (lf 918833290969448500)) (node (node (lf 120409073901723) (lf 9224263839749136498724) (lf 120409073901723) (lf 120409073901723)) (lf 44535388921925) (lf 3490065) (lf 6862999530218191224862)) (node (node (lf 24741897609229) (lf 409642) (lf 24741897609229) (lf 24741897609229)) (lf 135804116164807) (lf 3342675) (lf 882783596853903374)) (node (node (lf 65425170161715) (lf 115462009143366) (lf 65425170161715) (lf 65425170161715)) (lf 1908841) (lf 981874339165716504) (lf 945840589646282774))) (node (node (node (lf 10035244966473436872716) (lf 10335109146) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 96718788214909369626001440) (lf 69827377979483) (lf 918836589504331834)) (node (node (lf 10537312397) (lf 130849266024486) (lf 10537312397) (lf 10537312397)) (lf 113813078204559) (lf 3490077) (lf 7453151215494289850380)) (node (node (lf 91277957943850287122169870) (lf 13556596778) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 50033349713947) (lf 3408241) (lf 137448483930126)) (node (node (lf 8120639529) (lf 134154512400466) (lf 8120639529) (lf 8120639529)) (lf 16846282987) (lf 963859940924637212) (lf 311318))) (node (node (node (lf 1243039680132513813) (lf 9224263834251578359834) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 178126521466949) (lf 1711438235534524476) (lf 981894680869027912)) (node (node (lf 1351717) (lf 1107993268392067110) (lf 1351717) (lf 1351717)) (lf 185823505580115) (lf 3359023) (lf 891789696731332620)) (node (node (lf 11879702701) (lf 1126008766681628722) (lf 11879702701) (lf 11879702701)) (lf 1794205) (lf 3342715) (lf 693635709831168020)) (node (lf 67624193450027) (lf 13577380161132323209296) (lf 918826693899681832) (lf 409622)))) (node (node (node (node (lf 13423149200) (lf 1126010965704917014) (lf 13423149200) (lf 13423149200)) (lf 8389107757) (lf 1675407238955171892) (lf 837765199141748782)) (node (node (lf 10330573028833030774804) (lf 1125990074983694372) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 1663051) (lf 3187075) (lf 1135024764781297750)) (node (node (lf 12416524453) (lf 15972810790) (lf 12416524453) (lf 12416524453)) (lf 16443416773) (lf 3162443) (lf 891790796242731022)) (node (node (lf 134702591025301) (lf 9076743947946906239044) (lf 134702591025301) (lf 134702591025301)) (lf 1876131) (lf 981874338628845584) (lf 111060607123476))) (node (node (node (lf 25840603766799) (lf 9224110711864247484442) (lf 25840603766799) (lf 25840603766799)) (lf 8523341879) (lf 1144050111280234678) (lf 963869287243235380)) (node (node (lf 1286173) (lf 115459727441956) (lf 1286173) (lf 1286173)) (lf 13758980293) (lf 3408153) (lf 9371783759039157452854)) (node (node (lf 103915460010125) (lf 945863679390810154) (lf 103915460010125) (lf 103915460010125)) (lf 135254360342726) (lf 3318163) (lf 1071934784022036494)) (node (node (lf 65425170161703) (lf 130855172161606) (lf 65425170161703) (lf 65425170161703)) (lf 136904835670185) (lf 878294296783290396) (lf 1125984577425457174))) (node (node (node (lf 97316511015053) (lf 891797393312727066) (lf 97316511015053) (lf 97316511015053)) (lf 1548473) (lf 13946297033705294348346) (lf 963872585778118714)) (node (node (lf 86441664369572614550798350) (lf 107756703334438) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 113813011087502) (lf 3178789) (lf 9395421196)) (node (node (lf 104465417232526) (lf 1126015363751493674) (lf 104465417232526) (lf 104465417232526)) (lf 16846119123) (lf 3277173) (lf 81366679207956)) (node (node (lf 12416639129) (lf 134156391448686) (lf 12416639129) (lf 12416639129)) (lf 1957999) (lf 1134996726765027356) (lf 108856349114390))) (node (node (node (lf 99516339658901) (lf 9002956948562189631514) (lf 99516339658901) (lf 99516339658901)) (lf 1026937276964839618) (lf 2089087) (lf 963882481382768716)) (node (node (lf 160532187676709) (lf 1071965570347876390) (lf 160532187676709) (lf 160532187676709)) (lf 8929188018558074372242) (lf 3277107) (lf 107761535320076)) (node (node (lf 11879686289) (lf 1126015363751493682) (lf 11879686289) (lf 11879686289)) (lf 2072781) (lf 3441021) (lf 90169885884436)) (node (lf 67623924883483) (lf 13577380161131920359472) (lf 981877088682983464) (lf 909834881834975254))))))
set_option maxRecDepth 524288 in
private def p17000 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f0a560c3c5078207ac2274abf832a062a55ec05d003d2aee512852506ae15ac17b82b5060a29d251fca3f072d2ae62a68a1509da280c5524ab786ae27ea559c20315652ad61da81049567081413245698ad215ec23942c5858a09fa558c1910319292e5258288955f15541538a71865229c2556c35705120a2c1648329054e290c2aa4aab85b60a22554c28f05920a22553c40908f211ba509ca1303152a960fc8aa3831a04bc0c881330209158e221854b8a96158c2184a7d91fa003c3eb4a79851e0a2253ac3b504fd29c61648a6294970b241514a3f944a0bd2514ca2905e927d603280cb017915b615189f504e1157e1ab81f9054e063c28185268ab70d5c153455586ae0be21a6c325076209fa149c34d0525030e07780c2813703c404d455181de28fa0b7c49d02dd151e24c8a748a7f126c5384515893a29f2283c0ef14f1125e0f18a4a8893126c22444478936111a063c0ef018d031607780c4819303bc0644483892e120a242c4970909015e0798056888b126c222405981e601621fcc49d07f10fde24e83f6813f03c404f409d81e20272239c49908e511de24c847688eb126423a43fb893a0fea26cc51509b1140e2838502899b141c26644bd8a0e12f2265c53f099512ee29f84ba8a53156c29444f58ab613d229cc56d0a71150e2aa855e8993155426444b98aaa12e21cbc551072d0e562a383948a83150c1ca45118a820e5212bc51104ad143e28782569543099c00240dd81da037206fc0ed01bd016e079805a81c303b40704a5f81ea297a543c0f3150d29ce24e8a7294a7099c529427b84ce09ea157c26b055d09e6133827884ff099c13f42ff84da0bfa17ec26d05f915ae1ea82a4851709a4145428984d20a22180c26d06010c0e1368302855709ac15542b384d60aca156c26b05590ac613582b0820303d4080410381ea040a082c0f502091576133855c89d315b4274451384ae0e542b585128a13142412b4a9f801a209a54ec2570a2a144a54dc0090e6113fe0c7813109df13bc27f4a99801a1f2a54bc00d0f912a5602e8038851b09a416d828c946704b408480fa8b130f441e9895682cb05540a988cc82c7058c12e816489ef162427b49ed89be03ea2bac35713ed159e2aa85668ae715542ba456f93da28ca26fc3970ade137a250c461094215ca549c3590a9d2a4609b812e946f118451b82f88a9f153c17c4a8f87a627ba546c1b914092a2e16482a68aa7154c1cb4a45806e02cc027451d87aa1342262c3d514890a4e04f82930a3a1312544c17f00c50ff624e83fc82df05bc1fd4a75844211d22aec3ad14e912d607782150156031204dc1d9069e0e5425a809a8a8b053451d451d8a2a147225bc55d0a8a12da543c17505da0162542c3ab075128d61d98a34895703bc11084ab14f129a60778a68950709a414b827a9473160c26bc54509ad137613483a8895b12b426e43ff94720ffa540c1ff025d12fe1a380ef03b201c425f4a7f81de12fe25f80c484fb0ed413e450d84ae027428684c18ada130252ac0ef01520e2c52a80c6898715142614a7d82de0ffa53dc065000929e611080c894e3105c538457180ba0b7a25ac4c10ada150a254c4a90969136e2c484da89f713ec2b1c5710ac50a0e141827494d729ac13a4a7781ea0ecc0814a75853609ea4f4c27714d603f22bec51704ed15262a4839689a30e5c4f482a2897f027c268857d097d1566254855894e705d417683fe94e3086c23b4a6f8ad215ee2be857a893f0e5c24f854894db146c27280fe94d7138c28cc53f0a31145e1cb85170adf15bc2a44a6984420314255c4d70956160c23b4a6780d20012532c257088e129c2864a6384d20a32530c26d0675297e1d7810294bb10241d44a5b84ce0dc41b9827e85530aa416f450b8a16095a4f5c39713d604b252cc26704f9295e13480048ad712b42a344a7894e15aa52ac39509a215f42a040c39492030a2c3c5890b0d23064608357117915960588531098f15942634a53875a09f2528c3bf08a5293e20683a8949b08a40d44a4b845205f41324a4989ae095c2558510948f090c10344ef8aaa13ba522c2a313fb27f40974a438a4214c251fc221147d14162c4850494830f5c1d44487892e121a51fc49904ae03242858a3d8afa134251dc49d07fa28e612b85590ab6143a51bc5310a7715942b945358b1214ea295c5890a55128e29a841f0946158251ac1a50209152e2a583969467053c09844f3859227da252c4a509e528c61ea82a713fa04c2273c4a509cd14862b28520945f0c2451144e5894a1392516c26b058209fa24fc49f09be03fa515c30905ee28a613b8a2793e614ba50ec18d143a0bda512c53f0a69153e2a7839694470e5c17b854f8a9e14ce2aa8532944307e45024a1f85f2063c50ec5350a7e140250dc1bb140b0e5c502818e9433030403b4a178376063a50ac54f072d284e07f84f9142315bc26f4a0f941628365028396941706540c644af8ade12ba4f4c9e90a4128260cb8a07872e0634502c54f1407155427f4a0193da04ba4ffc2b513f527de4fb82a693fb13c4292c53f0a4927ee4fb82a493f30f3c4f349f7894214824fac51f13e715bc28b49f180ba014a4f7c39713d604c2276c56509d91286250854d8a9a0e5a4f3c9e713db0e5c4f5c4ed13d315942a649e782a204c24f2c2870539) (q (ReplayFast.packedGroup 6 0x2e423dbc30b0f6e0a3c5bc4b6783fa254a59bcb3705ae2d9a229c1e108a51ebe3fa80690f5d1d863fa80670ec11ea63e480690f512f764ca83b51175200603488008ebf1f8c033875e90432084033876a977b2ef42a94bdb8ebe01943d6475d8eba01943d54bd9801a23525ebc00d12412f56033891097130f545c44bd3909201943c34bad83f22eb4277c4ef14152f4602e8ba0979f22ec1d989cc8f6f0c2c28b415989ee05623dacad713e11d663ac80670f6d0a161ab839713ee289414285548ecf1d9c03287b48edb1db40338822979b1dfc03388be975f2ebc3e54bcb904601a43dc49c993920ebc45d47598eb2029403487b6862314e41884b33904e0eac4154a19966628625e4cbc91079231645783b111891ede3b480650f6d2f261da886e978f22ac1da896c978b06644c14bc386160c243d24795832a064c3ca44cb8162132c2804bc18a0206325dfc197170d0db61b6846e977b13945dc4bbb86da0aca5dcc19301f92ede0c98792976b07f42b24bb380ba006a5d8c05d00692ebe1d9882a975b07e40974bab8f7201943b64ba98126287a2bbc5030aed2e9e18789d6974b096412e8ba382862e4a56bc05d15ae2a52599cb3304ed2e86051801a973f04cc54a4b9d801e2e6e00887d6973301744f8805104a2039a5cbc8b3172b003c3e54b93806a0e0401c4a4b8a3214945258272972314645128ae195c209d25c7c29900412e361148142971706a4115808696f7079c2294a4386ae290a3a8c1e5010d1af65bd87508d73035c04346b781ae00ea35ac3cf0aa51ace0fc85030132063a358c6b30d6a1ac405586b88d6b02b435a46b38d661af405486b6971307e45074b8783f206325c2c0fd161b2c342704b8386ae07e450e4b8186ae0a923abc75307961d5a5bccb7905152dfe006873c95f70f3457d4b7d86e20de41584b7b87aa1d1257dc3970a322de457d4b4996922c7a5bcc329147d1cbe50884f914151c5e38b872e96ef0a641454717801a1c5a57dcafb04e92dd60ca8b1096e700343914b71801a1efa521ca4305492dbe1aa83d114452db6220843c96d707f41ac8a1e8e3f003438f4721801a1c825b4c2d5055e2d9e1b982b294cb04cc01d41d981e207621ffc0f307fd157e0788a6486870f542af429381e20a4a172c2e506852cd61da8b348137126c04d405982ea01625a6c0f516992d961eb8a4e8873087c21c4a69893229a25b1c3b1064a29625b0c34f16792d7e0ef80a2963f0f6c58f4b5d84aa1242075c25501d52d6e0f680a2946b03d451a4b558636296202cc2ed00b212dc5aa450d82ee057a0ecc34f03b214325acc41107510ffe0ba82ed07fd1ad605386b48947065425182f493d70f3c4f54b5785b22d1a5aac17507f52d4e0fd83d314012d46091810087830eac22583c087870eac22583c296870d544fd4a6583b20d3c5324485872612122b4c56908912ce654e858508ed13fe0a884fe872b0dcc553438d8512298c147832916710d0e1a1838d072915965a183590ac92d3e182808a969b05143054b4b879e0e5a5a4c41104192d1e1ec82b284fb099c13e44b9826e286407f84b909c12d160dc8a1e940f064c50349fd8ad60f544fe40df8726090406f4473844211ca5a1c35905f1052614c8288828b0514130814887fb05d417683fc968309a413583e705b92cfe134826b05bd2cf60ec844496770d6417b413d827a04fc1324b3985ea289c13a4b3785ae0aba59ac269050e09ec1bc827c966712f428d4b31876a040a597c25501d1012e0bd804b00c52cb615c82729657047c0804b29823e040a593c1010452040a592c22302092aa61b48aa896470b3c1534b2182fa0894132456787a6159a58fc36905612c7621b8ad894a307ac52844398056031c51c8474849f093c21c8490963703d4002420d86e60de4180420b83f607fc3bb41af8416096410641ad835e097c0d64a8f83f62a3a58cc1fb140d2c5e160855c890b09042424b15832e2bfa589c0c7150e12a426a44f3865213cc5314b118372062a26fc4df01f92c3e1848274961b280c0c54b0b819600ea584c191160f032c032808a960b06f42a54b03894a04c2580c19515fd2b7e0cc80fc94db29b413940fb822204cc07d42f3944a1464184827515be0bca539ca73096e2a1a28bc51704e9159e0fd8a048a9f0d542a7442f88861204217856714292bfe506818a93d705444f549ed826e27b257ec22f028d13fe0fc84fe95f70a3c1454af98af6142a558cab102090dae1b5806915512bde008896891d7002c4754af58446081a579c1bd031d299e1368a6695e3100c1e1441f8612107a577c1bb03152bb6184878895d700343fe4ae986ae15341cb8521144a2aba573ca710aa92b960cd8102833b067453b4ae3860a0d4417b4abb957613c42808aa495c30bd456fc28f06520a2a56ec8fb001e1f5256dc41106be0c0256cc1e1089d2b5656a803683930a5c14541c78392096c0e34a1783f2285a56bc03702ee2b56117814295a706f45024a21837a2882568c06706320c02567c3b1159d292e1478a4a959f0c6c13f4aa988220c0a297c05f00690a8e4f9827284e30bd4298852f0a4227cc1518aa904e12a161eb8a8489a30b2c2684a4394860bda566c0d101752b2e18682f4950b10245424ac98536294a563c00d0f8d13fe0dd84fe958b00443e34ac38376) (ReplayFast.packedGroup 6 0xf245c78b3705aa1d5a274c521015e01dc0018001138e0f241d4840d001a241c00683d1124909c62818270823713a408d49c78f6e0a9a411c82312aa0f444af482387a60f544e342a7854e1486057800d12210a9e29082a70e920f2459b800100ee000c1e483a9081a02bc3abc0070ead1626411858912c9272e4e783cb1395208e1e983d5139d146e1848a0b0a06146a393c00d12c1148629080af00ee000c00082a716fe1c9c4b281fd151a2352393c00d0e2a2492153c0af054e148238acb11152513360fe8964854f2fb41ab800d000e0a9c26685030a761b160fc88d48a77063c04980b08a432fdc057438d910e01943d342f392b61c94488413186aa13cc2a740af90461f5c03b8003000204c45eb80a500d601b45f383a9080e02bc59b87490e2a0d6417983cb10510bce0048a2f0e4d02be17981fd015e0f4c1e887e0815f0d642a9854d145e1334290853b10361b140578b8085e7207c41a835706120bcc517838d17e60f540048a2697cf0f2439287e697af04c45eb4be587a20d545174bd7905e2eac3db83cb07a220a43a4881682631f5c03b800300022dfc5b2840d07520f2440b88290fce05445eb81f90262002425282a697af00040018077081a0ea41e487b717552f061ab890c975f2ebc41440af88be0ae425580ae975f0f2c4174b99879e0f5440c4b0d82fe2e32580c00d0fc5298e1bd842694bb2c345dc4a37837a2c023fcc2d714c51ca619b88248e2b002439447119036102440f458b801a1f82139c28914c60a3c19482728783112c1e083c7030a100a2b2c71500ca1c42289c7bd00ca1dca183c3070a2512b60038732890f0f5c52e423f807a0b5c531874906522cdc1e483db0fd220cc1ac81ff0ff228dc50d8a1f0aca08fc1c9848701c212b42c54b8f86160e3238dc0090e352dfe1ed8a4e8edf1dbc03287ba96d3112c21d49e783f2279a03dc123053201ec5b48b8e96f30d6c152407b8246297c03d8b8e96d32d6c1e34b5985b605225a5c1fb109d2cce16b8148960706e458a4afb849212520d1c1a302092b9e00687ae95af10ac21281e708a122563e4800d1129281e006881291af0294036806a8f5b003446b47a3801a24a23a4c3d916d115860fe8a8c897b003446d447187b62d62117c33700d501de5ce822f00ee20321b6c80900ce1d92095c7490012239a03bc077045e1fda03bc22f0f462eac1b68193140e09c4281818d031608d42728bb901fe05c418584bd00ea01dc10a8b790ac208bc0958b33083a126c0ec412b86da064c50382710a0606342728bb901fe08bc08b87cf02561eda20fc7ad00d21f8a1b6c22f0fce281c56b819716f201b4185838d04e2140c0c6836d07aa1eda1b6c561083e11c4177822f03de0e6c1cc806b0fce2d2c0fd836d05aa205a1b6c81906da20ca513c7e905b61c6a503c7a3045e2f2a3d1ca070f4608bc51387e714130f545744a078f462b9c0fc83d514121e8c57383d503f2281c56b4ae7845e1f9a56bc22f175d289e117876c8e47002439147a38f462f841178a198e4600243eb47a3845e205a392c1f9140a154c0868b0285f30024392427385f2289c13942718616146a117cbd9001a08bc13880670f0d08be3d1822f112d1ed61458a5108791e8e5ce88fd076628641388069124221244738007061e065c39e87b50f46247c3768a4b85b62e623dac3d51696154c25d87b4948b0f3c4e54a19973a23f44c0c90717c22586003873c9107001c39847b58a062faa3d1c2b914311cb61ea85528e270034473422f801a239c006872d0e2629f40338787000e1cf45f089070326029407b88d503f20f541178a4b178108be15a82b9045d1d561af831705f91cb6006827184e22442389c00d109209c403489108aeb0d5c2ba40918a36064c25e8503012115d61e68ae6845f1bb456b8a9500ba00dc027822f01ce09740a142718aea2f941c682c9000e2fa4138806d00ca1c4c1ab82f7001a2912389c38d0e5a0b6c57d888284e3003413846bd879a0f544b0427197ca15d41c68be9000e146c13886bd0e260b6c28184bd0eaa1e8c5f589808e27140c25e871317d61d223aacbfd0f0d1af61d987a50eaa2de416d8bf313bd15d613883b306122f5a138cbe9001a09c4151c3d511a909c61388be9000e2f9400682a3056a0ae45bf86bd0f6a15d41648a63065215545128bf28f6b003448f46bd85b61ed437642a786ae0a7c29b85270aaa0ca453182c9054e0f3435e83d5051a2582138c27100ca2f9a573cbf3144a2b9c4fb4be7801a2122588c6b30aa529162988521054e0f3439e82db123d09c65f2800717d20bbc0358bf9071a146c25e850316220f5413882b5057229145bc8bf50e920b6c5f34bf58122064c39882db17e6230a522c7130db22b5c02e8a4496232f945fc851b071a001c5f48bf516221d2416d898117fb0f343db4b118a0622940c98b1111a92fee006889697f30bbc03580a506162fde0068bd297eb00343c34bf3879a0e5a5f8ca390a8d2fa65f2800717d22fb25f7c3cf0f6d2fb6006890697d7065c048c0750122062a5f4cbe116fd1cb638980650e592f9e49b8b4b13012f965ce8be3801a23f25f0c399166d2f7e02e8036972307ec0c7456d802e0a22138c27106520a2c531828f059215b2570c29915590a8e5c08aad0a3e0a3c151451b8a6e146c5704b798616))) (q (q (ReplayFast.packedGroup 6 0x170430c8221060a06442098323084611dc3cf86170afe01d41a58aef094e2cf2078c37d06f20dc41bd83a316fa0c1407a80f1035a0c8418c808101ea06b4036803b032200040db85d90ba216942dc87050dda1bfc38386fb0de62e0c15b835306aa0034372809b0e1a02f42ee820303ce06a22dcc0f5068a04dc288c957057225021a2c8af057222ea0dbc0f5035a01b401d8191043a06dc251802b0d0616bc1a288bf11760d5c1aa8bf101890d16015821d026e23544ab894112b627a41ab811514520d1453f44a38dda003436f41b7843a03bc07a86890d4a16e401587050d861bfc38386e90e161bec47a82b706a6128c51e83450a2103c61d1837b06f20df401d837116fa0c140c8800108260c8c18b80f1041e088c55380bd036e1a1434486a50cd600ac481c0ab0dc91a1607a84770b06135c47a802b0d06195c1dcc81908b606fe09b8964836f000405e80f50bb2177c2e6881908b61e9c4b2870d0972221a078c4230646104c1bd837d01ea069c0e581e303ca076c1dc85df0bba16f42d285c90932087c23b817101e215fc2c28a9d094e2d840df81b711cd0ee607a8323034e076c0f18903062e108c20983a306f60de41be803b06e22df41828191043a246423b858309ae23d401586830d0e24542fb83b70772101434249198d12180432a802b02161bb248ac0f5034e096c0e581e50b5e0d3c2b4845508b6082432b490381ea098413181a691eb1c1438386fb0de62e0c0634175896a031430380a5048e2bd202dc17500b506ae130826303550c76033831d0a6d23364e68195117519c644081fb10c519be337867107510bfe1b882fe91830f3455b48b983222ad243ac41105f921ce19b81c890db04dc5d6486b832a2e122adc3cd0ab5211e0c98a5c908b0a54529412d87aa04b241dc08703220c144f4447d88fa0dd40b746bb875e2d421ebc3d70805085610e82150d75149e41d88730a4e26a241dc83b13760d6c43a483b86ae0d5443b45ad82f60fca2d5c5ab0b5a00122f3c5e50bce00123aaca6f0891047608e810089eb05f457e416f862e1d5209dc17309ea156409d815102dd1ade16186b6907302040514359907220ec1ab8359132d20ee4d0835b132520e6438886d06aa21aa40cc80f107e20ec1aa8838901f23041ad835911711ede495884b06b624223c2c7851232211c1ad89048f0b1e141ac835510891e165e0884e8f071e1447788f5061a1e0a3c2c7b715da1e123dbc30f061624523b7c0e7009d1d5e02480e48eab102c18042a585720a92399c24704111c5606b838483c3076c0f0842689a30f3426846bd835e082412380ba8d6710cc19e453784fe0dcc180427b94b20de413d4155928605544654531834a29da218c2d708611486208875487830eac1e043ff893a0ffa27ec6bd0a4111c61358470898f09ac5bf44ab893212aa0c7c3d3150103ee1d88b548163032c05c409581f62a52049c00f01262fb404a81f917b102661128206812b0d5c04a80b1098e13f4298818f0132155204ac0951751024e0498be3001a0f6c59b8960812714dc0068925001a13fc003871501261acc1e985528127024c5b547158eae1cca29bc537001a23341e987148eaf2cdc1d18a568e4b00344914307856e0c1a1e0c29907811416135800489f70f54392444183f21f9a218c3db1775062e2158425032211040c584fb08610806282820085070c2c141474586162dba391c7b300ca1d9238dc00d102113fe27f800f0fae004427fc4ff101a13fc5f147158fa21c544664711801a1fc229dca030a7515de1ab89588507152451f89f3050515b63ef83d3102114de00689028a4f0d644da451b8022203a289c00f11f913fe1778494895b1c9c50c44958122121e4738461801a1fda1ecc98507b625e2138c3570a6e149c557409184e2003404840af8aee1182048c09111ae02ba048c09117950abe0fc83cf15a502be057800d04e30244488423f879a0f544ae40af8eda0246048800d047e024405782af032620b41388aee8687095424a427387aa0f343f4413187a204c211fc091001a0f64048848703762eac1a18273047e2f9c17c87e1166e1c6a17cc3cf0e4908fe40c823f05f109ce5d58077000600041398be707521f840fc85670a361c421a1c1bb17560d0c3f34487812202bc3f685130e4a1c8c1ea881c87b302442568a98855f12b43e54091895a1f5c157830b0122225a16ac0030002121a157c8d50fae2f4c2b681bd065e0d0c5b580070ede241a049c093176909ce1ec82d5168e0abc1a882b504e513ce004874489d30f3c27f44ad8eae003427484f307922cdc3ab8749095a0f3c00387528eaf1f5c27484f30e470f2459b872289e713cc00687b70ead1dbe39e89250ebb0f6c59b475789e615b45e98a2111a915b6057892289e71edc03b84f28a4329144ab44e989d22fb429044e98a42003415184e88a43205c27483d50fcd13a6290800d09d1148648387b70a4213a22b2c2b90dd914860578bd311aa248c0de834289d31edc274434386ae07e41a18a71143d13a60578397144a148427485530a06129403b85130eba2f6c5778009032215940828103026627ac096876f02960b6c2b680528a4301dc3b38ab90fc113ce5d58ab90fcd13a62aa835709e502be0578520854f24941e5891e815f0a9c000800300ee13a45bf80af138e) (ReplayFast.packedGroup 6 0x6e432541c180da05cc012802b0b321a2403180150932070405281d7814e039c2f441c1874e0e8c1cf866f01de000406280ad09b202e41b08049051219e419d82e50cfd05ce38686fb03f61bca014c07501ea012c0d68001010e07940d48223041e09640408043073e17042ec85df0baa17341b98a5b093200ec2e881b7005202b41b0836502e500a60528028836f0e7c52d835f06c605ce2dc870b0dfe0c2438340ad81ea070441e40298ba2000404380ad03b2173c01485b90e1a07f437d40ad934a07f44b64029853e174400c85bd02e2039c2dd80ed047200540e1858d0b920bac01481cd057a14a42874075800203d402581ad010e07940d4822306a202f41d183a7010211bc1c28259015a05cc03a869b0cb602ac0db407583ca113c1d180f50352088c1d3808106a211bc0258001060201d433580ab038a221c178845d0d3e10cc357407583ca113c5bd83a301ea06a411183a701020d44237804b00020c0412c81d703b602a403a41db910e115c33684330cbe0bc443e41d7874e00041a883010156067c22d81c5109e0c244388845057e073e008852682e700041a880bd07460e9c23785df0b9a116c0eb8886815b000407a804b035a021c0f281a904460d4405e806d010202b40b985dd0bbe10542ea41738096020411180f307460e9c1a8846f00020c04107826104b2010c07780ab096a134c26b84a7036e1864356869b09360d1c443845d0d5e124421681c505e21a7c1278655039e08d412b844702e60edc20286a8838b19c442a41b788b6221a079c66b0cd2105432d40ad800203d402581ad010e07940d4822306a202f41d183a7010211bc1c2820f04c2096402180ad058603cc0cf86070cd619a432d8499068e06dc336845713c106de1d183510566124c16c83e700c603a433285950bca0bb40128a54833f02ac445885903f6219a079c3a3074e0d44237819e815b00041a880bd07460e9c2378301015a03cc0cfc5df0b9a116c4f040f3800202a40558074815b21ec43f835511150206025800101ea08b41c18081035a1d440d4408186ea0e8c1bf82b1074e012c0008301070608b4021819101ea104c21084790102069c036808701e606dc05680bb048e02f2056c58900760e7c13f80f5035e20643c28359038a07040cf85cd03b202b42e785bb0032093412885bd0b92041c2e1419f843a02ac32b86690cb600ac1a3819f019107160e285c083b3175413785d0836f0e9c025800106ea0c041bf8479008608b41c184130842020407a81a700da021c07983a30562082405e8785103209942c4803b032206dc2e085cd0382075e05680e70b7506de0db81c58c1e185c3038347096a067e0cf84d2836f06dc05581c18dca04dc42b419f894e067c26f41b7843a195c334865b00560d1c06484d309aa129c0cf85f5030606140bc85950cca187c175813a833f075c08b844881e7184c35186950d06176410e8347005603bc06484d309ae129c29c831304de19dc0cf820901e619820cfc49b046600642ff817103ae095a079c26502ce03cc0eb80190bfd03ce24d8257088a08d421681c50ca5020601d83a305620e9c000830104b6078c0f281db033e082405e80810c2616dc34a86830bb201c401586d8810300ec07a88190f0a02042e085dd0b7a16942e485cd093605c408b82350426157c0e081d881030e7c13f8359010203cc0db86870b5e085432b80ab097d06de01582b90b4e01c43cf40f38c1e00ac33e4081810203cc481865a81e70004038830b0b5602ac371409b804a009c30540818dae1b6c1ad86d4808703d4040804306fe0e0c10140818452012c00080f5035a293413181e50d720502021c22900960e9c1cf80f5084a079c0d3808106a2010c38a82f4808703d45c6804b04ea03d411483a7073e10940f381a700da020415d80f302fe05dc0be82f5073e0b1407783a700020d441808413074612ac34d86a90b4218b424e82ed01361a7c00f81b707e21a44029804307c61d4a0dbc9e50d520edc1e18a730672010c143869081e70e0415d85db0bbe126402585d501ea08a41d3839f084a079c0d3800101020d44180806d082605145c682c5006609740bb817d0b1a06dc2de80f305da026c2eb83110b9e0d141e1833c868b170c2c683a7074611444f284370866174c02985c908d6010c083874086230a3c00f42bb81ea06045c64081857602041c083730bb1020607a8229074e012c1cf842503ce069c17a80d701010aee07a8229074e012c1cf842503ce069c0368413017e0aec352837301020bd607a8144857702fc13a8229000203d428384d509ae05145c684a90b06020412e817f02ee060423983730b3e18a43508455150e082401e803f017a03a42f6427581ea008c0a2409b870e0bc41a083110a8101d607385e6809703d403a809b004605140254203810205120dbc45508b608242e640f187d6058204dc37d06f2128c040c0f5006e2c3401d407581ea0c7c19081ac809703c41be85c106f2182c013858f06e2184c01d800100ea0ae415088f1128218340258603029e1d2c02485e3017602a4437407581ea0e8c5be837901e2182c1a283710c260c140c8890712f2265415d80ff09c6138425d8519144a280c2a1827500ea06b44e6806d063202045ba89c50b4e107404d838705e901d61d1837b16fa25e4483837d01e2)) (q (ReplayFast.packedGroup 6 0x4e40ab8169034e0964076821f00ea00fc1b980f30cc2179422b838b015219b40638491099e10b421984350a6a197c32582f1012e0d0419941698052104c0b441578052104c0ab816980da12aa0abc00100ea00fc1b980f3017a0e9c040804b073e00a421281e701ea069c12c80e6827303b410f800100ea00fc1b980f3017a0e9c040804b073e00a421281e70826010c07a84730b06135c06380c900da01c40d382590272198405385ed01d22ec404dc09b0de904e600080ab16b616aa076c03f06e601d404080430c3204e407640f3800203ca09cc0430102186403a85c1044200fc1b98613074e012c1cf8029084a079c2098001074603d422a839508d611cc11182490b06069c10384d700da05d405d40ed800203b430380f384461af2076c6130b8200040f780af8156116c031c0bd16e2213a01fc0750102010c025839f04fe0e1401f80630c16181c05780ed03b20ae4079893712ca255c0fe836510ad03ce079898512f207fc1b2886481e707ec0fc888706ca273a076c36306ce038428881f910de0ae443c40e192da0ae44bc40af80860204031861900ea1704110803f0c0e012c307839f00760e9c0148425082605cc22a84730b06135c064806d00e22d6c2d3409b81361bf40fc86e6813707fc0fd86e080c700fc021808100ea00ec025838500c6177c344866b005605cc07083670159018e01f804300ea00ec0148413032203d410f80af0ba2195c031847702e6037c2c2809b03f604dc455409b81de087c24c80f511aa229449b813903e62a7408a81b31709018e01f80af0cae01d42e88191009602040148413008600ec1c2835100c611541af836306ce11cc2bc84f7015a029c2f48b2f007a038404d8599008e18840948169046e255c4ad88c102ad038637d81f90de502be1cf8043010201d401d804b070a09fc0c880af06be0d8c1b385b900ff1b9437d86f303f201fa057c02908260644025808100ea010c01d839f070a0d4401f806308fe09fc07680e10b9a00ac37d86f3031a0f4c05740e182e616e41b280ad01b307f40ff893680c7087c1d383a308da018c06c80e108ee160c26b80ed01e61784336802b02e503ce10f84590b9a00ac06386fb09960632076c0df0e1a00ac2e640e18cae1a2c22c80df81ea05cc0df88c6813f04dc4634063800202e403185d10cae1a2c2f48459014e221a031c0010172087c05684770af2161c26d80630bc216ec2e68393047611642428483124a2614274896480c700ac0b986ed0cda1794006839304820024070403f873e010c04080750076012c1c2827f0446027c0d7820906c20d9405b82330492090c12280f3007e177c2ea85d10bc217242dd85c30932087c1c980ed02d216e437f86fb0dda1c1438381b3060d00fe0798223013e0824122824904ba02040258075070a06bc05b80a501ea0e9c1cf8029084a079c0d3806d008600ec209821d018a133c26d8a690d5e17bc31680df007a00fc03185a081e7088c04f8081009601d40d780a501ea0e9c1cf8029084a079c0d3806d0086104c30c8a690b81027e11180430102012c03a83850052104c22a846906ce081c12e8247048a027c30c85c10c36178c30184730af2161c24283df07c2100c30a409f844602040258075070a0d9c10382450466291c1b18455000203d41d3839f005210940f381a7010e010c13f809f0b721744344864d0c4203bc10e8547013612640b485850b322a740e680130bed027e040804b00ea0e141b3836306be07bc021803b032201fe05686fb0de61bb4382870707aa00440c687010a0609c203ac3a70102012c1cf8029084a079c0218191074603d4115838106ee069c06680d700ea081c0d7824908d501d61d182b1073e09fc1d3846f00ea19843038657015a16e4382835b0e1901d61cf827f00ea18640b8817280eb0e8c1cf82b10b120e9c000830104fe03d403a81730b720ee4341407587460ac41d38001060203d4309849f103100a6040804300960e9c00083a301ea06b4036802904560e041bb80cd01ae01fc0d483010562096c0e581e703c6081c23780750c32184c2d3860f0c0e185c2f887851032116c1a48217082a045c2b4407587460e9c23782b1073e09fc079817302e201d42bf85b9098219f42d78349013d05c61d182b10b721a22079c39f04fe195c07985b90e1501d61d182b1042605cc2dc847508b61a0a014c0f5035a0204021804b074e00041d1808703ca06a4111807508de0dcc01d80290c321a6c0db86888053010c1d180f5009606b4000808703ca06a411183a7010201d4237837306ce00a4107825900da05c42c184d70a0e03140e0802b03ae195a0e0c607014e039c2f1417180ea11542a3802880eb00a403a80f5009606b4000808703ca06a4111820f04b20204021839f0382296c16286a5017a184c330849902e2167c0128172838300a403a80f5009606b4000808703ca06a41118259074e07041068373017a1a5433080e70bda029c0e28885061221ba0b8c0ef00da004c0e180e70bfe194c2f68171046a0734053825709ae03120e0c043007600a407a804b035a000404381e50352088c0e0860b0c1e181c0b980270b1e0054304826f03b326944a081fb12d9070602180810076012c1c2802901ea06b4000808703ca06a4111820f04c209640e0865700561bec37681c30dbe) (ReplayFast.packedGroup 6 0x18642e086070c260374055845b032621a2037c6330c0a04dc0b94047822a044c1b880250102011c32385c70c66088406c81f10185011e040837906e2044c08a806f000202f41d183a708de2df406e866b0b9a198432b821b01be0654023877710c221a418c835510c5011e2e680010152179c07480470212187a023c0f5008e00dc0a240df81de12640008477095629a42c28023004e02a454e85950bce053454480470c3d03760008371017a0e8c1d3846f0422030c0ca81f903f6222c191877a8187000405e83a3074e11bc06080c3093203642ec845b08ea1b4457c40d9893203bc285857b147a151c0ff80c48187177c35280ef015612d43638a4881030dc4089811500de000405e83a3074e11bc5be80250102191c2ef866b0d4a064c0cc80ab10c221a40cf8355062e218a040c115022600041b880bd06f2009424c807501de088404086330c8202ac22d854710d216140f88a9c8103126408b81150226064c0cc84770af216042c2852b0ab22a740a680c10cc2195c30f80810a1a05dc1ef803d07f21994078865907120b8c15082d2818307d40fb886880eb00041b880bd07462df401285c70b9a17640c9819908b625ec434898706ae0c5c4bf406f87460e9c237802504660bd4011806f00ea126406085c70b9a176410d81930332116c3688b388183126401280ef0442142c2bd8a3d08ee151c063819903fe18ca03ac001017a009432385df0cd61a9410c819301de02ac3638a49018d01be00080bd07460e9c237802500de191c2ef866b0d4a086405580c30d9607ec363406f800202f401284990aa2171c2e685d90436116c23a8585153a1b440fc86c880970094000808b009601bc03a863d032a1e6203ac06f004a0004045879900de012c01283a7073e10ac01481950c8e171c2f98221082a19140858631163a2b6421a863f085a19241a0838f032a00345098011026e0cd406484d90a7901be02580250002022c0cc864700de171a025c029004a012c03a85f30b7a01cc2fd4075804a00040458113022a01d4060864700e61a6a060c0ef004a126411084770b0a2a740608193036a18f4318807116be16a2060c3a7073e10ac4c1408182ee058203ac025074e0e7c21585c70326260a025c0250002022c0148025074e0e7c215800d0ee1010e07a86010b7a037c25580a503f2008c09b85f50be20894103825d028100fe11280bc80530094014803f0332191c2e38075060a0dc40258641014a12e405580430c6501d6036802500df18f420a80710c8a2d6c2d4404b804a191c1d3800107460de41b8864100de012c1b88379004a171c000822505ea008c02180bb00be1cca037c03b0c0a04dc376405f804a18dc323822108aa10e42a386050b060bd426b8023018d00fe014803f00be064c473405f804a191c2e3822108ee160c26b80c7004604dc17a8604809711bc31980bd08b6213a01fc029004a0e9c1cf80a5007e064c0fc85c70c660304021842b1241010e0d783a707460de41b8846b0492081c112803b0dd900fe0368025074e0e7c1d188e90856109c18b8b7d06e2239447183570bb219040378b5b0b6d00a601f8029004a00041d188e70f0e06540458319060a2df44888b83120d00fe07a8029007e051401286ed026e18140ca88e6807f0094011884911ce1e1c583803f06f2299201fc025032a191c2e382210192135c2c1854703f60f4c277812e80530094000878712420c8c045402580be036403a8001007e0dcc1d18029004a0e541118081074e11ac12482070176012c1cf842503de064402186ed0df6063427c8a1101fa045c06e87088087010c03a83a7007e0e8c0148025072a088c040804b073e10940f3837308d6092413280610069037e3008a690b790376564844b01d60b1c5ab834280bf037406c8075007e0dcc1d18029004a0e541118081074e11ac124804b073e10940f38265008603d4374803500be2a6a06ec0f5112d036607a80ed012e04dc04fc09f112d02b61ea8a0c813f03d454c409b801a1f0204bc8d500c700343f34025804a025c06c803f06e601d4031800101e602f407680230159025e03a803f06e603b40798063012e027c04d8023000202f42e680ad0cc2000405485e7014f0954073409b800202f42f086a70cda02ac22d809a813f025c03a803f06e603cc012845908ae1982012c0ed00c6000403a803f06e603cc05e83a7041a03d404d80a70cc2173401280a90b2a179c04f83a312be0d5c3ab82b312b1029e01180de813703d404d409780c6000403a803f06e603cc05e80ed010203d42ef866b0d4a02ac04b86af08ba026e42e8137107d025e040804b0d3600fc1b986a5000201d407980bd074e083433585df01560714178869f073e00a4359842480c7000403a803f06e603cc05e83a7041a0204025839f0052109404b85df0d3619ac35280ab038a018c178845d0d3e1acc357409780ea00fc1b980f30096026c04b865b0d2a02ac22d80628137000403a803f06e603cc05e83a7041a17342ec845b00c6026c16180a70aee257a053c1f91309018e0008075007e0dcc0798062812f03b410f803f06e60e9c040804b073e00a421281e701ea04e40ab8169034e09640b8845b08b217b43538239014e12440638433086a133c34e865309b60e4404b80dc82e303d41d3808100960e7c014842503ce)))) (q (q (q (ReplayFast.packedGroup 6 0xe041bb863704fe0ac428886f280530094013863d074e00041cf802912c610ac23c837f08f61e4c23e827f12b60c2c4a04029804a009c31e83a700020e7c01483010a6e0d7c1b081af0c6600ac18787750f2e07f43c7402b926225140fe885080530094013863d12b60c343c94027804a0de41bd837d06e218dc2e380270086181401d802b0de5009e32085c70c8e0e9c00083a30c6611bc05e80ab08b6217200bc01707020e8c1bb82b1074e0df40008301073e09fc0128383085603d40138073019a035c0a2805f032a23344eb870b110a04dc1ab8612804f005c1c083a306ee0ac41d3837d00020c041cf827f004a0e0c215863d0c82009c01480c717862e9a014c01707020e8c1bb82b1074e0df40008301004a03d406680d7028a181409b807e804f26644d18995061a0d5c3cd80cd10dd005e0128001073e03d4013804b0052011c03a808b0c7a02040be814502860b14112806f06e618dc01b80a3002e16a431a807104de1e6a040c025008e01d431e800101160e9c1cf804b005210ac32380270c0a04dc040820d0152275c38587a506160b144d140a98c7a0e7c20a864514a22964063830f061a2662040c39f04fe00ec37f870b061e1b6203ac04b0052009402386470442009c08883a316fa0de41b886370c8201bc0f780430c0a00ec09b813500ea02043858705054218e405784d509ae15642c1854708aa0d5422b80a90e0e192412c831509261bfc1ef83e7056e0fec32140af81921cbc56f407587462df4182822108260c5c23b858309ae23d2037c6410c8e0e9c00083a30c6611bc0574043874e0e8c11280a908d6092402140478002009403a8085009600a401383a301ea01bc0398b7d06f20dc418f80c1007600dc0be8143044a017455380bd008e064c09540c180be064c0604075809600a40138025074e0e7c1d18075018610ac191831f16fa0de405180c18f361e7c06086d88187012c0148027004a0e8c07a806f00e62df41bc83210146017c0ca88cd13461c2c060c13705722d32051c013006d01d601381e900da028a02fc6fb026e03845a6404b804e00942e3805f0096177c06083b707760ef42ee85cf069601d2060c02700be0614202407583aa14fc20b875480bf00942e3804b0bbe086c2ed8027074603d40378b7d06f20dc42e8805f0bb20ba412c826104be049c2ae83b700ea155c2bd847508ee116c0ca85cd01c20894040407587ee14541ef81610b8501be1d38001073e10ac045807280bf00942e3804b0bbe086c2ed80270002017c042808b064607a41b885d900de02a42e6845b130a06544f0406f8ba20ba42ef83a707461154237846b08ea0924037858080bf176c2e882e9004a171c02585df0436009c1d3839f074601cc209842b084e11dc1b881eb0b02017c237846b049201be5908265007617040bc81370b8604ec376405f86e20e8c5be8001015202f403a8046809700942e383a700020e7c1d1837506f60dfc18082b10bb2022c2ea827f018601cc23d80a9017a0d640238193061625f2013c025074e00041d180f5004e0dd41bd837f06020ac404580290b8e16f42ec80c301f207442e08231015202f42e687850422045c025805f0bb60ffc037858c80bf08c407a81810285012e0f880c080530e7c1bd837f04fe0094000808b074e0dd4180805f0c7a00a41308263009611e40638071014616a2063c79b17861e82025c375004a19041bd863d073e0dfc13f800101160e8c15883a7060202a405e863306b202ac025405f804a00041bd808b06ea030c02f82270151017e012800106f6022c0618375017a017a061c47900e701cc0c98bc480e71e640ca87a480bf0dec1bf83a306ea0ac4023819300e6261443281ff0cb5011e3bc879f0f4e0d6c105866080530e7c1bd837f04fe0094000808b07460dd415883a7060218f43208029017a18cc055804706b2012e338830b0ef1011e23c888510de0c3c3bc4029804a0dec31e800101160e9c1ba830106fe03d411380a908f2050c01d8605026e1b64385830d0e0d009e0128001074600a40258b7d06f20dc402380270c8e171c2f986370c8208840778113022a045c02f80c3035e02a405280bb044a00ec30281370e0a031c15084d5001218e425480570da601242c940c3804a191c24c83a7074611542358475049216042c28559153a053430e816107be0fa41fc864280bf00942e3825d04c202a4021c207014a017a013c04700960dc41bc83a316fa00a40218113022a045c07c80c30c32170430586130932086c07780dd0492036413080a9040e115405284750b06161426b8a9d018e0534013860302f6163a06ec6130c320e9c1d1861b08d6115c0d78985014a064c0ca8a6881b3086c24c824901b20f7c06e861507d20f9c301860d029e05341c482e305422a7429682d281bb0f7c10d82e907f228ec2ab814d0af6180c23b83ed032a1834150897881b3100c0b086150c060ba40a88544818703d411282f5006e01be0bf814280870e9c1d186010b7a086c021806f01020894054845508d611d41248583040e135c05280c68153000435e408180761bea037c023026e0bd42f8404780960dc40148025074e00041d1846f017a011c2f986010b7a17d42ff80ab08b621a4021c193032a010a023c00106e202f41d183a708de0de40128113022a011c01d806f01f2) (ReplayFast.packedGroup 6 0x26b20e0c3d503f20d5c11181c115c227e44c641c1838227e44ef4223881207e44fc8223137d0aee5ac894c84472b841e48222856f003440b414f9592053c2ae42b3801a207209bc0110e2103661d5829b01b104b615c8a2a81fb154c07e8afe8217064c5de810b15fd042609b83d50aa627b42528109025903f6272810b01f90ac65838ae313e90aae03b80030fd20a9e0e487ec85430b2c2ad429589fe2712143c00d100d0926208824884fb0f34570414f860a053a044c08506fa0222004c00916e509060088ac680e310441ed824100ee01c213cc01101e509d6008897084e313fc3e2425780d6087212ac0650461050645680930f8d0006008805f07b62cdc02f814104aa087400084ff03b1050612b805f0eba1d24004814113d61d4a12bc05f0eba13ca0f9c99f133613a449f407180e22aa4208836907b607ca12ac255136e00243ae872083e70dec23781f308d5095611d80771691093e00687de8427002438f4203860a080a095c213025507de196854e81f703ec0fb40df81be0f5a06ac0d5006909261af8ad08487102c11141c1832a0c2450e400180020702120c00109b908ee000847084730004263423780022a1211ac00114cd08ce0008a7a8463000452b422d80022a820f0c0010751025604a8abc82a300041d5826d149e112c206833702a210f4245846303c2070a101c9ff04fd07de0fb820284530f44195854e844f0ae42be400580020012087c129021d0236424800d0f7100660d28b6300320c940468a7484470004111420384060dcc56741f7866e0c6c0fb4073881e01ca111c3ab09b9087e0cd8b28843b00042824145828a00e210cc1fb0431086e004871c84330f4c2b7421780221f7a10ac1f91695084600888e2841f083c10884cd10ad08460fd81f9110d083e49b898503fe2192106c02b1429082e21d8453087d016e0fe818c80970d7402d804a818b0004062420186be21d20d5c1ab12662d9c42941ab835608040ff89768357217c0fd8876828f06ac114814684070c6c20582fc840307f40fc89528383070428241f78762102c56b837f159d07d6274894681f70a5407d41f38e920cdc57d41f181d605320edc747000e1fd20ecc0090e95075e1e9856283a3074436f41d580ee0e7c28241d1801e1c0203ac07700e907260008b6480eb0cdc03a41c584d229820c1c25d0305070603b82c1150505ee563889082ab01dc15f8a5b055901de0bd8155076a1f2c441817b00ee05541da81c10efe01945e48bc70f962f345ce88b317c222ec2ba835711860a344528897065207e45a241c182aa01dc0bd83b5178e07145ce88b303821cc45f088bb118a229444b83d5160507160aa83b502f61f2a0e0c15502f60ed40dfc0070f95060e0c1876e836f003440a417b82f6239c230817b82aa0ec40bd81c1124106c60dd884682f706fc0e2817b036e01b45e981b10d8a282a0d8c1bf038a05ec0aa81b700da1f5c5e98b9d11fa140451281c9065215544c0417b832a045c07e800d022e06545c281b1037605ec5d584e114061104505417b832a0e6c1868bb909c613845128543159610740bd882c838b05541d68a9f123506fe0aa83ad037e2a7c0e28195001a045c5c2876d179606ec03680a500d605545ce880d10e620b20e2c15507620706006882a837f2f540db407f80fe27120dbc78702aa0ec40db8a7d1242247c0df8911061a07041e788d4838328fc19481c8837f05540348849037e247c1e682a7120e0afc58f41bf82aa0ec449086c5141d06de5ce88fd02aa1f5c14b8aab12c1069e00687dc833f06ec435419980ca1ec20c2c3d307aa265a0aac18502a9061e46283b31345061603b817f801a200a0bdc32916d905d600687fe82e700343f7415580ee23c20a9c00d111d053e15a8a42811b0e040464139829e04e439b414f82aa053c0a988f282e305dc0bd8b9282d30a5c13d415787a22d0a00bc221002d038603280e082a3101c5b44071882201c203dc3af00f505160a2817d15a9053619d843e82831cc409b86d2827304e43a6413b837606f43ec413982a21d0a09ac1c30879005e00b8472804f009c09a8901065a245a09ac32f066223ea095c2010a11010e35580430b45045639587350e32024c39b40f580222022079c00d101103c60f2883881df01743b740bf819600d2016c4af13e600b413b80bf169d03a63b280e90ee503b63e687c3032e1d6a074c32b0ed10126134826b00920b7a070c0cb0109037e131844f073200a40c283c681bb148c264853a81b30c7c52c40cd88220c72064cb27028d031e1e98b18818b10441368a4081870f345914073866e01ca060c3ad15920de454140af80222532055c25904c2057a054c195026e284a051cb31004220e413e409f853a0082040cb8b011101fe40e8337100d01d61cd807385fe0c0a038c3690601016e18a805b04f20a1c5ce806f91fa017e006880c80b70bf41cd827e80970aac1cc827e80870ff425b8042808f061c2d6404385da016a015ca030a6615cc0c682f70836117a014c3991581009e3e887db06561f52012ca6b01fd000607a8001013d005e51c80c48003005c0138001004a0c8c0144025802e00940134001802e009c0008025976e24da000c017004e00941d38001073e022c1c1842b005324dc0ca8962804f0094000839f0746009c014808b01ae)) (q (ReplayFast.packedGroup 6 0x28dc44c4055808e2354014848f037a088c0e38215035e1afc03883d500a901c648484811219015610a8af30a021494121829f0f6e2a2c0a44029895a01c427e805500d200a41b5405594422122023c04700aa1fda03fc3d507a625ea02ac713008f04243a484ad05b60bbc1408097018a03ec05680dd027601fc41b83d503f627bc0a5805500a62d74023840507e504ee256828d06521d240dd813b102a075c40f413b87aa06ec256828d06522aac2a58297051e159c57f8805106a106428b40dd801a02b611a80c501f6025c08487d7042a1d2425680ad109a24b4497890b04060f4c1ad889d01ba060c18a8525027629d206ec7491216213406e88f6815b08543a481bd15e602b40fa40fb8182042404b80c50e92162407d800d142a280c41681bb142e2e443df40fb81f612b406087d7042a1d2411b884d11ee24bc485835b01bb03740d84237842a2b4a062c0c50211080e3a4890b07aa213443681b194961bba0a7c1b7114504ee15a814e821304243fb800d11ce0426084813b0fd21f64418823503761eec2b381f91066286c0388b98827708d4084813b0f7a1f6c17c87ec82771f5c3f384e90119042608487ad040606c43d1813b001a249c48e84430ace24ac1b58071065224241ea8b0483631eb40d88889125207e40dc8a050ace0f544f1807113a106c63d6813b001a06c403885671255080e06087a3046e1eb409d800d0363212c48481f907aa2812084c23504e20424101800d049224b442681b10d6a140c5df878b00ce0872124c00d048706f41e78a210ace213a101c00d048624b442686b50a062efc124878a821309c4084820311b6216c4b383cb0ac1080e1388109037a003410188dc821312f4006807111b2233c0de83cd162a04243c0427197b20304138410b837a0f3c2b3810b113d06c61e7892f109a242c0fe8a8f06b606c44fb42718e4a090e00682af109108de20584ad05ae2cdc1cc835d062e0ab41bf8ad6845f0f544e54223966612b206ec0dd0549080e1e588d311b610bc46c41f5919e159c48641d783ae206a0dfc1bf0e2d016e0c9805a832f065c44d41958efa06543c441f387aa25020e0c1fb13f1031606280770461022e045810309ea04120cdc19b14bd06de1ea83d1114d06c61f284a0833f0f541e8893883170ed40b441838a0213c40fd812f031a04cc45c407b80f608c20bac179030505be13887a880330064298404b857e012a058c0650161053e1e88b78801303dc004410b837a2bfc0c9878d0213019c11840f392c21f5a060c06906c205ba031c009152d017e03b816880130034004806302e9002602f800100c606dc00880c100c6002402f800d00da2084118880a8183018c230805f001a0b643b540638182018c06cc26d00090306031800d00120044118880880c7003400480630ebe018c0068009083e118446b8411022e2ee427280770006154c1e481e080c70034004876d001a045c2308193177213845018063018201a45c3808c81830024000881280c7118408b8bb909ca1cb2004c00d029e045c3fb82bd0012018c06083d5177a2eaa060c07700062f6c5de81b1054e09ca031c4fb06ae13fc03b87dd01820f3413982ab00c6067c3f540c18406288a031c07705a9002600880630212030400686df046203cc1ea810b0f3a0f542a982c50266002402e80d9017e03fa060c00d018104260088063021208c44a6417580be1f92031c00d0022000403140f3801a03ca0a8c0bf174103ce00880f2829f017c41340ff86ae0232079c2310fe1037e08b89ec81b30f544fd8553056a2e7c16240c184621f7a031c231100d017e008805f001a0304406405f81be017c046806908c2018c0798091001a2002031c0df00be0234032846102ea002427f806316b22baa031c4ff00c60f54006810b0ec5018e22a86cf12861b3407f879080bf11840ba80d900c60f540fc8b8900be00340a781511055053e50d882c81b3002406f817508c2053c0c580c112922e2406c89b88317053c0c58077171226dc048899d05aa062c5c48091133a0f040f9418b9292024449f414f83160304006814f0fbd062e27f8003031608dc15d83d517122b844c7418b8382250c13e893a82eb0004111817501be00040fa8011014a00040c5817501be0a544d68067056608bc5bb418b8002088c0c541f5811a01a4503418b82ea037c000818b011a01a414a418b82ea07d40c580df000206ec03b829500ce031427e8a1b15fe07e43ca422381820a620fac00112f1062e008800104460b8c12180df00020a54034808d050e05441598003046e102403b81bb03ea2ddc19482fb08f2062a0fac1f5135d0b8e00080df002213fc001823705c603641e0898885c70b8c27f82ef13120cf45bb424381be00040ba801104860304564831b1351090e22a829512de0f641214295852a264a0bac01100020b8c00080df09fe05d2171c0c1050d0a66008828680532d6414c802881ff0f3407f41b5802224ea0d9c01100bd04ae0658bde82270c1458440ff8326152450a8aff1422280c0da81b3177203fc0c6811302550b660c983d501f90b4e11889328597003436e42c784620a1a06fc011058d00a6208833715b60d7c0b7837b0596037c01442cb88d62bec23742c78462017a162c4e5094a28ca03fc07f05190af600082b6829f0f540a742238182) (ReplayFast.packedGroup 6 0x2cb44e9829101a626da09dc15701b20e5c28c801104ee034c18489c2815f271407b83970a3228945e780d9139e03dc1848b0f1676272414880af10f100ae00c80d900c604d42c4813b1332036400c89a506aa03dc00c8a15030e2f1c0fd802a826b25044ad89570262055c4b2412d83fe0d6c4fe40af801a0954403407f857200b203ec019034d018e057801100c6017c4ba4063802202bc06f818b00fa018c02f86f680c7036403f8062815f037c06c8011025a02bc09a80dd13b504d606c819b030a0ae40dc81fb06aa053c4fe81350a4506e606c805f1385066e02f89b0815f037c008812d015e03640cd41b793760954440419b81ba017c4dd40af81b20c2405783d500c62dbc02f8702825b04b402f894e825b04b402f8948825b0364184819b025a2dbc37a412d81b204b41aa835712a6095442e419b80be251a0c2c0dd0e1d037e00c801101be017c4b440df8022006406f805f131d037e06f8019030a017c4c54185803203640c2817f03f607cc00c805f131105fe00c80d900be264206fc01900be24ea06cc0df00cf019c06c40df82fe037c036819b036300343b0821c833705fc06f80110317017c4b8402d805a15220bfc18b02fe065e27f82308317037c09b417f803205fa098c2b90945037e0d980cd01be0486048821c81bf03341ed81b3166e00640ec40cd80be06ca023c4ff0fc500660238009003203341da802904810066023801901be000402f40df8032004402380a3801222ca00cc18b00220064388407d80be25ba00cc18b00fa028c06f8019076a087c2268011024204c40dd819b07aa26a44d889ab08860cfc0e38197100d066e1da821f089a25244a7894b08860cfc0e387df032f0cbc360412184ce08cc1da80110242093a098c95107aa26ca090c00d15721eca06fc04701be0ed411c40df81be004402f89b681bf037c1338047076a072400884fd0242066c02f806d001a1c8c11641218022003402f87de81bf00441338047076a072403684fd001a1f8455c8767058d01f61da81f4808f011c03e40a38242028a057c05f050d02a6008870280fb084c057819703ee01cc098807d07620c94516821101bd01f609881f700e602a403e821481bf06c406f81d0836300444de407d83aa08741608bdf00fa28b20cbc29b16c607dc58b81310153065c0eb81b103b606dc0dc80a8832f154c252821d00ca083c54881970df507de0fb80af80e602ba0fbc58900e607dc1a682b504320e5c292820b01ba053c4bc41f7826201cc0fb821992fa03744ec41f78b12099c036821901ba1fdc4b981f712f108664c289e1139e2e241c68004842b00444b9874f04322702109c18b036508461e9820a841b0044109414f86aa15aa098c13102a62e5a098c14f118e22fc45d87cb03ee04c445940a382460a6c051420b80221c6a101c00d10490806008895283eb0afc190827e83370ed455d40c184be0302090c1210335012e18a804a812300a404841f386aa08320f0c7c900521f1a0dbc7e707a620ba0cac1951149053e0db814f07a622f20edc6f307a61c320ebc3d313c106c60d88936838300b428f41b187a626120d6c029092a08720cfc0291019026e5ca809b116903061b38ab30181065e507870a832b0f5445d407f833e01fc49a418386e600da0bdc21112dd026e04d8b9700be0f6c59b81be8137026c5ca802902f5054e0ea81688137060c0ca8153032e026c4464197912a2fec5f7875a832b2e5445488b7114207044484183972a08b403b816902f5054e0a987c4829307e41ab8a30828f0eb414d827a80c70c24113405f8462017c0a3810900c608c40b984ff15cd051e08488e6827703dc5ee410980e6042209ac13314062ac2045c1a501150426014810902fe23c4085c0290211034e15c83d5072e147428c82c914f22cb203dc1fb1401018e031807384d205a403b800480c7018c4bc807300f6024c031881680f7018c4ca407581261f4a039c06300522712031c06300f60a5c039828905162ab459a83d507a22294004896480e70a5c1518aac80c700a403d829700e6018c55581da80c701ec0b483b1052e0a241458b35059200a4488806300ea034c01489f702160d6c09a40d380c6034a03ac3d100e9034e4fb810b06b606ec4ee407381a601ca09ac1b90e51042e50a89f714060d6c4078abf13b501ee03d810b02760a0457483d5026904ee5048930826b13fc169410b805201ec4be40fb86e60ddc5ef407b805201ec07d8109812208c207dc1f315d103b64d080dd951e04342b3407b805201ec17940d3805208fc48889d513ce256a03dc3d512b501d6488806313b101ce4be802980520cdc5bb8029081e09a4256807503c20cdc3fc828d07ba00a4256840f04d201d40f0807300ce08d419b82010a420df41bc820b17be122c23380a700f6034c0a38b7b165604d2069cb290206070c3da407b805208d4039833704020df4290835f00ce02340d686b100f6002400680ec80f70cdc290807300ce01ec47340c584c60582060c0d3017902b61e783d3030a1d244d34071801a207a023c067045900a601487f70e2600a602384ad16b200a202ac1fb03f21efa014c02900aa20b2014c02900aa01c411a882909d21ee2038c7e700ab0034014c9230fae011c11188d5005208bc038805480f706540c9819680e3030403d810b124e))) (q (q (ReplayFast.packedGroup 6 0x99c1d28269073a10a4077407984da099c3c183270d2d007e12d80c4802f099c1348061053a007a004c269002e0024106805384da0e94134804302aa0cec21e404383d607b45d94009801a010c13681c704d203d406f826d04d20cfc02987f10f8e06ec0048651140a2bfc4088a1503de07f40c881930a66023415880e880a70cac049865100122b0a00bc079002e010e00682690a35005e06f8157008609b403c8017038e09a419f826704d6003402980930fe220443e387fd100e06ec3a280950ca203a40898afe812709ac195865103761fcc11487fa80a709b413480f4808702340498017802e0234004826d04ce09a42308b95027d005e08e805d001209a400b820501c602c4027815d0135005e08e80a300ba000c00b805302ee03040a1401784d209ac021801705b9010e00182610181005e1ef811d0146029402e803d08aa01e40e3826704d20e84132815b02fa06045e88abd07de01b406580c9025a06a414e846508260edc02180170b8a16fc08385ca81472a541c08bb080f309b41d28269014605040a881bf00ba013c07181c3029a00fc2448078807f0174001803e82a3050405180030012055c02e804f01c600fe0a8803f00ba05440018209017b034405e415181a2060a0a0c0a302ae00b613683a504d2017401640cf84d2033c0a840a3828204740a8808d0127024c23081f9014505460b1817302be1434030817902a105ce13683a504d2092c246814c828309a40a080cf80f2000c0ad815d01f6099401fc0cf007e2ec20a0c26d04ce09a40468461012607e40518009002204fe0a088b0814709ac136826906de06bc0e78662812709ac046846104da099c0518093160206bc135826d06de09a41ab8663027e06aa0abc269041905560ef81dd1765054e0f281e31765053e1158bb0827f037c142413b8496093402741358e7a001e1348006826304c426288cb14da2232098c89314da23b2097c8ef11f60a44487412d800602f41b98bde8243037c1cb411d805600240df40938fc224d449e809312a904560f281e90205042e015800081e700ac0794075920a01d447140ff864e03be19f8783004e1a4a06fc0df005603bc0008009032903be2c480df001a2ebc3a480110ad9037e46a83d5120e037c3a48a7c81db03ec56640df91aa0f3c48f40a38022042401580a281bb2344061c8410f9e024c465406389fa0e5c29280630e7e1ce439d82a10e55018e03180ff120d018e27e83970a4a241c03180c311fd035e56e8115000f002c003407980f2035c06cc0cd01a6036206bc0cd01b205dc06b852e81b301740b0825105ba0142066c2dd13e100b602780ef014e00b2059c3a50496094c0e2843e80f301e410e80cd00ba01ac06c804f01660b0c5ef40d980f2034c0b0825902860b0c54a40d384c605e45e8407984d608cc03c80ef04b209740694079843a09ac119807902c20964069c1430d6d01e60bb81750a5e01e45d940cd80ba08d40668ba501dd03360b8816104b22e8a003c0070fa102562a984e50afa145c15a828f01290326077812b06f22c1a056c011001a0782054c07f076604f40d1807080ff047c0ce407d805206ca015c02b00fa033400881ad12e501f6109896c80f70914038c265027a0472023c12301921aea015c07100be054c015807100be0034014821d008e1f72038c00d042e00ae0158073036500ae0d9807b00e200ac02f800d00fa00a412b407d8862086a03dc071001a03744024071821606ca033c2d702aa0872015c0670055018e16689f680ab0b34167898c805b09340a6402b803200b4015893f003225ac06c80ec805700b4015806d036200ac0908279005b036400c8055005a01c405683d300c501c6016801902e600b402a802b0032075410e800d1572066202ac07d005b00ac27f821c805701544be807b00aa03640158a35005a16241d98133034a2ae42a984a5025e01c4338407b9602015606c802b146a00b42c48133034a01542a984a5025e083c038c323160d0156006807d09fe08c410b402d80e201540158a350266006403f802d00f61be44b582b9025a218c12a827480f700ac06c8071104628d4099802d00f601fa016c0d900e2208c02a802b146a04cc0d2801900da1bc449f82b9001a1d7c016407f81b2080c038c05501be00ac51a813300fe0d5405484ff00e2017c06980110ded034e1ea8a350266069406940a980fe00ac02a80df146a04cc00c807100be2bda03fc02b00aa037c06c813109fe017c05483d5146a04cc0d2807e826300440bf40df80aa00ac06f83d106aa28d409981a5026213fc06982ca8263006402f81b481bf036402f820081a70a9415c81c080e30f5403d40558b1600ac51a813300e20f4c5a98553094a063c43c825502f500ae0158077073a0012015c02b00aa25f2015c0d3005607ec1e98a150aa6280c2528aa280ab037c069802b056e2f9406e89828057034c06c802b104603644bf8ab9002206da015c0d30056037c03880d900aa003441a405587aa03642a6855309da140c02a812f026604140c8818d1309015606c898503de0f5418480d9001a288c1a889f500a901c606c807081a7037c098895b01b216242c5835501a504c606c896481a7003451787ea815f068409f810480c700444c8402b81b200640318589026a00ac057813109460ebc09d83970a32) (ReplayFast.packedGroup 6 0x1e1c011800100dd001e0148003005601b4003802d006200bc00b8921060a009a003c029000600ac00389210766025c0158013002a13b450188490016239a003c0290056001a000c2690001001e00d884880070044015890700be003c015806f0242146400186eb05722cb4268828f025e001c4894029912e02b445781970365006600c8a7c804f0ecc014401f804e0012007c00f00fa007a007c00f173a067a018c565005a1e1a00dc357003500060008b1a805300040454021800208b200cc00104610046000821c80070004001400d8056241a003c123075e0f1420080468003000427f800711e201cc0038018800300040068010803f00a447e4011802200a400cc513000100460088109000e00840004011800200344724007801a00063eb8011101a017c3eb80010056001c0df80671589001e000807702d2000400c810b026e001c00f806b014a2eac0c980c7105d007e00c806b014a2f6c00f8117028e1f92003c04b0003200c0008077000e00c4034823b0f7d00c627f8825021600c2003c00109fe001c0b7802b00631eac03487d4800f13fc3ac87af0326031c20f40019736200c27f80310fae0244015800106da0784003881080631fd401487f0800f001c02d402f8612005a016c0650005009e06f82c4804b037c07e402381be0a0a00fc0df1779007606f89ee8037037c517401781be15f200ac0df1429004e06f854c8017037c552400981be2812003c0df1419001606f8552800700141ce826704da001c07b802b0006096c0e5811f022a2b94595807f16522ecc193878303ce143431285b30bfa1a640b5834f023213ac26187270139000e003802b04da09a4135800b00360cfc01380170e7a000c075825105be09a41d0826b0d1e0fd40184003800e00ac13680170e7a09a400d8027067e002c3eb800304ce0e742f580db003a1a3c02280410c4e1674004824b0ca2023c2da8015002619d4081810101e200bc019869301721a041378842803b2cfc00bc269001600740ae8025002d007602e800b027600f4134826d000e00ac00d8027067e008c4f88627006e0f7c01d401b8016006c02e801d009e038c016401d8166002a00dc0f3000d002e1ce8007005609b40018267074a09a4054813d00e2002c00d8105034202ac1158095064e1e0c0e186250cba18440f8812901720374464401b800e0e7409e8071029e041200bc05d073a001c4f880510036094405780708017001c1ce813d164a01c2004c39d000e02ac03d400780160024003400b80121cf4005801713e2057402e8051003a09b41d2826900a6070c0a680cf014d0076004826d04d21f5c19f81c7004e194400788e1037a240200bc01d002e007c0168b3e803f0074046801700160f7c004826d04d2008c19f81c7004e189c00f803d00ba00da00fc26904da009c19f87d70e7a036c07285ea803b09a41358571003a005c00583df001209b41d2826900462cfc01e804f01c6007c01a81c3006e0534244803e806f09b4134833f004e1674328816d00ae08f40ac84b0806b0e941ce81530086014c01a8a630129007e59f812b056a02fc09980cb002e013c07182c90012099c13580c90322125c55e812d051e07bc098401d8006007400f80bc806b054c02180530125007e07d8b3e803b09a41358571002e002c00f80d10006007405d401f814a09a41d0826b0046012412380b7016a164401a80370b8a089410482df007a007c1f7862b08ca2c4c110862e803f0e941d08b4106fe11aa00ec269006e013c15440178592002c001814b07d6007400b801f007a01740ae80ed00160f7c004826d04ce09ac011808d00720154026809901aa081a02ac26d04d601d2026c26d009a234447281f90b2e0164333404d84ce013406188c8809b0524473403991de23b4465814911bd007e0048134803b09a4135804d05bd005e134826b0ae22cfc00b800301d9005e00583ed04d209ac0b882df002e2b5401c401781f6002413683a5073a0e84135838106f20dfc5d88b8d085611ac3c28078801709a4135800b05c2005c06c400b8012005c134826b0036002c39e401b80ba27c4028825101a6058200bc009003a017400f801705920144128816102ee02fc07340178076002400d801d003e017401e80a1004601442cd825102c2070c0b38179002e193c02b85f9076e073408d84b2807709a4012c26b05b9008600788fa803f09a413580cc803b09a4135873d05c2002e0b180310c46002c0b288fe80370024134826b003e006c030805d0e7a00740108111024e0edc0128031806223e416788fe80630b441668908804b06fc012826904d60b8439e806d0ce616c401882b505ce09bc346803b0c76074c00582928077020c5c6803a8063000c33d803110760212012c16304d209ac170873d04ce23b409c80550c450076134801b00ba002439e81bf0006099c1478025003a00c41bc8086804b04cc0178085010e06441828024803b006c02e8009161609b4134826701ad006e00d8145003e0de400d801d0006099c1d28269073a020414e83bf084a0dfc0a2401f803e026c04480628137096c02e8153009e038407340898006079c0444063801209b4134826b013600840f180e100c6244204dc26704d2026c092829c8137098c1338269073a2bc404f4025804a23aa04ac26d04ce09a407f409384da)) (q (ReplayFast.packedGroup 1 0x43c0044007800200642438097004a04340c4801c80070064000801f012d00060108001005200ac478400180520004008800c800300a400180070056) (ReplayFast.packedGroup 0 0x1090e006404b800509ce000c012800701f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17000 : (runProg 6 (evenMask 217) (s17000,get4 s17000 0) p17000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h69 h75 h83 h85 h89 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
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
  have good : Claims4 f s17000 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z7355 u75 75),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1490,Z2873,Z4306⟩,⟨⟨Z501,Z7473,Z501,Z501⟩,Z1765,Z3222,Z4600⟩,⟨⟨(R Z932 u66 66),(R Z7603 u83 83),(R Z932 u66 66),(R Z932 u66 66)⟩,Z2134,Z3560,(R (R Z7004 u54 54) u118 118)⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7723 u54 54) u89 89) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 (R u110 Z2389 110) 112),Z3877,(R (R Z7215 u83 83) u85 85)⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R Z7377 u75 75),(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,(R u32 Z1535 32),Z2985,Z4386⟩,⟨⟨(R u68 Z605 68),(R Z7503 u85 85),(R u68 Z605 68),(R u68 Z605 68)⟩,Z1873,Z3322,Z4694⟩,⟨⟨Z1030,(R (R (R Z7624 u54 54) u83 83) u118 118),Z1030,Z1030⟩,(R u110 Z2180 110),Z3665,(R Z7061 u75 75)⟩,⟨⟨Z1350,Z7753,Z1350,Z1350⟩,(R u113 Z2516 113),Z4042,(R (R Z7273 u54 54) u118 118)⟩⟩,⟨⟨⟨Z309,(R (R Z7411 u83 83) u85 85),Z309,Z309⟩,(R u32 Z1582 32),Z3052,Z4450⟩,⟨⟨Z676,Z7551,Z676,Z676⟩,Z1957,Z3434,Z5695⟩,⟨⟨(R Z1142 u85 85),(R (R (R Z7647 u54 54) u85 85) u118 118),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2243 48),Z3759,(R Z7106 u83 83)⟩,⟨⟨Z1380,(R (R Z7790 u54 54) u118 118),Z1380,Z1380⟩,(R Z2675 u115 115),Z4130,(R (R Z7308 u75 75) u85 85)⟩⟩,⟨⟨⟨(R u68 Z391 68),(R Z7436 u89 89),(R u68 Z391 68),(R u68 Z391 68)⟩,(R u96 Z1649 96),(R Z3131 u57 57),Z4534⟩,⟨⟨Z749,(R (R Z7579 u83 83) u89 89),Z749,Z749⟩,(R Z2029 u111 111),Z3493,(R Z6935 u89 89)⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R (R Z7678 u54 54) u85 85) u118 118),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R u110 Z2328 110),Z3848,(R (R Z7177 u75 75) u89 89)⟩,⟨⟨(R u96 Z1446 96),(R (R Z7847 u54 54) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2796,Z4186,(R (R Z7335 u75 75) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z7363 u75 75),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,(R (R Z1514 u85 85) u89 89),(R u113 Z2924 113),Z4330⟩,⟨⟨(R Z509 u66 66),Z7484,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1814 u67 67) u115 115),Z3248,Z4614⟩,⟨⟨(R u3 Z942 3),(R Z7608 u83 83),(R u3 Z942 3),(R u3 Z942 3)⟩,Z2144,Z3614,(R (R Z7022 u54 54) u118 118)⟩,⟨⟨Z1255,Z7733,Z1255,Z1255⟩,(R u48 Z2403 48),Z3881,(R Z7224 u83 83)⟩⟩,⟨⟨⟨Z263,(R (R (R Z7388 u54 54) u75 75) u118 118),Z263,Z263⟩,(R u96 Z1556 96),Z2996,Z4402⟩,⟨⟨Z622,(R Z7513 u89 89),Z622,Z622⟩,Z1899,Z3335,Z4714⟩,⟨⟨Z1044,(R Z7628 u83 83),Z1044,Z1044⟩,Z2189,Z3675,(R Z7067 u75 75)⟩,⟨⟨(R Z1355 u89 89),Z7769,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R (R u113 Z2521 113) u115 115),Z4070,(R Z7293 u75 75)⟩⟩,⟨⟨⟨Z335,(R (R (R Z7418 u54 54) u83 83) u118 118),Z335,Z335⟩,(R u96 Z1602 96),Z3078,Z4466⟩,⟨⟨(R Z697 u46 46),(R (R (R Z7567 u83 83) u85 85) u89 89),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1977,Z3446,Z6345⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z7653 u85 85),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u48 Z2255 48),Z3765,(R (R (R Z7123 u54 54) u89 89) u118 118)⟩,⟨⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R Z7803 u54 54) u118 118),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,Z2681,Z4142,(R Z7313 u75 75)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z7443 u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u113 (R u65 Z1701 65) 113),Z3147,Z4542⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7585 u83 83) u89 89),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u48 Z2044 48),Z3510,(R (R Z6954 u54 54) u118 118)⟩,⟨⟨(R u32 Z1203 32),(R Z7688 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2338,Z3859,(R Z7181 u75 75)⟩,⟨(R u96 Z1456 96),Z2822,Z4218,(R (R Z7339 u75 75) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z7369 u75 75),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,(R u32 Z1520 32),(R u113 Z2936 113),Z4344⟩,⟨⟨(R u3 Z520 3),(R Z7492 u83 83),(R u3 Z520 3),(R u3 Z520 3)⟩,Z1821,(R (R Z3260 u111 111) u128 128),Z4642⟩,⟨⟨Z989,(R (R (R Z7613 u54 54) u83 83) u118 118),Z989,Z989⟩,(R Z2159 u46 46),Z3618,(R Z7037 u75 75)⟩,⟨⟨Z1307,Z7740,Z1307,Z1307⟩,(R u48 Z2408 48),Z3996,(R Z7228 u85 85)⟩⟩,⟨⟨⟨Z288,(R Z7393 u75 75),Z288,Z288⟩,(R u96 Z1560 96),(R (R Z3023 u51 51) u57 57),Z4422⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7532,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R Z1922 u69 69),Z3392,Z5060⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z7633 u85 85) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z2209,Z3701,(R (R Z7090 u54 54) u118 118)⟩,⟨⟨Z1360,Z7773,Z1360,Z1360⟩,(R u113 Z2556 113),Z4092,(R Z7297 u75 75)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7424 u85 85),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1606 96),(R (R Z3103 u108 108) u128 128),Z4492⟩,⟨⟨(R u110 Z706 110),(R (R Z7571 u83 83) u85 85),(R u110 Z706 110),(R u110 Z706 110)⟩,Z1996,Z3452,(R Z6529 u89 89)⟩,⟨⟨Z1161,(R Z7658 u85 85),Z1161,Z1161⟩,Z2295,Z3773,(R (R Z7147 u54 54) u118 118)⟩,⟨⟨(R u32 Z1424 32),Z7813,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u49 Z2698 49),Z4154,(R (R Z7323 u75 75) u83 83)⟩⟩,⟨⟨⟨Z472,Z7452,Z472,Z472⟩,(R (R Z1733 u33 33) u50 50),Z3158,Z4556⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7592 u54 54) u83 83) u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2084,Z3524,(R Z6975 u85 85)⟩,⟨⟨(R u32 Z1212 32),(R Z7698 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 (R u110 Z2375 110) 112),Z3868,(R Z7185 u75 75)⟩,⟨Z1477,(R Z2836 u115 115),Z4254,(R (R Z7344 u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R Z7373 u75 75),(R u68 Z187 68),(R u68 Z187 68)⟩,(R u32 Z1531 32),Z2962,Z4362⟩,⟨⟨(R u3 Z532 3),(R Z7497 u83 83),(R u3 Z532 3),(R u3 Z532 3)⟩,(R u68 Z1854 68),(R u48 (R u32 Z3280 32) 48),Z4664⟩,⟨⟨(R Z1010 u4 4),(R Z7617 u83 83),(R Z1010 u4 4),(R Z1010 u4 4)⟩,(R u110 Z2169 110),Z3639,(R (R Z7055 u75 75) u83 83)⟩,⟨⟨Z1327,(R (R Z7749 u54 54) u118 118),Z1327,Z1327⟩,(R u113 Z2507 113),Z4014,(R (R (R Z7243 u54 54) u89 89) u118 118)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z7403,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1575 32),Z3044,Z4438⟩,⟨⟨(R Z665 u69 69),Z7539,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1931,Z3417,Z5242⟩,⟨⟨Z1107,(R (R Z7642 u85 85) u89 89),Z1107,Z1107⟩,(R (R Z2236 u108 108) u111 111),Z3710,(R Z7098 u83 83)⟩,⟨⟨Z1374,Z7779,Z1374,Z1374⟩,Z2646,Z4114,(R (R (R Z7302 u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨Z377,(R Z7431 u85 85),Z377,Z377⟩,(R u96 Z1643 96),Z3109,Z4522⟩,⟨⟨Z724,(R (R Z7575 u83 83) u85 85),Z724,Z724⟩,Z2019,Z3458,(R (R Z6912 u54 54) u118 118)⟩,⟨⟨Z1173,(R Z7666 u85 85),Z1173,Z1173⟩,Z2314,Z3829,(R Z7173 u75 75)⟩,⟨⟨(R u32 Z1432 32),(R (R Z7826 u54 54) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2719 113),Z4170,(R (R Z7328 u75 75) u83 83)⟩⟩,⟨⟨⟨Z486,(R (R Z7463 u54 54) u118 118),Z486,Z486⟩,(R Z1760 u66 66),(R u110 Z3190 110),Z4590⟩,⟨⟨Z894,(R Z7597 u83 83),Z894,Z894⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3553,(R Z6985 u89 89)⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7707 u54 54) u89 89) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 (R u110 Z2385 110) 112),Z3873,(R (R Z7197 u54 54) u118 118)⟩,⟨Z1483,(R Z2862 u54 54),Z4284,(R (R Z7349 u75 75) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z7357 u54 54) u75 75) u118 118),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1502,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4314⟩,⟨⟨Z504,(R (R Z7479 u54 54) u118 118),Z504,Z504⟩,(R u3 Z1774 3),Z3234,Z4602⟩,⟨⟨(R Z933 u66 66),(R Z7604 u83 83),(R Z933 u66 66),(R Z933 u66 66)⟩,Z2135,Z3561,Z7008⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7724 u54 54) u89 89) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 (R u110 Z2390 110) 112),Z3878,(R Z7217 u83 83)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7378 u54 54) u75 75) u118 118),Z247,Z247⟩,(R u96 Z1546 96),Z2988,Z4392⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R Z7504 u85 85),(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,(R (R Z1894 u5 5) u33 33),Z3326,Z4698⟩,⟨⟨(R u68 Z1031 68),(R (R (R Z7625 u54 54) u83 83) u118 118),(R u68 Z1031 68),(R u68 Z1031 68)⟩,(R u110 Z2181 110),Z3666,(R (R (R Z7063 u54 54) u75 75) u118 118)⟩,⟨⟨Z1351,(R (R Z7760 u54 54) u118 118),Z1351,Z1351⟩,(R u113 Z2517 113),Z4044,(R (R Z7283 u54 54) u118 118)⟩⟩,⟨⟨⟨Z310,(R Z7413 u83 83),Z310,Z310⟩,(R u96 Z1599 96),Z3054,Z4454⟩,⟨⟨Z692,(R (R Z7557 u54 54) u118 118),Z692,Z692⟩,(R u110 Z1959 110),Z3437,(R (R Z6083 u54 54) u118 118)⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z7648 u85 85),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u48 Z2247 48),Z3760,(R Z7108 u85 85)⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z7795,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R Z2676 u115 115),Z4134,(R (R Z7309 u75 75) u89 89)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R Z7437 u89 89),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u96 Z1652 96),Z3133,Z4536⟩,⟨⟨Z764,(R (R Z7580 u83 83) u89 89),Z764,Z764⟩,(R u48 Z2032 48),Z3495,Z6939⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R (R Z7679 u54 54) u85 85) u118 118),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R u110 Z2329 110),Z3852,(R Z7178 u75 75)⟩,⟨⟨(R u96 Z1450 96),Z7851,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2797,Z4194,(R (R Z7336 u75 75) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z7364 u75 75),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,(R (R Z1517 u85 85) u89 89),(R u113 Z2927 113),Z4334⟩,⟨⟨(R Z510 u66 66),Z7487,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1815 u67 67) u115 115),Z3250,Z4618⟩,⟨⟨(R u3 Z944 3),(R Z7610 u83 83),(R u3 Z944 3),(R u3 Z944 3)⟩,Z2145,Z3615,(R (R Z7028 u54 54) u118 118)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7734,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2405 48),Z3886,(R Z7225 u83 83)⟩⟩,⟨⟨⟨Z267,(R (R (R Z7389 u54 54) u75 75) u118 118),Z267,Z267⟩,(R u96 Z1557 96),Z2997,Z4408⟩,⟨⟨Z628,(R (R (R Z7517 u54 54) u89 89) u118 118),Z628,Z628⟩,Z1918,Z3337,Z4716⟩,⟨⟨Z1051,(R Z7629 u83 83),Z1051,Z1051⟩,Z2203,Z3680,(R Z7069 u83 83)⟩,⟨⟨(R Z1356 u89 89),Z7770,(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u113 Z2550 113),Z4078,(R (R Z7294 u75 75) u83 83)⟩⟩,⟨⟨⟨Z336,(R Z7419 u83 83),Z336,Z336⟩,(R u96 Z1603 96),Z3080,Z4470⟩,⟨⟨Z702,(R (R Z7568 u83 83) u85 85),Z702,Z702⟩,Z1989,Z3447,Z6347⟩,⟨⟨Z1148,(R Z7654 u85 85),Z1148,Z1148⟩,(R u48 Z2259 48),Z3767,(R (R Z7132 u54 54) u118 118)⟩,⟨⟨Z1413,(R (R Z7808 u54 54) u118 118),Z1413,Z1413⟩,(R u49 Z2692 49),Z4144,(R (R (R Z7315 u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨(R (R Z455 u75 75) u89 89),Z7445,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,(R u113 (R u65 Z1704 65) 113),Z3152,Z4546⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R Z7588 u83 83),(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,(R u48 Z2045 48),Z3514,(R Z6964 u83 83)⟩,⟨⟨(R u32 Z1206 32),(R Z7690 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2340,Z3860,(R Z7182 u75 75)⟩,⟨(R u96 Z1457 96),Z2823,Z4232,(R (R Z7340 u75 75) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),(R Z7370 u75 75),(R u68 Z184 68),(R u68 Z184 68)⟩,(R u32 Z1521 32),Z2946,Z4350⟩,⟨⟨(R u3 Z529 3),(R Z7493 u83 83),(R u3 Z529 3),(R u3 Z529 3)⟩,(R Z1843 u4 4),(R (R Z3261 u111 111) u128 128),Z4652⟩,⟨⟨Z990,(R Z7614 u83 83),Z990,Z990⟩,(R Z2162 u46 46),Z3619,(R (R Z7048 u54 54) u118 118)⟩,⟨⟨Z1315,Z7741,Z1315,Z1315⟩,(R u48 Z2411 48),Z3998,(R (R (R Z7233 u54 54) u85 85) u118 118)⟩⟩,⟨⟨⟨Z289,(R Z7394 u75 75),Z289,Z289⟩,Z1572,Z3031,Z4426⟩,⟨⟨Z645,(R (R Z7534 u54 54) u118 118),Z645,Z645⟩,(R Z1923 u69 69),Z3394,Z5116⟩,⟨⟨Z1095,(R (R Z7634 u85 85) u89 89),Z1095,Z1095⟩,Z2212,Z3703,(R (R Z7095 u83 83) u85 85)⟩,⟨⟨Z1362,Z7774,Z1362,Z1362⟩,(R u113 Z2557 113),Z4096,(R Z7298 u75 75)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7425 u85 85),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1607 96),(R (R Z3104 u108 108) u128 128),Z4494⟩,⟨⟨(R u110 Z707 110),(R (R Z7572 u83 83) u85 85),(R u110 Z707 110),(R u110 Z707 110)⟩,Z2001,Z3454,(R (R Z6896 u54 54) u118 118)⟩,⟨⟨Z1164,(R Z7659 u85 85),Z1164,Z1164⟩,Z2306,Z3774,(R (R Z7163 u54 54) u118 118)⟩,⟨⟨(R u32 Z1425 32),(R (R Z7818 u54 54) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u49 Z2699 49),Z4158,(R (R Z7324 u75 75) u83 83)⟩⟩,⟨⟨⟨Z478,Z7453,Z478,Z478⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z3181 u46 46),Z4560⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7593 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z2105 u9 9) u33 33),Z3525,(R (R (R Z6977 u54 54) u85 85) u118 118)⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z7700 u54 54) u89 89) u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 (R u110 Z2376 110) 112),Z3869,(R Z7186 u75 75)⟩,⟨Z1479,(R Z2838 u115 115),Z4262,(R (R Z7345 u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R Z7374 u75 75),(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,(R u32 Z1532 32),Z2965,Z4366⟩,⟨⟨Z588,(R Z7498 u83 83),Z588,Z588⟩,(R u68 Z1860 68),(R u48 (R u32 Z3283 32) 48),Z4666⟩,⟨⟨(R Z1014 u4 4),(R (R (R Z7618 u54 54) u83 83) u118 118),(R Z1014 u4 4),(R Z1014 u4 4)⟩,Z2170,Z3641,(R (R Z7056 u75 75) u85 85)⟩,⟨⟨Z1347,Z7750,Z1347,Z1347⟩,(R u113 Z2508 113),Z4020,(R (R Z7252 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z7404,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1576 32),(R Z3046 u115 115),Z4440⟩,⟨⟨(R Z666 u69 69),(R (R Z7541 u54 54) u118 118),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1937,Z3418,Z5455⟩,⟨⟨(R Z1119 u54 54),(R Z7643 u85 85),(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R (R (R Z2237 u75 75) u108 108) u111 111),Z3716,(R Z7099 u83 83)⟩,⟨⟨Z1375,Z7781,Z1375,Z1375⟩,Z2672,Z4122,(R Z7303 u75 75)⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z7432 u85 85),(R Z378 u4 4),(R Z378 u4 4)⟩,(R u96 Z1644 96),Z3115,Z4526⟩,⟨⟨Z735,(R (R Z7576 u83 83) u85 85),Z735,Z735⟩,Z2022,Z3460,Z6916⟩,⟨⟨Z1184,(R (R (R Z7668 u54 54) u85 85) u118 118),Z1184,Z1184⟩,Z2315,Z3830,(R Z7174 u75 75)⟩,⟨⟨(R u96 Z1440 96),Z7831,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2724 113),Z4174,(R (R Z7330 u75 75) u83 83)⟩⟩,⟨⟨⟨Z488,Z7465,Z488,Z488⟩,(R Z1761 u66 66),(R u110 Z3203 110),Z4592⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7598 u83 83),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2113,Z3555,(R (R (R Z6987 u54 54) u89 89) u118 118)⟩,⟨⟨(R u96 Z1235 96),(R Z7711 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 (R u110 Z2386 110) 112),Z3874,Z7201⟩,⟨Z1484,(R Z2864 u54 54),Z4286,(R (R Z7352 u75 75) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z7361 u75 75),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1508,(R (R (R Z2892 u104 104) u118 118) u128 128),Z4318⟩,⟨⟨(R Z506 u66 66),(R (R Z7480 u54 54) u118 118),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u3 Z1783 3),Z3235,Z4606⟩,⟨⟨(R Z934 u66 66),(R Z7605 u83 83),(R Z934 u66 66),(R Z934 u66 66)⟩,Z2136,Z3589,(R (R Z7011 u54 54) u118 118)⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7726 u54 54) u89 89) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u110 Z2399 110),Z3879,(R Z7220 u83 83)⟩⟩,⟨⟨⟨Z261,(R Z7382 u75 75),Z261,Z261⟩,(R u96 Z1547 96),Z2993,Z4396⟩,⟨⟨Z618,(R (R (R Z7507 u54 54) u85 85) u118 118),Z618,Z618⟩,(R (R Z1896 u5 5) u33 33),Z3328,Z4702⟩,⟨⟨(R u68 Z1035 68),(R (R (R Z7626 u54 54) u83 83) u118 118),(R u68 Z1035 68),(R u68 Z1035 68)⟩,Z2182,Z3668,(R Z7064 u75 75)⟩,⟨⟨Z1353,(R (R Z7762 u54 54) u118 118),Z1353,Z1353⟩,(R u113 Z2518 113),Z4050,(R (R Z7284 u54 54) u118 118)⟩⟩,⟨⟨⟨Z320,(R Z7415 u83 83),Z320,Z320⟩,(R u96 Z1600 96),Z3075,Z4458⟩,⟨⟨(R Z694 u46 46),(R (R Z7558 u54 54) u118 118),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u110 Z1968 110),Z3439,(R Z6283 u75 75)⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z7651 u85 85),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R u48 Z2249 48),Z3763,(R (R (R Z7113 u54 54) u85 85) u118 118)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7798 u54 54) u118 118),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R Z2677 u115 115),Z4136,(R Z7310 u75 75)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R (R Z7439 u54 54) u89 89) u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3135,Z4538⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R (R Z7581 u83 83) u89 89),(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,(R u48 Z2035 48),Z3496,(R (R Z6941 u54 54) u118 118)⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R (R Z7681 u54 54) u85 85) u118 118),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u110 Z2330 110),Z3854,(R Z7179 u75 75)⟩,⟨(R u96 Z1451 96),Z2807,Z4210,(R (R Z7337 u75 75) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R (R (R Z7365 u54 54) u75 75) u118 118),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,(R (R Z1518 u85 85) u89 89),(R u113 Z2930 113),Z4338⟩,⟨⟨(R Z511 u66 66),(R (R Z7489 u83 83) u85 85),(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1817 u67 67) u115 115),Z3255,Z4624⟩,⟨⟨(R u3 Z953 3),(R Z7611 u83 83),(R u3 Z953 3),(R u3 Z953 3)⟩,Z2146,Z3616,(R (R Z7030 u54 54) u118 118)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7737,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2406 48),Z3978,(R Z7226 u83 83)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R Z7390 u54 54) u75 75) u118 118),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1558 96),Z2999,Z4414⟩,⟨⟨Z634,Z7522,Z634,Z634⟩,(R Z1919 u69 69),Z3339,Z4722⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7630 u83 83),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,Z2204,Z3688,(R (R Z7077 u54 54) u118 118)⟩,⟨⟨(R Z1357 u89 89),(R (R Z7771 u54 54) u118 118),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u113 Z2551 113),Z4080,(R (R Z7295 u75 75) u85 85)⟩⟩,⟨⟨⟨Z346,(R Z7421 u83 83),Z346,Z346⟩,(R u96 Z1604 96),(R Z3100 u128 128),Z4478⟩,⟨⟨(R u110 Z704 110),(R (R Z7569 u83 83) u85 85),(R u110 Z704 110),(R u110 Z704 110)⟩,Z1990,Z3449,(R Z6455 u85 85)⟩,⟨⟨Z1159,(R (R (R Z7655 u54 54) u85 85) u118 118),Z1159,Z1159⟩,(R u48 Z2260 48),Z3769,Z7133⟩,⟨⟨(R u32 Z1418 32),(R (R Z7809 u54 54) u118 118),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u49 Z2693 49),Z4146,(R Z7317 u75 75)⟩⟩,⟨⟨⟨Z459,Z7446,Z459,Z459⟩,(R u113 (R u65 Z1705 65) 113),Z3153,Z4550⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7589 u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2050 48),Z3521,(R (R (R Z6966 u54 54) u83 83) u118 118)⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z7692 u54 54) u89 89) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2341,Z3861,(R (R (R Z7183 u54 54) u75 75) u118 118)⟩,⟨(R u96 Z1458 96),Z2833,Z4234,(R (R Z7341 u75 75) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),(R Z7371 u75 75),(R u68 Z185 68),(R u68 Z185 68)⟩,(R u32 Z1522 32),Z2958,Z4354⟩,⟨⟨(R u3 Z530 3),(R Z7494 u83 83),(R u3 Z530 3),(R u3 Z530 3)⟩,Z1847,(R (R Z3262 u111 111) u128 128),Z4654⟩,⟨⟨Z991,(R Z7615 u83 83),Z991,Z991⟩,(R u110 Z2167 110),Z3620,(R Z7053 u75 75)⟩,⟨⟨Z1316,(R (R Z7743 u54 54) u118 118),Z1316,Z1316⟩,(R u48 (R Z2471 u46 46) 48),Z4006,(R Z7235 u85 85)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z7396 u75 75),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1573 32),Z3032,Z4430⟩,⟨⟨Z647,Z7535,Z647,Z647⟩,Z1924,Z3395,Z5122⟩,⟨⟨Z1096,(R (R Z7635 u85 85) u89 89),Z1096,Z1096⟩,Z2214,Z3704,(R (R Z7096 u83 83) u89 89)⟩,⟨⟨Z1371,Z7775,Z1371,Z1371⟩,(R u113 Z2558 113),Z4100,(R Z7299 u75 75)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7427 u85 85),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1608 96),Z3105,Z4506⟩,⟨⟨Z714,(R (R (R (R Z7573 u54 54) u83 83) u85 85) u118 118),Z714,Z714⟩,Z2015,Z3455,Z6902⟩,⟨⟨Z1167,(R Z7660 u85 85),Z1167,Z1167⟩,Z2312,Z3823,(R (R Z7164 u54 54) u118 118)⟩,⟨⟨(R u32 Z1426 32),(R (R Z7823 u54 54) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u49 Z2700 49),Z4162,(R (R Z7325 u75 75) u83 83)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z7454,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z3182 u46 46) u54 54),Z4568⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7594 u83 83),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3531,(R Z6981 u85 85)⟩,⟨⟨(R u32 Z1221 32),(R Z7702 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 (R u110 Z2377 110) 112),Z3870,(R Z7190 u85 85)⟩,⟨Z1480,(R Z2839 u115 115),Z4270,(R (R Z7346 u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),(R Z7375 u75 75),(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,(R u32 Z1533 32),(R (R Z2970 u50 50) u57 57),Z4370⟩,⟨⟨(R Z590 u4 4),(R Z7499 u83 83),(R Z590 u4 4),(R Z590 u4 4)⟩,(R (R Z1865 u104 104) u108 108),(R u48 (R u32 Z3284 32) 48),Z4674⟩,⟨⟨(R u68 Z1027 68),(R Z7619 u83 83),(R u68 Z1027 68),(R u68 Z1027 68)⟩,Z2171,Z3660,(R Z7058 u75 75)⟩,⟨⟨Z1348,Z7751,Z1348,Z1348⟩,(R u113 Z2509 113),Z4028,(R (R Z7260 u54 54) u118 118)⟩⟩,⟨⟨⟨Z300,(R (R Z7406 u54 54) u118 118),Z300,Z300⟩,(R u32 Z1577 32),(R Z3049 u115 115),Z4442⟩,⟨⟨(R Z669 u69 69),Z7545,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1948 u46 46) u54 54),Z3420,Z5603⟩,⟨⟨Z1133,(R Z7644 u85 85),Z1133,Z1133⟩,(R (R (R Z2238 u75 75) u108 108) u111 111),Z3724,(R (R (R Z7102 u54 54) u83 83) u118 118)⟩,⟨⟨Z1376,(R (R Z7782 u54 54) u118 118),Z1376,Z1376⟩,Z2673,Z4126,(R Z7305 u75 75)⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z7433 u85 85),(R u68 Z380 68),(R u68 Z380 68)⟩,(R u96 Z1645 96),Z3121,Z4528⟩,⟨⟨Z747,(R (R Z7577 u83 83) u85 85),Z747,Z747⟩,(R (R Z2024 u104 104) u111 111),Z3467,(R (R Z6920 u75 75) u85 85)⟩,⟨⟨Z1194,(R Z7669 u85 85),Z1194,Z1194⟩,(R u110 Z2326 110),Z3831,(R (R Z7175 u75 75) u83 83)⟩,⟨⟨(R u96 Z1444 96),Z7832,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z2731 u85 85) u118 118),Z4178,(R (R Z7333 u75 75) u85 85)⟩⟩,⟨⟨⟨Z492,(R (R Z7469 u54 54) u118 118),Z492,Z492⟩,(R Z1762 u66 66),(R (R Z3206 u118 118) u128 128),Z4594⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z7600 u54 54) u83 83) u118 118),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2130,Z3557,(R Z6991 u89 89)⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7713 u54 54) u89 89) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 (R u110 Z2387 110) 112),Z3875,(R Z7202 u83 83)⟩,⟨Z1485,Z2865,Z4288,(R Z7353 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z7362 u75 75),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,(R (R Z1513 u85 85) u89 89),(R u113 Z2921 113),Z4326⟩,⟨⟨(R Z507 u66 66),(R (R Z7482 u54 54) u118 118),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1796,Z3236,Z4610⟩,⟨⟨Z941,(R (R (R Z7607 u54 54) u83 83) u118 118),Z941,Z941⟩,Z2138,Z3613,(R (R Z7017 u54 54) u118 118)⟩,⟨⟨(R u96 Z1247 96),(R Z7731 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2402 48),Z3880,(R (R (R Z7222 u54 54) u83 83) u118 118)⟩⟩,⟨⟨⟨Z262,(R (R (R Z7383 u54 54) u75 75) u118 118),Z262,Z262⟩,(R u96 Z1549 96),Z2994,Z4400⟩,⟨⟨Z621,(R Z7511 u85 85),Z621,Z621⟩,(R (R Z1897 u5 5) u33 33),Z3333,Z4706⟩,⟨⟨(R Z1037 u83 83),(R Z7627 u83 83),(R Z1037 u83 83),(R Z1037 u83 83)⟩,(R Z2186 u108 108),Z3670,(R Z7065 u75 75)⟩,⟨⟨(R Z1354 u89 89),Z7765,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u113 Z2519 113),Z4062,(R (R Z7286 u54 54) u118 118)⟩⟩,⟨⟨⟨Z334,(R Z7416 u83 83),Z334,Z334⟩,(R u96 Z1601 96),Z3077,Z4462⟩,⟨⟨(R Z695 u46 46),(R (R Z7560 u54 54) u118 118),(R Z695 u46 46),(R Z695 u46 46)⟩,(R (R Z1973 u104 104) u118 118),Z3445,(R Z6307 u89 89)⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7652 u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u48 Z2254 48),Z3764,(R Z7121 u89 89)⟩,⟨⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z7802,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,(R Z2678 u115 115),Z4138,(R Z7311 u75 75)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z7441 u89 89),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u113 (R u65 Z1695 65) 113),Z3146,Z4540⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,(R u48 Z2041 48),Z3506,Z6945⟩,⟨⟨Z1201,(R Z7687 u85 85),Z1201,Z1201⟩,(R u110 Z2331 110),Z3855,(R Z7180 u75 75)⟩,⟨(R u96 Z1452 96),Z2821,Z4212,(R (R (R (R Z7338 u54 54) u75 75) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z7368 u75 75),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,Z1519,(R u113 Z2933 113),Z4342⟩,⟨⟨Z518,(R Z7491 u83 83),Z518,Z518⟩,Z1818,(R (R Z3258 u111 111) u128 128),Z4628⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7612 u83 83),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2156,Z3617,Z7035⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7738,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2407 48),Z3990,(R (R Z7227 u85 85) u89 89)⟩⟩,⟨⟨⟨Z287,(R (R (R Z7391 u54 54) u75 75) u118 118),Z287,Z287⟩,(R u96 Z1559 96),(R (R Z3021 u51 51) u57 57),Z4416⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7526 u54 54) u118 118),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R Z1920 u69 69),Z3372,Z4730⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7632 u83 83),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z2205,Z3697,(R Z7082 u83 83)⟩,⟨⟨(R Z1358 u89 89),Z7772,(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u113 Z2552 113),Z4086,(R (R Z7296 u75 75) u89 89)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z7422 u83 83),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1605 96),(R (R Z3101 u108 108) u128 128),Z4484⟩,⟨⟨Z705,(R (R Z7570 u83 83) u85 85),Z705,Z705⟩,Z1993,Z3451,(R (R (R Z6473 u54 54) u85 85) u118 118)⟩,⟨⟨Z1160,(R Z7657 u85 85),Z1160,Z1160⟩,(R u48 Z2261 48),Z3771,(R (R Z7140 u54 54) u118 118)⟩,⟨⟨(R u32 Z1420 32),(R (R Z7811 u54 54) u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u49 Z2694 49),Z4150,(R (R (R Z7320 u75 75) u83 83) u85 85)⟩⟩,⟨⟨⟨Z471,(R (R Z7448 u54 54) u118 118),Z471,Z471⟩,Z1723,Z3156,Z4554⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7590 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2083,Z3522,(R Z6969 u83 83)⟩,⟨⟨(R u32 Z1210 32),(R Z7697 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2347 u111 111),Z3866,(R Z7184 u75 75)⟩,⟨Z1466,(R Z2835 u115 115),Z4246,(R (R Z7343 u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),(R (R (R Z7372 u54 54) u75 75) u118 118),(R u68 Z186 68),(R u68 Z186 68)⟩,(R u32 Z1523 32),Z2959,Z4358⟩,⟨⟨Z531,(R (R (R Z7496 u54 54) u83 83) u118 118),Z531,Z531⟩,(R u68 Z1848 68),(R u48 (R u32 Z3274 32) 48),Z4656⟩,⟨⟨Z993,(R Z7616 u83 83),Z993,Z993⟩,(R u110 Z2168 110),Z3632,(R Z7054 u75 75)⟩,⟨⟨Z1317,Z7747,Z1317,Z1317⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z4008,(R Z7237 u85 85)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7397 u75 75),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 Z1574 32),Z3035,Z4434⟩,⟨⟨Z660,Z7538,Z660,Z660⟩,Z1925,Z3397,Z5236⟩,⟨⟨Z1101,(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),Z1101,Z1101⟩,Z2229,Z3706,(R Z7097 u83 83)⟩,⟨⟨Z1373,(R (R Z7777 u54 54) u118 118),Z1373,Z1373⟩,Z2628,Z4102,(R Z7300 u75 75)⟩⟩,⟨⟨⟨(R Z374 u4 4),(R (R (R Z7429 u54 54) u85 85) u118 118),(R Z374 u4 4),(R Z374 u4 4)⟩,(R u32 Z1642 32),Z3108,Z4518⟩,⟨⟨(R u110 Z715 110),(R (R Z7574 u83 83) u85 85),(R u110 Z715 110),(R u110 Z715 110)⟩,Z2016,Z3456,Z6909⟩,⟨⟨Z1172,(R (R (R Z7662 u54 54) u85 85) u118 118),Z1172,Z1172⟩,Z2313,Z3827,(R (R Z7166 u54 54) u118 118)⟩,⟨⟨(R u32 Z1431 32),(R (R Z7824 u54 54) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2718 113),Z4166,(R (R (R (R Z7327 u54 54) u75 75) u83 83) u118 118)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z7460,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z3184 u46 46) u54 54),Z4570⟩,⟨⟨Z883,(R Z7595 u83 83),Z883,Z883⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3536,(R Z6983 u89 89)⟩,⟨⟨(R u96 Z1229 96),(R Z7704 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 (R u110 Z2378 110) 112),Z3872,(R Z7191 u89 89)⟩,⟨Z1481,(R Z2861 u54 54),Z4278,(R (R (R (R Z7348 u54 54) u75 75) u89 89) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),(R Z7376 u75 75),(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,(R u32 Z1534 32),(R (R Z2971 u50 50) u57 57),Z4378⟩,⟨⟨(R Z591 u4 4),(R Z7500 u83 83),(R Z591 u4 4),(R Z591 u4 4)⟩,Z1871,Z3318,Z4686⟩,⟨⟨(R u68 Z1029 68),(R (R (R Z7623 u54 54) u83 83) u118 118),(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u110 Z2179 110),Z3661,(R Z7059 u75 75)⟩,⟨⟨Z1349,Z7752,Z1349,Z1349⟩,(R u113 Z2510 113),Z4030,(R (R Z7267 u54 54) u118 118)⟩⟩,⟨⟨⟨Z308,Z7410,Z308,Z308⟩,(R u32 Z1579 32),(R Z3051 u115 115),Z4446⟩,⟨⟨Z671,(R (R Z7547 u54 54) u118 118),Z671,Z671⟩,(R u110 Z1955 110),Z3433,Z5662⟩,⟨⟨Z1138,(R Z7645 u85 85),Z1138,Z1138⟩,(R (R Z2241 u75 75) u111 111),Z3756,(R Z7103 u83 83)⟩,⟨⟨Z1378,(R (R Z7787 u54 54) u118 118),Z1378,Z1378⟩,Z2674,Z4128,(R Z7306 u75 75)⟩⟩,⟨⟨⟨Z382,(R Z7435 u89 89),Z382,Z382⟩,(R u96 Z1648 96),(R Z3130 u57 57),Z4530⟩,⟨⟨Z748,(R (R Z7578 u83 83) u89 89),Z748,Z748⟩,(R (R Z2025 u104 104) u111 111),Z3488,(R (R (R Z6927 u54 54) u75 75) u118 118)⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7672 u85 85),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u110 Z2327 110),Z3847,(R (R Z7176 u75 75) u85 85)⟩,⟨⟨(R u96 Z1445 96),(R (R Z7843 u54 54) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2787,Z4182,(R (R Z7334 u75 75) u85 85)⟩⟩,⟨⟨⟨Z497,Z7471,Z497,Z497⟩,(R Z1763 u66 66),Z3211,Z4598⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7601 u83 83),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2133,Z3559,(R (R Z6996 u54 54) u118 118)⟩,⟨⟨(R u96 Z1241 96),(R Z7717 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 (R u110 Z2388 110) 112),Z3876,(R (R Z7210 u54 54) u118 118)⟩,⟨Z1486,(R Z2866 u54 54),Z4294,(R Z7354 u75 75)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17000 ok17000)
