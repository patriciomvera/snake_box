import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s24276 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1134999473396146216) (lf 548875) (lf 548875)) (node (lf 12617973941) (lf 9371783745845017919518) (lf 12617973941) (lf 12617973941)) (node (lf 122609976533143) (lf 2105448) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204578889967) (lf 137449020801046) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 82209907429036952849072140) (lf 6346364587667236257808) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107757) (lf 8043708252224643252268) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 1157562559697469558) (lf 6241869901) (lf 6241869901)) (node (lf 3359007) (lf 1125984577426096154) (lf 3359007) (lf 3359007))) (node (node (lf 85835946946058649289785356) (lf 7526974227183351070744) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1468220762757849154) (lf 725157614727577612) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 66528037642313) (lf 7305604285601620901902) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391835) (lf 8781559997477323096102) (lf 3391835) (lf 3391835))) (node (node (lf 26941055082509) (lf 7600842270470639566876) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 1157560354231730198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 11945787412) (lf 2023543) (lf 2023543)) (node (lf 684626312694005776) (lf 9224281872839343685702) (lf 684626312694005776) (lf 684626312694005776)))) (node (node (node (lf 145140367032344) (lf 810743594935025710) (lf 145140367032344) (lf 145140367032344)) (node (lf 135801968320663) (lf 7600842277067709333544) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901705) (lf 891810593559330866) (lf 8120901705) (lf 8120901705)) (node (lf 2105585) (lf 9076743922658138800150) (lf 2105585) (lf 2105585))) (node (node (lf 30238650343447) (lf 8043483056850111528976) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 9150512897748741242926) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 693631310845132812) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 950308) (lf 3309863) (lf 3309863))) (node (node (lf 34636696838159) (lf 8855193843688383250456) (lf 34636696838159) (lf 34636696838159)) (node (lf 58829174300683) (lf 1157516373229092878) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129722712109) (lf 9530310670) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178857) (lf 111063962566726) (lf 3178857) (lf 3178857))) (node (node (lf 131403519221903) (lf 9371783744745506291740) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948559) (lf 1071945232335880218) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 108858899480596) (lf 2039929) (lf 2039929)) (node (lf 711652306357305368) (lf 9224317903835385970762) (lf 711652306357305368) (lf 711652306357305368)))) (node (node (node (lf 94568470151309) (lf 918836583665786938) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416639129) (lf 8855364989270316662824) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905995) (lf 1071965573770756166) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211529) (lf 9076545766473557393434) (lf 3211529) (lf 3211529))) (node (node (lf 3825410071) (lf 6715389541134645952528) (lf 3825410071) (lf 3825410071)) (node (lf 1056831) (lf 9371909859828724056118) (lf 1056831) (lf 1056831)) (node (lf 17114587355) (lf 130851279847436) (lf 17114587355) (lf 17114587355)) (node (lf 3522875) (lf 945866977925742628) (lf 3522875) (lf 3522875))) (node (node (lf 1319069) (lf 7896107267041817853976) (lf 1319069) (lf 1319069)) (node (lf 12249124504285802504204) (lf 1157562552718147598) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826438094895) (lf 909805197034340366) (lf 69826438094895) (lf 69826438094895)) (node (lf 3178869) (lf 14093746258) (lf 3178869) (lf 3178869))) (node (node (lf 11879702701) (lf 9371927859933582409756) (lf 11879702701) (lf 11879702701)) (node (lf 119861130461395) (lf 135250735710244) (lf 119861130461395) (lf 119861130461395)) (node (lf 67627146502203) (lf 7785512980) (lf 67627146502203) (lf 67627146502203)) (node (lf 1143997876692082712) (lf 1108000964973756498) (lf 1143997876692082712) (lf 1143997876692082712)))) (node (node (node (lf 9961593105864873598986) (lf 1117009263874179139) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 138001394393267) (lf 7896017206044386557996) (lf 138001394393267) (lf 138001394393267)) (node (lf 122610245066955) (lf 1157562557281550418) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 801725403852324890) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 9371765723749927010320) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 9150512912042392404040) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 9224317869750525509644) (lf 1827025) (lf 1827025)) (node (lf 3195211) (lf 108862791794726) (lf 3195211) (lf 3195211))) (node (node (lf 100617059377319) (lf 8855148809891132719132) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465414) (lf 17247830036) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991998988336) (lf 945838390622994452) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3187075) (lf 137454926381166) (lf 3187075) (lf 3187075))) (node (node (lf 12215287987) (lf 8043564129339985739806) (lf 12215287987) (lf 12215287987)) (node (lf 65426780905495) (lf 11946696754) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672658419772) (lf 82470620135446) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 837756396606275614)))) (node (node (node (node (lf 1630351) (lf 819749694678155308) (lf 1630351) (lf 1630351)) (node (lf 34638307680295) (lf 7896134291938117009438) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571222) (lf 15973228654) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106334) (lf 891795196571336726) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7674638256168252850316) (lf 8043465042451602014224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107357) (lf 8855419034664868462636) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 7453124193896525578252) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 9224443978236673507354) (lf 3490079) (lf 3490079))) (node (node (lf 121506572230797) (lf 6641539518842936737816) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430101703) (lf 10805673996) (lf 14430101703) (lf 14430101703)) (node (lf 1621361844068098120) (lf 9076491716680959082510) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3408225) (lf 945847188192903206) (lf 3408225) (lf 3408225))) (node (node (lf 12617908397) (lf 8043591149838238384156) (lf 12617908397) (lf 12617908397)) (node (lf 8781650092566125265038) (lf 747686059164614682) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1684415537923154006) (lf 851988) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 756683906732064784) (lf 9224317901636362715206) (lf 756683906732064784) (lf 756683906732064784)))) (node (node (node (lf 1812062219) (lf 963865983540813870) (lf 1812062219) (lf 1812062219)) (node (lf 9076626847213796245654) (lf 7822230227550390878248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 97867340283954) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 1071939182471790614) (lf 3227907) (lf 3227907))) (node (node (lf 1252030385236410391) (lf 6346391609265000529936) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325103) (lf 9372062977818008420398) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 9395535884) (lf 6376087639) (lf 6376087639)) (node (lf 3457327) (lf 909824986230177828) (lf 3457327) (lf 3457327))) (node (node (lf 86441664369572614550765582) (lf 7822194189957278826520) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 99740291179273090748661770) (lf 801729253887852558) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930605) (lf 135249460641806) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178861) (lf 130855172161606) (lf 3178861) (lf 3178861))) (node (node (lf 1071961176731410598) (lf 7822338307344378200092) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432081) (lf 1318948) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445145505848) (lf 111057654333460) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 774702703288090648) (lf 1107996566927245386) (lf 774702703288090648) (lf 774702703288090648)))) (node (node (node (lf 918828892453732493) (lf 1135009369000796218) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 9298239969427482083368) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694859) (lf 945866983227408458) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244301) (lf 115459056353306) (lf 3244301) (lf 3244301))) (node (node (lf 101165808427158) (lf 7600833256674315042832) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564857) (lf 9372080996614564446262) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 7453376395475658784780) (lf 14967038111) (lf 14967038111)) (node (lf 3473729) (lf 111058459639844) (lf 3473729) (lf 3473729))) (node (node (lf 319523) (lf 6198817663272125448220) (lf 319523) (lf 319523)) (node (lf 13758980237) (lf 17247272980) (lf 13758980237) (lf 13758980237)) (node (lf 13503584176538449985582) (lf 9076707889463073259534) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3211639) (lf 137453047332946) (lf 3211639) (lf 3211639))) (node (node (lf 11879686313) (lf 6862945487022662680606) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 11141390374) (lf 1744981) (lf 1744981)) (node (lf 139105067032763) (lf 7305604289999667413014) (lf 139105067032763) (lf 139105067032763)) (node (lf 837755297094647836) (lf 1126015363751706706) (lf 837755297094647836) (lf 837755297094647836)))) (node (node (node (lf 113810124972175) (lf 1135024762163740707) (lf 113810124972175) (lf 113810124972175)) (node (lf 1126004373065261234) (lf 9297969755648862617644) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245001371) (lf 10805477480) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 891797396399898650) (lf 3424537) (lf 3424537))) (node (node (lf 10404369013426501148682) (lf 7896107262643771342864) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 614467) (lf 8855365009061525962828) (lf 614467) (lf 614467)) (node (lf 1810641) (lf 747675606019375118) (lf 1810641) (lf 1810641)) (node (lf 3359055) (lf 11140956198) (lf 3359055) (lf 3359055))) (node (node (lf 26940786663461) (lf 6641584557038233780252) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967755) (lf 137449758998548) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541456) (lf 891797393312530452) (lf 140753663541456) (lf 140753663541456)) (node (lf 3391869) (lf 891810590539431986) (lf 3391869) (lf 3391869))) (node (node (lf 33538661834789) (lf 7896017198347805163550) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415315) (lf 13288874054) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067049149) (lf 91269531746326) (lf 139105067049149) (lf 139105067049149)) (lf 1080950779504255006)))) (node (node (node (node (lf 108862792450190) (lf 927836086473351212) (lf 108862792450190) (lf 108862792450190)) (node (lf 34638307581975) (lf 9150548917749667250206) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 2105460) (lf 1777753) (lf 1777753)) (node (lf 9445881518900173848766) (lf 8781559988681230073878) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 46731190542357) (lf 6420169578360718196752) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091061) (lf 7600896323561772761134) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 945832893064839180) (lf 8389369885) (lf 8389369885)) (node (lf 3227941) (lf 909818389160312868) (lf 3227941) (lf 3227941))) (node (node (lf 990895282853224588) (lf 7895918115857467949080) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12101532535098593321030) (lf 1107974028415385612) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7449976939) (lf 78072305188878) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 111062620389426) (lf 3514795) (lf 3514795))) (node (node (lf 103365905588364) (lf 8043600157037493141532) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465225) (lf 17248239642) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672183) (lf 16509747220) (lf 140204444672183) (lf 140204444672183)) (node (lf 810727102260609040) (lf 1126008766681907270) (lf 810727102260609040) (lf 810727102260609040)))) (node (node (node (lf 24740957921293) (lf 837768491234181172) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 9371765736944066543656) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 1107983375673507890) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 801725399423025178) (lf 3318163) (lf 3318163))) (node (node (lf 118208171548823) (lf 7895918111459421437968) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 9298113875234985246772) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 7453232280287582666764) (lf 6376054863) (lf 6376054863)) (node (lf 3277107) (lf 1071954575231434788) (lf 3277107) (lf 3277107))) (node (node (lf 8191210140627843104910) (lf 6715425574329711493144) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119860593524939) (lf 88520216346638) (lf 119860593524939) (lf 119860593524939)) (node (lf 13429788193594314407980) (lf 8781451897892126474254) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3285391) (lf 115462277578826) (lf 3285391) (lf 3285391))) (node (node (lf 1071961176664227982) (lf 8043735265026314502172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 108862456250404) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 115455700910100) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 900803493190197272) (lf 1107996566927278154) (lf 900803493190197272) (lf 900803493190197272)))) (node (node (node (lf 25840603766799) (lf 1135017065582231619) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 6641611587432091074604) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 141300801044554) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457297) (lf 10335715354) (lf 3457297) (lf 3457297))) (node (node (lf 118759605141657) (lf 9150359758868735950864) (lf 118759605141657) (lf 118759605141657)) (node (lf 1548473) (lf 8043744288718243676218) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 7748542315054057996300) (lf 778333) (lf 778333)) (node (lf 3162439) (lf 1071972167417741348) (lf 3162439) (lf 3162439))) (node (node (lf 1315079681179164706) (lf 6715326497336932417564) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 990906280989769868) (lf 1318932) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773255855) (lf 8781596013080202592270) (lf 140203773255855) (lf 140203773255855)) (node (lf 3342711) (lf 16509747304) (lf 3342711) (lf 3342711))) (node (node (lf 16174686377) (lf 6641602572536254922782) (lf 16174686377) (lf 16174686377)) (node (lf 14564368595) (lf 909818394999078950) (lf 14564368595) (lf 14564368595)) (node (lf 1144052860663316666) (lf 693636813771980822) (lf 1144052860663316666) (lf 1144052860663316666)) (node (lf 1080949679992627228) (lf 1126030756914511980) (lf 1080949679992627228) (lf 1080949679992627228)))) (node (node (node (lf 113811198828687) (lf 1135039055815114819) (lf 113811198828687) (lf 113811198828687)) (node (lf 1126004372998078618) (lf 8855274919476792344620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003407790235) (lf 10805477484) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244315) (lf 9076707896060143026202) (lf 3244315) (lf 3244315))) (node (node (lf 120409073901723) (lf 9371864802941729341456) (lf 120409073901723) (lf 120409073901723)) (node (lf 1745097) (lf 9372062994310682837068) (lf 1745097) (lf 1745097)) (node (lf 2105561) (lf 78073110364174) (lf 2105561) (lf 2105561)) (node (lf 3227987) (lf 137450094542886) (lf 3227987) (lf 3227987))) (node (node (lf 7046766629) (lf 6641602571436743295004) (lf 7046766629) (lf 7046766629)) (node (lf 122609439695047) (lf 17248206870) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867093) (lf 84670180179988) (lf 68727597867093) (lf 68727597867093)) (node (lf 3359103) (lf 97863783481394) (lf 3359103) (lf 3359103))) (node (node (lf 31339638464533) (lf 9371765731446508404766) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 13557047370) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754468700348) (lf 108861718052886) (lf 140754468700348) (lf 140754468700348)) (lf 783718698635870248)))) (node (node (node (node (lf 4899282969) (lf 1080958476085649452) (lf 4899282969) (lf 4899282969)) (node (lf 105015642841255) (lf 9298140884738121613342) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401625) (lf 16778215457) (lf 5973401625) (lf 5973401625)) (node (lf 1056881) (lf 945838392099880982) (lf 1056881) (lf 1056881))) (node (node (lf 1243039678521868309) (lf 7379400270195359711248) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4228341815) (lf 9371783754641110941742) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 6567716507153875517452) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 14093533220) (lf 3162407) (lf 3162407))) (node (node (lf 52228882915351) (lf 6641584554839210524696) (lf 52228882915351) (lf 52228882915351)) (node (lf 1663051) (lf 725164211931660302) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 97866064740366) (lf 7449960523) (lf 7449960523)) (node (lf 3228003) (lf 130853829984306) (lf 3228003) (lf 3228003))) (node (node (lf 61026049777679) (lf 8043618171436002656284) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 909815645750247450) (lf 7583965257) (lf 7583965257)) (node (lf 139654621749430) (lf 97863783038996) (lf 139654621749430) (lf 139654621749430)) (node (lf 954842291477438480) (lf 945866979402203210) (lf 954842291477438480) (lf 954842291477438480)))) (node (node (node (lf 9887797112474236461066) (lf 1080963973643788342) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3825541145) (lf 8855337967672552390696) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 1157536168196784198) (lf 16711884953) (lf 16711884953)) (node (lf 3482023) (lf 84669374955546) (lf 3482023) (lf 3482023))) (node (node (lf 14429905047) (lf 7527028265980833103888) (lf 14429905047) (lf 14429905047)) (node (lf 17114325151) (lf 8855274924974350483510) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 111060070252556) (lf 6375989279) (lf 6375989279)) (node (lf 3408183) (lf 108858631045156) (lf 3408183) (lf 3408183))) (node (node (lf 270365) (lf 9150395792063801491480) (lf 270365) (lf 270365)) (node (lf 14631420107) (lf 88520216444942) (lf 14631420107) (lf 14631420107)) (node (lf 69826572574827) (lf 8781541969884674048014) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457393) (lf 13556940874) (lf 3457393) (lf 3457393))) (node (node (lf 3288703017) (lf 9371909845535072895004) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157712302146) (lf 17247830052) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827377979451) (lf 130849266532372) (lf 69827377979451) (lf 69827377979451)) (node (lf 1080947480969109528) (lf 1126010965705261130) (lf 1080947480969109528) (lf 1080947480969109528)))) (node (node (node (lf 43432789794827) (lf 1117005965339246659) (lf 43432789794827) (lf 43432789794827)) (node (lf 67623924949019) (lf 7379508371979579588652) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733439179) (lf 1107996569813041226) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277077) (lf 7748434236359582302234) (lf 3277077) (lf 3277077))) (node (node (lf 50029859676187) (lf 7527055287578597376016) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 9371927876426256826426) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 9076707888363561631756) (lf 1056857) (lf 1056857)) (node (lf 3293511) (lf 135247849947172) (lf 3293511) (lf 3293511))) (node (node (lf 10846928735012546469922) (lf 7600770212876601507868) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 43435743043599) (lf 108862456250388) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788145326) (lf 1107963581578510350) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3449251) (lf 16509747308) (lf 3449251) (lf 3449251))) (node (node (lf 1378133375302656034) (lf 7895981169550786134046) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 65426915254355) (lf 1157560355305472038) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732084845) (lf 801723200399769622) (lf 68727732084845) (lf 68727732084845)) (lf 756691603313459230))) (node (node (node (lf 26939175854093) (lf 1144052852273938499) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124061) (lf 8855337969871575646252) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 1157560360137310318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440925) (lf 9076743924857162055706) (lf 3440925) (lf 3440925))) (node (node (lf 119859250954395) (lf 6198808653873847435288) (lf 119859250954395) (lf 119859250954395)) (node (lf 47834058006599) (lf 9372062995410194464846) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 675618016410648590) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424597) (lf 7453376409769309945894) (lf 3424597) (lf 3424597))) (node (node (lf 12349415590) (lf 7822194192156302082076) (lf 12349415590) (lf 12349415590)) (node (lf 122609439694991) (lf 88520753250326) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675407239156768852) (lf 11140382740) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3473791) (lf 909835983359918150) (lf 3473791) (lf 3473791))) (node (node (lf 103366442524850) (lf 8043618172535514284062) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804116164807) (lf 17248698450) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186634747998) (lf 10067214358) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 927833887450095656))))) (node (node (node (node (node (lf 141841429446666) (lf 1144006672785104936) (lf 141841429446666) (lf 141841429446666)) (node (lf 1499191) (lf 7600959365160463040542) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 884769) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578889951) (lf 7453286328980669349910) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 114908697059469) (lf 6420151563962208682000) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 8855364991469339918380) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 639588115316588556) (lf 8389369947) (lf 8389369947)) (node (lf 3408159) (lf 1071941381092376602) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280084) (lf 8043483061248158040088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 76974471151628) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 7453178238191565750286) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490139) (lf 909818391979180070) (lf 3490139) (lf 3490139))) (node (node (lf 33538124849165) (lf 8043564128240474112028) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 1125988427595989014) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511255) (lf 13288128532) (lf 69827109511255) (lf 69827109511255)) (node (lf 702640711203520528) (lf 945864780378947654) (lf 702640711203520528) (lf 702640711203520528)))) (node (node (node (lf 1006739467) (lf 819750794189783086) (lf 1006739467) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 8855220874082240544808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 909824992068845618) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 9224317875248083648534) (lf 3162371) (lf 3162371))) (node (node (lf 47830836387863) (lf 9150287701274697891856) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 9298086850338686091310) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 84671790792716) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 16509747236) (lf 3326247) (lf 3326247))) (node (node (lf 52228882882575) (lf 9297915701458217795608) (lf 52228882882575) (lf 52228882882575)) (node (lf 58829979607051) (lf 9529729038) (lf 58829979607051) (lf 58829979607051)) (node (lf 68726792478797) (lf 9530343438) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211625) (lf 115462009143366) (lf 3211625) (lf 3211625))) (node (node (lf 131404458746023) (lf 7527172387765978988572) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448465) (lf 1107974029354909722) (lf 14027448465) (lf 14027448465)) (node (lf 66528440393833) (lf 1071965570347876372) (lf 66528440393833) (lf 66528440393833)) (node (lf 711652308504789016) (lf 111057923014730) (lf 711652308504789016) (lf 711652308504789016)))) (node (node (node (lf 112160656195725) (lf 1080966172667043898) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622839) (lf 9150512894450206359592) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195859) (lf 108862456627270) (lf 67626341195859) (lf 67626341195859)) (node (lf 3260681) (lf 97866870046746) (lf 3260681) (lf 3260681))) (node (node (lf 5972893719) (lf 6862963493724590800912) (lf 5972893719) (lf 5972893719)) (node (lf 466993) (lf 9150666024534118629430) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 9396191244) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 111057654333476) (lf 3350935) (lf 3350935))) (node (node (lf 1319065) (lf 7822347312344609701912) (lf 1319065) (lf 1319065)) (node (lf 14027432139) (lf 88521021014036) (lf 14027432139) (lf 14027432139)) (node (lf 13503584177088541573198) (lf 909805197302775822) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3277173) (lf 130855977467986) (lf 3277173) (lf 3277173))) (node (node (lf 11879702697) (lf 6346436652957855711262) (lf 11879702697) (lf 11879702697)) (node (lf 14363033811) (lf 137449758998564) (lf 14363033811) (lf 14363033811)) (node (lf 13946306041455445884986) (lf 135247849947156) (lf 13946306041455445884986) (lf 13946306041455445884986)) (node (lf 711654507528044572) (lf 1126015363751673938) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 10671497359) (lf 1135023662652096579) (lf 10671497359) (lf 10671497359)) (node (lf 138001528610995) (lf 8043591158634331406380) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003676356819) (lf 10805411944) (lf 138003676356819) (lf 138003676356819)) (node (lf 3277079) (lf 7748524308352129875994) (lf 3277079) (lf 3277079))) (node (node (lf 10404224882845128286218) (lf 8043618164838932889616) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105505) (lf 9371873840927309676616) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 9224443970540092112908) (lf 2105567) (lf 2105567)) (node (lf 3244363) (lf 111061815083046) (lf 3244363) (lf 3244363))) (node (node (lf 12282355879) (lf 9150296715071022415900) (lf 12282355879) (lf 12282355879)) (node (lf 100948774286038799349235726) (lf 10805411860) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225898279995991730552880) (lf 82470620020756) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3219847) (lf 16509747316) (lf 3219847) (lf 3219847))) (node (node (lf 12483723443) (lf 6715425577628246376478) (lf 12483723443) (lf 12483723443)) (node (lf 103367511432038939215151126) (lf 11946434610) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658288700) (lf 1071939182068531222) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 900806791725080606)))) (node (node (node (node (lf 1368215) (lf 837764093187670060) (lf 1368215) (lf 1368215)) (node (lf 30239992635415) (lf 9150512888952648220702) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 17248927854) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 7748542320551616135190) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 936845490254913678) (lf 5829873768000938803216) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16980091067) (lf 9298276000423524368428) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 693631310173995020) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 1107970178648277018) (lf 3522847) (lf 3522847))) (node (node (lf 990879889489084556) (lf 6862900447727854010392) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117661570236615) (lf 891801246301208588) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621361844068098088) (lf 9529753614) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440993) (lf 945847188461338662) (lf 3440993) (lf 3440993))) (node (node (lf 11812577420) (lf 9150395794262824747036) (lf 11812577420) (lf 11812577420)) (node (lf 8781650092016033906830) (lf 1157516374034399258) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1684412239320891446) (lf 884756) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 774698305241579536) (lf 108858899759174) (lf 774698305241579536) (lf 774698305241579536)))) (node (node (node (lf 5033287691) (lf 1080959575597277230) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651826838) (lf 8855247895680004816936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 1071954578654478386) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 9224443976037650251798) (lf 3252619) (lf 3252619))) (node (node (lf 1252047977422454807) (lf 6862900443329807499280) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325087) (lf 7896026217641687826484) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 909804095509135372) (lf 6376087631) (lf 6376087631)) (node (lf 3506479) (lf 945853783786012708) (lf 3506479) (lf 3506479))) (node (node (lf 7010483411371519295630) (lf 8043555118842196099096) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 99740291233316286277107722) (lf 891801246435426318) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722466349) (lf 137448483930126) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244397) (lf 13288505414) (lf 3244397) (lf 3244397))) (node (node (lf 1071953480082833550) (lf 8043699236229295472668) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948553) (lf 2105380) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955257345633878072) (lf 1071967769371164692) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 783709902542848024) (lf 1126010965705162826) (lf 783709902542848024) (lf 783709902542848024)))) (node (node (node (lf 1171471) (lf 954873077803057219) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 9372026945722454507560) (lf 12416524441) (lf 12416524441)) (node (lf 50033349713947) (lf 1157540566511796298) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 10335617050) (lf 3293453) (lf 3293453))) (node (node (lf 118757994471574) (lf 7895981161854204739600) (lf 118757994471574) (lf 118757994471574)) (node (lf 1564849) (lf 8043699252721969889338) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 7748524300655548481548) (lf 17114587343) (lf 17114587343)) (node (lf 3506497) (lf 1107996566926999588) (lf 3506497) (lf 3506497))) (node (node (lf 417827) (lf 6346391615862070296604) (lf 417827) (lf 417827)) (node (lf 121509793849485) (lf 91270269943828) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735759) (lf 9224281842053018107918) (lf 140203907735759) (lf 140203907735759)) (node (lf 3252619) (lf 884840) (lf 3252619) (lf 3252619))) (node (node (lf 11879686289) (lf 7895963155152276619294) (lf 11879686289) (lf 11879686289)) (node (lf 64327403610195) (lf 17248337958) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204578660539) (lf 7748326147769501958166) (lf 140204578660539) (lf 140204578660539)) (node (lf 900805692213452828) (lf 1071972167820623954) (lf 900805692213452828) (lf 900805692213452828)))) (node (node (node (lf 113811198713999) (lf 1117024657037197347) (lf 113811198713999) (lf 113811198713999)) (node (lf 9224227824150620029082) (lf 9371756731943835041836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 17247928424) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490073) (lf 9224263834251578359834) (lf 3490073) (lf 3490073))) (node (node (lf 102815008792731) (lf 7600977371862391160848) (lf 102815008792731) (lf 102815008792731)) (node (lf 680003) (lf 9298086866831360507980) (lf 680003) (lf 680003)) (node (lf 2105565) (lf 9529622542) (lf 2105565) (lf 2105565)) (node (lf 3457359) (lf 130853024677926) (lf 3457359) (lf 3457359))) (node (node (lf 2751782949) (lf 6715371533333206204444) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 1157516373765963798) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541424) (lf 909811792090447892) (lf 140753663541424) (lf 140753663541424)) (node (lf 3416479) (lf 8781560004074392862770) (lf 3416479) (lf 3416479))) (node (node (lf 29140480991253) (lf 8043591150937750011934) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 17248600134) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754468946140) (lf 7453232285785140805654) (lf 140754468946140) (lf 140754468946140)) (lf 1116979577060089886)))) (node (node (node (node (lf 2751668241) (lf 963864884028997667) (lf 2751668241) (lf 2751668241)) (node (lf 65424633159703) (lf 9298122870339612098590) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 16509747233) (lf 5973401685) (lf 5973401685)) (node (lf 1056895) (lf 909809595886157846) (lf 1056895) (lf 1056895))) (node (node (lf 46732801155093) (lf 6641530507245635469328) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 8043618181331607306286) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 1125976880844013580) (lf 14832853205) (lf 14832853205)) (node (lf 3260709) (lf 11945787428) (lf 3260709) (lf 3260709))) (node (node (lf 1302559) (lf 8043492068447412797464) (lf 1302559) (lf 1302559)) (node (lf 14027399367) (lf 1125988426924900364) (lf 14027399367) (lf 14027399367)) (node (lf 8255283307) (lf 91268994875406) (lf 8255283307) (lf 8255283307)) (node (lf 3539297) (lf 115460666966066) (lf 3539297) (lf 3539297))) (node (node (lf 1433647) (lf 7379535384781250838556) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 801729254693158938) (lf 5436465169) (lf 5436465169)) (node (lf 136905775308983) (lf 16778215444) (lf 136905775308983) (lf 136905775308983)) (node (lf 837748700024881168) (lf 1071965570348187718) (lf 837748700024881168) (lf 837748700024881168)))) (node (node (node (lf 42333143965709) (lf 1080962874132160564) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 8043618178033072422952) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 1157560356110778418) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 891797393312612378) (lf 3326211) (lf 3326211))) (node (node (lf 118209782161559) (lf 8043492064049366286352) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325175) (lf 9150666023434607001652) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 747674511742386188) (lf 8523604055) (lf 8523604055)) (node (lf 3309875) (lf 1107983372787269668) (lf 3309875) (lf 3309875))) (node (node (lf 8191210140627843072142) (lf 7822230218754297856024) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119860593524939) (lf 141296774479886) (lf 119860593524939) (lf 119860593524939)) (node (lf 13429734148749316948012) (lf 7453376396575170412558) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3309935) (lf 13556842570) (lf 3309935) (lf 3309935))) (node (node (lf 3288719405) (lf 9298113862040845713436) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 111061479538724) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754200232120) (lf 115455969345556) (lf 140754200232120) (lf 140754200232120)) (node (lf 927825091356811288) (lf 1126010965705195594) (lf 927825091356811288) (lf 927825091356811288)))) (node (node (node (lf 43432789811215) (lf 1144024264971190339) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624059232283) (lf 7600842279266732589100) (lf 67624059232283) (lf 67624059232283)) (node (lf 104575551798932480008470554) (lf 1071967772794011722) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3490065) (lf 135250265948186) (lf 3490065) (lf 3490065))) (node (node (lf 1269787) (lf 9371720687753653223440) (lf 1269787) (lf 1269787)) (node (lf 1548465) (lf 8855419042361449857082) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 909804097522712588) (lf 778329) (lf 778329)) (node (lf 3211591) (lf 1126015363751493668) (lf 3211591) (lf 3211591))) (node (node (lf 1315079681447600162) (lf 6862900449926877265948) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1695823) (lf 1056788) (lf 1695823) (lf 1695823)) (node (lf 139654084813006) (lf 9076743918260092289038) (lf 139654084813006) (lf 139654084813006)) (node (lf 3375481) (lf 16778215528) (lf 3375481) (lf 3375481))) (node (node (lf 16174686353) (lf 6862963501421172195358) (lf 16174686353) (lf 16174686353)) (node (lf 14832804051) (lf 91270270484518) (lf 14832804051) (lf 14832804051)) (node (lf 138555311210682) (lf 9076491721079005593622) (lf 138555311210682) (lf 138555311210682)) (lf 1116978477548462108))) (node (node (node (lf 927837191354318991) (lf 1144046255204073539) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548349) (lf 7527172396562072010796) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 17247928428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 945840591391571994) (lf 3277083) (lf 3277083))) (node (node (lf 102265185861787) (lf 9372026932528314974224) (lf 102265185861787) (lf 102265185861787)) (node (lf 1745101) (lf 9372081008709192351820) (lf 1745101) (lf 1745101)) (node (lf 1777825) (lf 1107963581577723918) (lf 1777825) (lf 1777825)) (node (lf 3277139) (lf 7453286337776762372134) (lf 3277139) (lf 3277139))) (node (node (lf 101166882300070) (lf 6862963500321660567580) (lf 101166882300070) (lf 101166882300070)) (node (lf 131405532717255) (lf 1157522970835828758) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 294932) (lf 68727597867061) (lf 68727597867061)) (node (lf 3383707) (lf 97864320352306) (lf 3383707) (lf 3383707))) (node (node (lf 33538661720085) (lf 7379535385880762466334) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 17248632906) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089087) (lf 111060741341206) (lf 2089087) (lf 2089087)) (lf 810740296400142376)))) (node (node (node (node (lf 145138219417616) (lf 1116987273641484332) (lf 145138219417616) (lf 145138219417616)) (node (lf 100617327796375) (lf 9371927861033094037534) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 16778535034) (lf 5973385289) (lf 5973385289)) (node (lf 2105599) (lf 945838392368316438) (lf 2105599) (lf 2105599))) (node (node (lf 1243039680132481045) (lf 7526974222785304559632) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228341807) (lf 7600959373956556062766) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 7453160222693544607756) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 852004) (lf 3211559) (lf 3211559))) (node (node (lf 34636696870927) (lf 6715371531134182948888) (lf 34636696870927) (lf 34636696870927)) (node (lf 50033081294923) (lf 88520215789582) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266891) (lf 108861181181966) (lf 8255266891) (lf 8255266891)) (node (lf 3260771) (lf 11946328114) (lf 3260771) (lf 3260771))) (node (node (lf 11142328850567662002190) (lf 8855274910680699322396) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7583965201) (lf 945844442769276954) (lf 7583965201) (lf 7583965201)) (node (lf 136356019486902) (lf 909835981346619412) (lf 136356019486902) (lf 136356019486902)) (node (lf 1080943082922860560) (lf 945866979670638666) (lf 1080943082922860560) (lf 1080943082922860560)))) (node (node (node (lf 9887797121270329483274) (lf 1116992771199623222) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8120639513) (lf 9298059825442386935848) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 945864784204152902) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 1071941381091786778) (lf 3514795) (lf 3514795))) (node (node (lf 963870386419859607) (lf 8043537100045640073232) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 516157) (lf 9150422830154240180278) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 115458116829196) (lf 8523603999) (lf 8523603999)) (node (lf 3359035) (lf 108858899480612) (lf 3359035) (lf 3359035))) (node (node (lf 270361) (lf 9297969744653746339864) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 141296774578190) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 891790799330131982) (lf 69826572574799) (lf 69826572574799)) (node (lf 3482023) (lf 135253487173706) (lf 3482023) (lf 3482023))) (node (node (lf 3288702993) (lf 8855419025868775440412) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846519874) (lf 10805411876) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 68727732002875) (lf 7785480212) (lf 68727732002875) (lf 68727732002875)) (node (lf 1080947480969371672) (lf 9224480033421971603530) (lf 1080947480969371672) (lf 1080947480969371672)))) (node (node (node (lf 43433863536651) (lf 1135020364117164099) (lf 43433863536651) (lf 43433863536651)) (node (lf 11584834534455804051482) (lf 7527082324569524437036) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 138003542139091) (lf 1157560357721391178) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293461) (lf 801725403047018522) (lf 3293461) (lf 3293461))) (node (node (lf 50029725442059) (lf 7600842263873569800208) (lf 50029725442059) (lf 50029725442059)) (node (lf 1515681) (lf 8855355999663247949896) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 945832894541742092) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3342663) (lf 130849669234724) (lf 3342663) (lf 3342663))) (node (node (lf 1324083581899038754) (lf 7822131141761518780444) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 61028197556239) (lf 111061479538708) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654017433774) (lf 693636807732150292) (lf 139654017433774) (lf 139654017433774)) (node (lf 3473785) (lf 16778215532) (lf 3473785) (lf 3473785))) (node (node (lf 1378133375436873762) (lf 8043555122140730982430) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 65426781003847) (lf 1125991177113255974) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727732084797) (lf 891795194289356822) (lf 68727732084797) (lf 68727732084797)) (lf 774706001822973982))) (node (node (node (lf 3288473613) (lf 5756068777307456864272) (lf 3288473613) (lf 3288473613)) (node (lf 8389107771) (lf 9150485875051465343020) (lf 8389107771) (lf 8389107771)) (node (lf 9224362949183415074970) (lf 1126030759531855982) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473693) (lf 84669643948058) (lf 3473693) (lf 3473693))) (node (node (lf 119859250970779) (lf 6346382606463792283672) (lf 119859250970779) (lf 119859250970779)) (node (lf 12027664488512367419458) (lf 9298276037806919712880) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 876611) (lf 9076473702282449567758) (lf 876611) (lf 876611)) (node (lf 3359063) (lf 7748542329347709157414) (lf 3359063) (lf 3359063))) (node (node (lf 101166882300070) (lf 9297933718055750565916) (lf 101166882300070) (lf 101166882300070)) (node (lf 131405532717199) (lf 141297311383574) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675407239156768820) (lf 945847186716147732) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3506559) (lf 909835983628353606) (lf 3506559) (lf 3506559))) (node (node (lf 103366442524850) (lf 8855274911780210950174) (lf 103366442524850) (lf 103366442524850)) (node (lf 118211661586583) (lf 852001) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711704186634616894) (lf 130851950936086) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 954855485616971816))))) (node (node (node (node (node (lf 1237135) (lf 783720897659125804) (lf 1237135) (lf 1237135)) (node (lf 31339772796967) (lf 7896125284738862252062) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 1319020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578824415) (lf 801723204829069334) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 792721505079378060) (lf 7526956208386795044880) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12685107381) (lf 9150539918246993887276) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 78074720927756) (lf 6241869853) (lf 6241869853)) (node (lf 3440927) (lf 84670180851738) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280076) (lf 6198817661073102192664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13893181639) (lf 725164211797442572) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 7748326143371455447054) (lf 62129453998121) (lf 62129453998121)) (node (lf 3318163) (lf 9076707902657212792870) (lf 3318163) (lf 3318163))) (node (node (lf 59926403915789) (lf 6862999529118679597084) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781587041621250719886) (lf 1157562553255018518) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69827109511223) (lf 13556596756) (lf 69827109511223) (lf 69827109511223)) (node (lf 711647908310794256) (lf 945864780647383110) (lf 711647908310794256) (lf 711647908310794256)))) (node (node (node (lf 1812045835) (lf 900815587818102830) (lf 1812045835) (lf 1812045835)) (node (lf 9076653869361651925158) (lf 9150368779262130241576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 1157536166854606898) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 1071939182069088278) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 9371648630159615164432) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243487) (lf 9150666020136072118318) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 7453178237092054122508) (lf 16980353181) (lf 16980353181)) (node (lf 3457325) (lf 16778215460) (lf 3457325) (lf 3457325))) (node (node (lf 86441664369572614550798358) (lf 6641602569237720039448) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 99740291233317385855918146) (lf 10805690382) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68726792478765) (lf 130851414065166) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309929) (lf 13288407110) (lf 3309929) (lf 3309929))) (node (node (lf 131403384938639) (lf 8043681221830785957916) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 91270269943844) (lf 14027432137) (lf 14027432137)) (node (lf 66528306077753) (lf 108859436351508) (lf 66528306077753) (lf 66528306077753)) (node (lf 756688302966595608) (lf 1071967769371410506) (lf 756688302966595608) (lf 756688302966595608)))) (node (node (node (lf 112161729937549) (lf 1116994970222878778) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416622761) (lf 8855392010868080934952) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195851) (lf 1107994370789785670) (lf 67626341195851) (lf 67626341195851)) (node (lf 3293449) (lf 108861986488346) (lf 3293449) (lf 3293449))) (node (node (lf 3825410069) (lf 7379472327789397770256) (lf 3825410069) (lf 3825410069)) (node (lf 96718788214909369626001440) (lf 9372026953419035902006) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 135249326424076) (lf 14967038159) (lf 14967038159)) (node (lf 3375425) (lf 111057922768932) (lf 3375425) (lf 3375425))) (node (node (lf 1319057) (lf 9372026936926361485336) (lf 1319057) (lf 1319057)) (node (lf 114912724082829) (lf 84671052595220) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584177088541573166) (lf 8781559984283183562766) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3309941) (lf 14093811794) (lf 3309941) (lf 3309941))) (node (node (lf 11879702673) (lf 6641584558137745408030) (lf 11879702673) (lf 11879702673)) (node (lf 14631469267) (lf 141304022384676) (lf 14631469267) (lf 14631469267)) (node (lf 13946297033705294348346) (lf 693636808403271702) (lf 13946297033705294348346) (lf 13946297033705294348346)) (node (lf 756690503801831452) (lf 115456506429522) (lf 756690503801831452) (lf 756690503801831452)))) (node (node (node (lf 13892722831) (lf 1080981565829988387) (lf 13892722831) (lf 13892722831)) (node (lf 138001260109979) (lf 8855247897879028072492) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245066907) (lf 17247862888) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 891797395863027738) (lf 3293463) (lf 3293463))) (node (node (lf 10404368998033204142090) (lf 7527172381168909221904) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9445588753034933305504) (lf 9372026963314640552008) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 675618010907705358) (lf 1826977) (lf 1826977)) (node (lf 3342667) (lf 115459861659686) (lf 3342667) (lf 3342667))) (node (node (lf 100067236446375) (lf 9297870667660967264284) (lf 100067236446375) (lf 100067236446375)) (node (lf 100949364644900102929432590) (lf 10805477396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279994892218925104) (lf 10334978068) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3244411) (lf 16778215540) (lf 3244411) (lf 3244411))) (node (node (lf 12483739827) (lf 6862999530218191224862) (lf 12483739827) (lf 12483739827)) (node (lf 103367511432038939215052822) (lf 17248436274) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672121417788) (lf 1107967979624366102) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 927828389891694622)))) (node (node (node (node (lf 1630359) (lf 900814488306475052) (lf 1630359) (lf 1630359)) (node (lf 65424633258023) (lf 9371873817837565493278) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 950305) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099733975230) (lf 909809595080851478) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 936845490254913676) (lf 6198808649475800924176) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12685058221) (lf 6863008546213539004462) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 9395404812) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 11140382756) (lf 3178789) (lf 3178789))) (node (node (lf 990895282853224602) (lf 7600770210677578252312) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1646665) (lf 909815644810723340) (lf 1646665) (lf 1646665)) (node (lf 1621357445551554600) (lf 801718802353258510) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473761) (lf 8781596026274342125606) (lf 3473761) (lf 3473761))) (node (node (lf 103365905588364) (lf 9297969746852769595420) (lf 103365905588364) (lf 103365905588364)) (node (lf 1712209) (lf 10335035418) (lf 1712209) (lf 1712209)) (node (lf 1684415537855774774) (lf 15972810772) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 783705503086960656) (lf 1071965570348154950) (lf 783705503086960656) (lf 783705503086960656)))) (node (node (node (lf 5033385995) (lf 1116988373153112110) (lf 5033385995) (lf 5033385995)) (node (lf 9076653868811560468630) (lf 7896026211044618059816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 97867340349490) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 747682203089272858) (lf 3260675) (lf 3260675))) (node (node (lf 1252047979033067543) (lf 7379409277394614468624) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325179) (lf 9371765743541136310324) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 945832893064970252) (lf 8523604059) (lf 8523604059)) (node (lf 3162419) (lf 97863514603556) (lf 3162419) (lf 3162419))) (node (node (lf 8191075032088930599054) (lf 7379481339386699038744) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99740291233317385788735498) (lf 909815644944941070) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68726792233005) (lf 801718805977251854) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211631) (lf 135253218738246) (lf 3211631) (lf 3211631))) (node (node (lf 1071961176731410574) (lf 9298077833243826683932) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027399313) (lf 97867339808804) (lf 14027399313) (lf 14027399313)) (node (lf 140754200477912) (lf 111058459639828) (lf 140754200477912) (lf 140754200477912)) (node (lf 810731500307120152) (lf 1071967769371443274) (lf 810731500307120152) (lf 810731500307120152)))) (node (node (node (lf 25839664226315) (lf 1080973869248479299) (lf 25839664226315) (lf 25839664226315)) (node (lf 16711622825) (lf 9372062974519473537064) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 111061479784522) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211535) (lf 10335649818) (lf 3211535) (lf 3211535))) (node (node (lf 972878685320454294) (lf 8043555114444149587984) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564833) (lf 8855364999165921312826) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 891789699281633292) (lf 14966972575) (lf 14966972575)) (node (lf 3522881) (lf 1126010965704917028) (lf 3522881) (lf 3522881))) (node (node (lf 29140078370853) (lf 6420178592157042720796) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027432077) (lf 141298384551956) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735727) (lf 945833994053369870) (lf 140203907735727) (lf 140203907735727)) (node (lf 3277175) (lf 15972810856) (lf 3277175) (lf 3277175))) (node (node (lf 16174686381) (lf 8043537107742221467678) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158293) (lf 1157522971909570598) (lf 64327135158293) (lf 64327135158293)) (node (lf 139654890217690) (lf 693636812966674454) (lf 139654890217690) (lf 139654890217690)) (node (lf 918820090991370268) (lf 9076870056433054236754) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 13892837519) (lf 1117024657037197379) (lf 13892837519) (lf 13892837519)) (node (lf 1126004373065261210) (lf 9371765739143089799212) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 120410684874907) (lf 137449758998632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 909811794104107034) (lf 3522841) (lf 3522841))) (node (node (lf 120407194837147) (lf 7896125277042280857616) (lf 120407194837147) (lf 120407194837147)) (node (lf 14295867593) (lf 9298113888429124780108) (lf 14295867593) (lf 14295867593)) (node (lf 1810593) (lf 78072305057806) (lf 1810593) (lf 1810593)) (node (lf 3162451) (lf 11141021734) (lf 3162451) (lf 3162451))) (node (node (lf 57727112241189) (lf 6862945485923151052828) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967751) (lf 10066599958) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731607728) (lf 84669374873620) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3506557) (lf 9076707909254282559538) (lf 3506557) (lf 3506557))) (node (node (lf 64324987412517) (lf 6863008537417445982238) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 13556596769) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754468946108) (lf 747680009300525078) (lf 140754468946108) (lf 140754468946108)) (lf 1134993975838007326)))) (node (node (node (node (lf 4899151889) (lf 963864884029186092) (lf 4899151889) (lf 4899151889)) (node (lf 93696104730989123407855638) (lf 8855419026968287068190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401673) (lf 16510099574) (lf 5973401673) (lf 5973401673)) (node (lf 1056893) (lf 9076707893861119770646) (lf 1056893) (lf 1056893))) (node (node (lf 46732801187861) (lf 6715317483540607893520) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 8855274920576303972398) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 6124994649384040972300) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 13288128548) (lf 3309861) (lf 3309861))) (node (node (lf 17044242358287) (lf 6346436649659320827928) (lf 17044242358287) (lf 17044242358287)) (node (lf 14564270279) (lf 88520215658510) (lf 14564270279) (lf 14564270279)) (node (lf 7315742795) (lf 7453232281387094294542) (lf 7315742795) (lf 7315742795)) (node (lf 3162467) (lf 11946229810) (lf 3162467) (lf 3162467))) (node (node (lf 26941189316623) (lf 7600896313666168111132) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448841) (lf 891801247240732698) (lf 5436448841) (lf 5436448841)) (node (lf 140204310192311) (lf 891810587452260372) (lf 140204310192311) (lf 140204310192311)) (node (lf 918813493921603600) (lf 1071965570750857286) (lf 918813493921603600) (lf 918813493921603600)))) (node (node (node (lf 42334217707533) (lf 1116991671687995444) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639465) (lf 7600959370658021179432) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 1157562555134066738) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 909811792090529818) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 6346436645261274316816) (lf 12282224791) (lf 12282224791)) (node (lf 12819226783) (lf 7896044233139708969014) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 97865930522636) (lf 6376054815) (lf 6376054815)) (node (lf 3326259) (lf 909835981346619428) (lf 3326259) (lf 3326259))) (node (node (lf 1318945) (lf 7896017195049270280216) (lf 1318945) (lf 1318945)) (node (lf 13826097355) (lf 88520216379406) (lf 13826097355) (lf 13826097355)) (node (lf 13429788191944845393964) (lf 7748524301755060109326) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3342703) (lf 13556875338) (lf 3342703) (lf 3342703))) (node (node (lf 3288719377) (lf 8043744272225569259548) (lf 3288719377) (lf 3288719377)) (node (lf 12470404365078758056002) (lf 141300800765988) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 2056315) (lf 115456506216468) (lf 2056315) (lf 2056315)) (node (lf 927825091357073432) (lf 1071967769774112842) (lf 927825091357073432) (lf 927825091357073432)))) (node (node (node (lf 43433863553039) (lf 1080976068271767619) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624193450035) (lf 6715425585324827770924) (lf 67624193450035) (lf 67624193450035)) (node (lf 104576584825608357357961242) (lf 111061479882826) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522833) (lf 137449289236506) (lf 3522833) (lf 3522833))) (node (node (lf 17044376608779) (lf 6715398548333900709904) (lf 17044376608779) (lf 17044376608779)) (node (lf 1548449) (lf 9150566947541339553850) (lf 1548449) (lf 1548449)) (node (lf 1056863) (lf 8781559983183671934988) (lf 1056863) (lf 1056863)) (node (lf 3227975) (lf 7248609316) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 7379409283991684235292) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 2105364) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654084812974) (lf 9224317870850037137422) (lf 139654084812974) (lf 139654084812974)) (node (lf 3408249) (lf 15972810860) (lf 3408249) (lf 3408249))) (node (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 120960776315090) (lf 141298385092646) (lf 120960776315090) (lf 120960776315090)) (node (lf 139654822838458) (lf 747680004066017302) (lf 139654822838458) (lf 139654822838458)) (lf 1134992876326379548))) (node (node (node (lf 1187857) (lf 1135043453861691459) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 7896107278036934131756) (lf 4094124085) (lf 4094124085)) (node (lf 8191345281055680184474) (lf 137449758998636) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375389) (lf 8781596019677272358938) (lf 3375389) (lf 3375389))) (node (node (lf 119857371906203) (lf 9372080975723843518480) (lf 119857371906203) (lf 119857371906203)) (node (lf 14228750536) (lf 9150666037728258162766) (lf 14228750536) (lf 14228750536)) (node (lf 2105553) (lf 82472901722126) (lf 2105553) (lf 2105553)) (node (lf 3293523) (lf 801732000116785190) (lf 3293523) (lf 3293523))) (node (node (lf 101166882300070) (lf 7379472334386467536924) (lf 101166882300070) (lf 101166882300070)) (node (lf 113813078204559) (lf 88520753217558) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 108856349065236) (lf 66528305913909) (lf 66528305913909)) (node (lf 3408255) (lf 97864320385074) (lf 3408255) (lf 3408255))) (node (node (lf 64324987297813) (lf 7600896314765679738910) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068499) (lf 14093533217) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243729007) (lf 115458787917846) (lf 69827243729007) (lf 69827243729007)) (lf 900812289283219496)))) (node (node (node (node (lf 145140366901264) (lf 1135001672419401772) (lf 145140366901264) (lf 145140366901264)) (node (lf 135801968418983) (lf 6641602578033813061672) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901717) (lf 16778272890) (lf 8120901717) (lf 8120901717)) (node (lf 2105597) (lf 8781596017478249103382) (lf 2105597) (lf 2105597))) (node (node (lf 1243039680132513813) (lf 7600761199080276983824) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341791) (lf 8855337970971087274030) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 7748308127873434304524) (lf 16980353237) (lf 16980353237)) (node (lf 3227943) (lf 884772) (lf 3227943) (lf 3227943))) (node (node (lf 52228882915343) (lf 7379454317788934766616) (lf 52228882915343) (lf 52228882915343)) (node (lf 58829979639883) (lf 141296773922830) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930667) (lf 111060204470286) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309923) (lf 135251876560946) (lf 3309923) (lf 3309923))) (node (node (lf 91277957943850287122137102) (lf 9150422815860589019164) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 88521021653018) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371592886) (lf 945864778902454292) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 1116971880478695440) (lf 945866980207509578) (lf 1116971880478695440) (lf 1116971880478695440)))) (node (node (node (lf 95118293082253) (lf 1135007169977540662) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 9371846801737359360040) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978131) (lf 108862456528966) (lf 67626206978131) (lf 67626206978131)) (node (lf 3547567) (lf 1125984577425539098) (lf 3547567) (lf 3547567))) (node (node (lf 1677910037) (lf 6420241635954756255760) (lf 1677910037) (lf 1677910037)) (node (lf 516153) (lf 9371846809433940754486) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 9396092940) (lf 14967070935) (lf 14967070935)) (node (lf 3391803) (lf 108859436351524) (lf 3391803) (lf 3391803))) (node (node (lf 270353) (lf 9371765728147973521432) (lf 270353) (lf 270353)) (node (lf 59928551710733) (lf 1107974028549603342) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 9224263827654508593166) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506545) (lf 137452510462026) (lf 3506545) (lf 3506545))) (node (node (lf 7583703081) (lf 9150566931048665137180) (lf 7583703081) (lf 7583703081)) (node (lf 120410953392339) (lf 130852689133604) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727731871803) (lf 135247849914388) (lf 68727731871803) (lf 68727731871803)) (node (lf 1116976278524944408) (lf 1071972167417921618) (lf 1116976278524944408) (lf 1116976278524944408)))) (node (node (node (lf 43433863667727) (lf 963886874261880867) (lf 43433863667727) (lf 43433863667727)) (node (lf 11585104751533025091610) (lf 7600869300864496861228) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733439131) (lf 1157562556744679498) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326229) (lf 801725403315453978) (lf 3326229) (lf 3326229))) (node (node (lf 50031738724379) (lf 7822230214356251344912) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105529) (lf 9298077857433082495048) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 945832894810177548) (lf 1827037) (lf 1827037)) (node (lf 3424585) (lf 1108016358136594468) (lf 3424585) (lf 3424585))) (node (node (lf 1324087979945549858) (lf 7895918118056491204636) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 52232104501263) (lf 115459526115348) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974385) (lf 10066509844) (lf 1974385) (lf 1974385)) (node (lf 3506553) (lf 15972860014) (lf 3506553) (lf 3506553))) (node (node (lf 102816619602099) (lf 6715398556030482104350) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 1157562554328760358) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732019261) (lf 909809593067274262) (lf 68727732019261) (lf 68727732019261)) (lf 783713199668355102))) (node (node (node (lf 5435957261) (lf 5829855753602429288464) (lf 5435957261) (lf 5435957261)) (node (lf 4094074925) (lf 7600977387255553949740) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956382669815962) (lf 135250735710324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 1071941381092343834) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 6641530511643681980440) (lf 1286173) (lf 1286173)) (node (lf 1468216364308684866) (lf 9372081032898448162936) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 876579) (lf 693632410356760590) (lf 876579) (lf 876579)) (node (lf 3424599) (lf 909818391173873702) (lf 3424599) (lf 3424599))) (node (node (lf 12349472937) (lf 9371720694350722990108) (lf 12349472937) (lf 12349472937)) (node (lf 131406606491847) (lf 1071945232067444758) (lf 131406606491847) (lf 131406606491847)) (node (lf 1675405039931916340) (lf 91266444738580) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3539327) (lf 909835984165224518) (lf 3539327) (lf 3539327))) (node (node (lf 12349513906) (lf 9150422816960100646942) (lf 12349513906) (lf 12349513906)) (node (lf 135804116164759) (lf 1319016) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186097745982) (lf 10067279894) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 1080956277062393896))))) (node (node (node (node (node (lf 1368207) (lf 810742495423397932) (lf 1368207) (lf 1368207)) (node (lf 31339772698647) (lf 8043699237328807100446) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 2105452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310388959) (lf 7453376400973216923670) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 936836693155233932) (lf 7600743184681767469072) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12685107373) (lf 9298113870836938735660) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 7305550241306580729868) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 1125984577426128922) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736230924) (lf 6420178589958019465240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14430052551) (lf 9395511308) (lf 14430052551) (lf 14430052551)) (node (lf 66527500509225) (lf 693632415188598798) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375457) (lf 9224281855247157641254) (lf 3375457) (lf 3375457))) (node (node (lf 11068532865974057410572) (lf 7822230220953321111580) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8781650092566125297806) (lf 88521021095962) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826975031351) (lf 14093533204) (lf 69826975031351) (lf 69826975031351)) (node (lf 711647910458277904) (lf 8781596043866528170054) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 5033271307) (lf 927837185984806947) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651925142) (lf 6715425583125804515368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 97867340251186) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 82471157596182) (lf 3219847) (lf 3219847))) (node (node (lf 47832447049751) (lf 6198817656675055681552) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 9298239972726016966702) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 8781343810401557757964) (lf 1826911) (lf 1826911)) (node (lf 3359023) (lf 891810587452260388) (lf 3359023) (lf 3359023))) (node (node (lf 86441664369572614550798350) (lf 7527046284777389129752) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 99739700883462732043010058) (lf 17248141326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930637) (lf 9530408974) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342697) (lf 13288439878) (lf 3342697) (lf 3342697))) (node (node (lf 855780697969049742) (lf 7600977378459460927516) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 294945) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950812216) (lf 1126008766681628692) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 756688304778575896) (lf 111058459885642) (lf 756688304778575896) (lf 756688304778575896)))) (node (node (node (lf 112161730035853) (lf 1135009369000722467) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416622745) (lf 9150666016837537234984) (lf 12416622745) (lf 12416622745)) (node (lf 67626341195803) (lf 1157562556476244038) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326217) (lf 111061009776666) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252200188107210772) (lf 7527046280379342618640) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564861) (lf 9372062982216054931510) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 137448349712396) (lf 17114587351) (lf 17114587351)) (node (lf 3440961) (lf 1071967769371164708) (lf 3440961) (lf 3440961))) (node (node (lf 303139) (lf 9372080980121890029592) (lf 303139) (lf 303139)) (node (lf 14832738507) (lf 10804822036) (lf 14832738507) (lf 14832738507)) (node (lf 13503521126143666798638) (lf 909805197839646734) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3342709) (lf 135254024044626) (lf 3342709) (lf 3342709))) (node (node (lf 16174686383) (lf 6715371534432717832222) (lf 16174686383) (lf 16174686383)) (node (lf 14631485651) (lf 11140382753) (lf 14631485651) (lf 14631485651)) (node (lf 140204713140443) (lf 84672461881366) (lf 140204713140443) (lf 140204713140443)) (node (lf 774704902311346204) (lf 1108000964973789266) (lf 774704902311346204) (lf 774704902311346204)))) (node (node (node (lf 96217938927759) (lf 1080981565829988419) (lf 96217938927759) (lf 96217938927759)) (node (lf 855787295844221082) (lf 9150395803058917769260) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003676356811) (lf 130852689133672) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326231) (lf 8781541976481743814682) (lf 3326231) (lf 3326231))) (node (node (lf 10404369013426366930954) (lf 7600959357463881646096) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 581699) (lf 9372081006510169096264) (lf 581699) (lf 581699)) (node (lf 1810649) (lf 78067741655054) (lf 1810649) (lf 1810649)) (node (lf 3457357) (lf 11140923430) (lf 3457357) (lf 3457357))) (node (node (lf 1384489) (lf 9371657643955939688476) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 135250735710228) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191877809) (lf 801725399422943252) (lf 132507191877809) (lf 132507191877809)) (node (lf 3277179) (lf 137455463252086) (lf 3277179) (lf 3277179))) (node (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 13288128545) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 1125982378402283542) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 927828389891956766)))) (node (node (node (node (lf 1630375) (lf 918828887084392492) (lf 1630375) (lf 1630375)) (node (lf 65424633258007) (lf 8043744273325080887326) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 1319028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099197104318) (lf 909809595349286934) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 29139004497941) (lf 6346382602065745772560) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 7600878309163263246382) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 909804095509004300) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 801731996492808228) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615939724) (lf 7822131139562495524888) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047028807) (lf 88520082161676) (lf 7047028807) (lf 7047028807)) (node (lf 1621361843598065704) (lf 945833992576598030) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490145) (lf 108863597101106) (lf 3490145) (lf 3490145))) (node (node (lf 12617883788) (lf 6863008536317934354460) (lf 12617883788) (lf 12617883788)) (node (lf 5436465229) (lf 10805788698) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672215) (lf 950292) (lf 140204444672215) (lf 140204444672215)) (node (lf 783705504496336912) (lf 108859436630086) (lf 783705504496336912) (lf 783705504496336912)))) (node (node (node (lf 1155085) (lf 1135002771931029550) (lf 1155085) (lf 1155085)) (node (lf 3825655849) (lf 9150404808059149271080) (lf 3825655849) (lf 3825655849)) (node (lf 14564368585) (lf 141299190497330) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 10335059994) (lf 3293443) (lf 3293443))) (node (node (lf 1252047979033116695) (lf 7526983229984559317008) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819292335) (lf 8043618184630142189620) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 91268860657676) (lf 6376087583) (lf 6376087583)) (node (lf 3195187) (lf 97863783039012) (lf 3195187) (lf 3195187))) (node (node (lf 8191210140627843104918) (lf 7600842268271616311320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 120410416455883) (lf 945844441963970574) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314408012) (lf 801718806245687310) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3244399) (lf 137452242026566) (lf 3244399) (lf 3244399))) (node (node (lf 8781505959783715618958) (lf 8043708243428550230044) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948497) (lf 141299189956644) (lf 16174948497) (lf 16174948497)) (node (lf 140754200477880) (lf 1107996566926999572) (lf 140754200477880) (lf 140754200477880)) (node (lf 900803493189935128) (lf 111058459918410) (lf 900803493189935128) (lf 900803493189935128)))) (node (node (node (lf 43431850270731) (lf 1117002666804314179) (lf 43431850270731) (lf 43431850270731)) (node (lf 16711622809) (lf 9372080988917983051816) (lf 16711622809) (lf 16711622809)) (node (lf 67626072629275) (lf 141300801011786) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244303) (lf 130852219371546) (lf 3244303) (lf 3244303))) (node (node (lf 972878685320454294) (lf 8855211853688846254096) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105535) (lf 9371873833230728282170) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 8781541968785162420236) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 115455700910116) (lf 3547567) (lf 3547567))) (node (node (lf 1315075283132653602) (lf 6641539521041959993372) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14832738445) (lf 270356) (lf 14832738445) (lf 14832738445)) (node (lf 132507191861423) (lf 945833994321805326) (lf 132507191861423) (lf 132507191861423)) (node (lf 3309943) (lf 950376) (lf 3309943) (lf 3309943))) (node (node (lf 11879653521) (lf 6420241643651337650206) (lf 11879653521) (lf 11879653521)) (node (lf 12544200349672429731860) (lf 891803996489564198) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139654890217658) (lf 693636813235109910) (lf 139654890217658) (lf 139654890217658)) (node (lf 981870486714081308) (lf 9224444009022999085138) (lf 981870486714081308) (lf 981870486714081308)))) (node (node (node (lf 13892968591) (lf 1135039055815114787) (lf 13892968591) (lf 13892968591)) (node (lf 1126003273486450842) (lf 7379535393577343860780) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003407855771) (lf 141304022384744) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195163) (lf 909811794909413402) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 9150503874056812068880) (lf 120409073885339) (lf 120409073885339)) (node (lf 1679561) (lf 9372026965513663807564) (lf 1679561) (lf 1679561)) (node (lf 1777873) (lf 78072573493262) (lf 1777873) (lf 1777873)) (node (lf 3195219) (lf 135251071254566) (lf 3195219) (lf 3195219))) (node (node (lf 7046766631) (lf 8855193845887406506012) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967695) (lf 10805755926) (lf 131405666967695) (lf 131405666967695)) (node (lf 140753663295664) (lf 84669643309076) (lf 140753663295664) (lf 140753663295664)) (node (lf 3539325) (lf 945853785262669874) (lf 3539325) (lf 3539325))) (node (node (lf 64324987412501) (lf 8043600158137004769310) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441649815) (lf 13557309514) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606779068) (lf 97866601611286) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 774711499381112872)))) (node (node (node (node (lf 4899282961) (lf 981879282807103532) (lf 4899282961) (lf 4899282961)) (node (lf 101717107957927) (lf 9150566932148176764958) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 17248993398) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 9224281846451064619030) (lf 1056889) (lf 1056889))) (node (node (lf 1243022086335823893) (lf 6862891436130552741904) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16980091037) (lf 9297996778346138517550) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 82472767504396) (lf 16980353243) (lf 16980353243)) (node (lf 3326245) (lf 13556596772) (lf 3326245) (lf 3326245))) (node (node (lf 34636696870935) (lf 6420223625954293252120) (lf 34636696870935) (lf 34636696870935)) (node (lf 118761216090310) (lf 725162012908371982) (lf 118761216090310) (lf 118761216090310)) (node (lf 8255299691) (lf 9076545759876487626766) (lf 8255299691) (lf 8255299691)) (node (lf 3195235) (lf 11946262578) (lf 3195235) (lf 3195235))) (node (node (lf 34637770711055) (lf 7896044218846057807900) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448785) (lf 891797397272313882) (lf 5436448785) (lf 5436448785)) (node (lf 139654621749462) (lf 97863514603540) (lf 139654621749462) (lf 139654621749462)) (node (lf 927820693310300176) (lf 9224444002425929318470) (lf 927820693310300176) (lf 927820693310300176)))) (node (node (node (lf 42334217805837) (lf 900819985864613942) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 7896107275837910876200) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 909835987185123398) (lf 14564270233) (lf 14564270233)) (node (lf 3449251) (lf 945840589646364698) (lf 3449251) (lf 3449251))) (node (node (lf 118209782210711) (lf 6420223621556246741008) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 8043618185729653817398) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 108861046964236) (lf 8523604047) (lf 8523604047)) (node (lf 3359031) (lf 945864778902454308) (lf 3359031) (lf 3359031))) (node (node (lf 270367) (lf 8855247886883911794712) (lf 270367) (lf 270367)) (node (lf 14631403723) (lf 1071945231530573838) (lf 14631403723) (lf 14631403723)) (node (lf 1957999) (lf 891790798793261070) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 130855440597066) (lf 3441009) (lf 3441009))) (node (node (lf 7583703087) (lf 9298122869240100470812) (lf 7583703087) (lf 7583703087)) (node (lf 1522263958689046594) (lf 10805379108) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69827377979483) (lf 1108000964973576212) (lf 69827377979483) (lf 69827377979483)) (node (lf 963853888912646168) (lf 1107996566927343690) (lf 963853888912646168) (lf 963853888912646168)))) (node (node (node (lf 25840603750411) (lf 1135019264605519939) (lf 25840603750411) (lf 25840603750411)) (node (lf 67624193450011) (lf 6862999537914772619308) (lf 67624193450011) (lf 67624193450011)) (node (lf 104576584825608357357895706) (lf 141300801110090) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178773) (lf 7305712378589747757082) (lf 3178773) (lf 3178773))) (node (node (lf 32437673631771) (lf 7379481334988652527632) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105533) (lf 9298140900131284402234) (lf 2105533) (lf 2105533)) (node (lf 1056861) (lf 909804098328018956) (lf 1056861) (lf 1056861)) (node (lf 3260743) (lf 137447141605412) (lf 3260743) (lf 3260743))) (node (node (lf 30239724216359) (lf 7526983236581629083676) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 97867339808788) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957436039342) (lf 1125977980356362254) (lf 131957436039342) (lf 131957436039342)) (node (lf 3424633) (lf 950380) (lf 3424633) (lf 3424633))) (node (node (lf 1378131176279400482) (lf 7600833264370896437278) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1761367) (lf 1107976778603741222) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 10066624534) (lf 2072701) (lf 2072701)) (lf 1144000075715338268))) (node (node (node (lf 1140973581) (lf 1144050653250650179) (lf 1140973581) (lf 1140973581)) (node (lf 4094124077) (lf 8043681230626878980140) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 130852689182830) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391773) (lf 945840591928442906) (lf 3391773) (lf 3391773))) (node (node (lf 981886983952629915) (lf 5829873772398985314328) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 7748308128972945932302) (lf 1712289) (lf 1712289)) (node (lf 3342675) (lf 801732000922091558) (lf 3342675) (lf 3342675))) (node (node (lf 11812544678) (lf 7600833263271384809500) (lf 11812544678) (lf 11812544678)) (node (lf 131406606491851) (lf 141297311350806) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727329169461) (lf 111055640756244) (lf 68727329169461) (lf 68727329169461)) (node (lf 3441023) (lf 7748542346939895201862) (lf 3441023) (lf 3441023))) (node (node (lf 103366442524850) (lf 7896044219945569435678) (lf 103366442524850) (lf 103366442524850)) (node (lf 122609976631447) (lf 14094180434) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243663423) (lf 10067181590) (lf 69827243663423) (lf 69827243663423)) (lf 918826688061136936)))) (node (node (node (node (lf 145140367032336) (lf 1144008871808360492) (lf 145140367032336) (lf 145140367032336)) (node (lf 135801968418967) (lf 7379481348182792060968) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973385241) (lf 17249026170) (lf 5973385241) (lf 5973385241)) (node (lf 2105593) (lf 945838392905187350) (lf 2105593) (lf 2105593))) (node (node (lf 1237015) (lf 7895909104260166680592) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 9150485876150976970798) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 675616917167456268) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 15972810788) (lf 3260711) (lf 3260711))) (node (node (lf 52231030431771) (lf 7895963151853741735960) (lf 52231030431771) (lf 52231030431771)) (node (lf 50033081278475) (lf 747686058359308302) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722712141) (lf 115458251046926) (lf 62129722712141) (lf 62129722712141)) (node (lf 3342691) (lf 137450899849266) (lf 3342691) (lf 3342691))) (node (node (lf 131403519221927) (lf 9297996768450533867548) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 88521021685786) (lf 14027448521) (lf 14027448521)) (node (lf 139654554370230) (lf 108858631045140) (lf 139654554370230) (lf 139654554370230)) (node (lf 1134986279256612880) (lf 9076743951245441122378) (lf 1134986279256612880) (lf 1134986279256612880)))) (node (node (node (lf 112711552868493) (lf 1144014369366499382) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 9371864816135868874792) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978075) (lf 108862456561734) (lf 67626206978075) (lf 67626206978075)) (node (lf 3178761) (lf 91269800181786) (lf 3178761) (lf 3178761))) (node (node (lf 31337759301653) (lf 6641602564839673528336) (lf 31337759301653) (lf 31337759301653)) (node (lf 516145) (lf 9371864823832450269238) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 9396125708) (lf 14967070927) (lf 14967070927)) (node (lf 3473723) (lf 1107994367903711268) (lf 3473723) (lf 3473723))) (node (node (lf 1319071) (lf 8043618169236979400728) (lf 1319071) (lf 1319071)) (node (lf 12249052440094493458444) (lf 1125988427059118094) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129856700463) (lf 7748542316153569624078) (lf 62129856700463) (lf 62129856700463)) (node (lf 3539313) (lf 14093713490) (lf 3539313) (lf 3539313))) (node (node (lf 7583703057) (lf 9298140883638609985564) (lf 7583703057) (lf 7583703057)) (node (lf 119861130461395) (lf 10805477412) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827243499579) (lf 137447141605396) (lf 69827243499579) (lf 69827243499579)) (node (lf 1134990677303123992) (lf 115456506396754) (lf 1134990677303123992) (lf 1134990677303123992)))) (node (node (node (lf 9961593105863934074890) (lf 1080980466318344259) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 103916399648923) (lf 7822230229749414133804) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 1108000967859552338) (lf 138003542139083) (lf 138003542139083)) (node (lf 3162391) (lf 8781451904489196240922) (lf 3162391) (lf 3162391))) (node (node (lf 50029859659787) (lf 7527091316375616405520) (lf 50029859659787) (lf 50029859659787)) (node (lf 1450145) (lf 8855365006862502707272) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 8781596011980690964492) (lf 1827033) (lf 1827033)) (node (lf 3162443) (lf 97867675353126) (lf 3162443) (lf 3162443))) (node (node (lf 1324087980348203042) (lf 8043492070646436053020) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 61028197523471) (lf 10805379092) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 909809593067159572) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539321) (lf 135255903092846) (lf 3539321) (lf 3539321))) (node (node (lf 102266796671155) (lf 7379481342685233922078) (lf 102266796671155) (lf 102266796671155)) (node (lf 65426781003799) (lf 11945787425) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329366109) (lf 945838390623109142) (lf 68727329366109) (lf 68727329366109)) (lf 783713201077731358))) (node (node (node (lf 5436219409) (lf 6198790635077291409424) (lf 5436219409) (lf 5436219409)) (node (lf 4094009373) (lf 9371864818334892130348) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 137449758998644) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 84670180818970) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 6862891440528599253016) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762355195970) (lf 1319041) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 194620672196642) (lf 84671925010446) (lf 194620672196642) (lf 194620672196642)) (node (lf 3359067) (lf 909818391442309158) (lf 3359067) (lf 3359067))) (node (node (lf 1417261) (lf 6862972507520915324956) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 88520753315862) (lf 131405532684431) (lf 131405532684431)) (node (lf 1675407238955171892) (lf 91266713174036) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 684626310546522128) (lf 9076707920249398837318) (lf 684626310546522128) (lf 684626310546522128))) (node (node (lf 12617949362) (lf 9297996769550045495326) (lf 12617949362) (lf 12617949362)) (node (lf 135804653068487) (lf 1056872) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711701987074490430) (lf 135249997512726) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1116985074618228776))))))
set_option maxRecDepth 524288 in
private def p24276 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd061ca83409383136c5568128934304e413c80dd020525f620c80a3018d259e09e8033091e041a4a3c1ed03ea365247ac23b084a194626d8651018d033621680cc8d471a8c0ae48e18692010a329c7110ca502060df839b01010b8e30d861d20ba251c17184f509e20b844708ae720ce0c5c52780090026022c47a48e18c36187482e89470c3e2bf447982e309ea0b842808b61002a02f447a88e116ed19f6388867c91a7234c4e089a101c2259a469c8d31402036456c468b9722307c12c8be48c7b18f434548d381ba035c50d48a592fa229401b88d292fb00cc01a897c94970a0c24885e320ca169a51fc61f0c3608742cc46698eb219a2363c6c7058923ce479905d149600240038a3e949713d417182e101152516310861b09ea2d342ac48f38c361884479905d128a00540098ae520ce292a51fc4f509e20b8416e817b062e28fa35bc7730d6d19ae388866a955b1a0438346518cd21d6438546398c721942340c7730d011d263b1874894ff051c0a58bae94db101c2cb4a3f8c42186c4a28a4b00322b92518cc3317022f6232ac63d0ca927c639b861b0c3e2bc430e8af30c422bbc17082dd14fe14a4632850302fa28fa49ecfeb09fd2386002808a8e2b1c5427f47398c721ce239bc2e105ae062236ec6dd0eb21cda01fc61b0c422b1430f8ac70c3a2b2401f8a6d0a5231cc2b98aad05ba0b5c100403f8c361884562861f158e27c455e85010c3a2b2401f8abf0a4e319201fc61b20ba24f44f88abd002a00fc47049f189ea13c418b861b0c422b1430e8ac914622afc29384e305c60b8416e82d7059e00240068307026640fc5bd8ac113e2028c49e4a318c36188456290671462187456484f105c60b74834852920c629b2834c61b0c3e2b1c3108ac520ce28c42818c64a0cf13d427882e105ba4102832c7550ed31dac3b45063807e238400980d1127900fe27a82e305c200fc04650618a6e06b2336c63d0cd9417e3b08714a0bb13c417182dd01a1416e13281e48de70eec316c0030de61cc4316502f84ca03ca31fc7610c7d057e34d815e8d471a8c81782fea0b30b84167800f0012069a82bc1f502a525ee30d84cb09f125ce24284a90ced0a06140827b04ee25ea140c9730502267a82ac2c50b521b1e31b86c68cef19dc0834b4d89c6186c5a6410d82820432829d0450bfd41461e18474920f01540298906a09f07040c6456f8c420eac2b7504d8c4215ba5a4cb49168e0b92825c32f070541264868051125d280e2af854693bf280c02a805313bd280e50180511535411682282c4969b15541c44757882e19da387c63d0e2518de31b87568cef136c33b876b0e1104065a681008c7718ec38784daa08f137c1c150458d8a1dc63b987708cdf19bc330c7630cc1410e769844b1d9941060bd800f062d19c63a5867084c7098c10c81e497872f0c5e282e4a07f050c06784f105c903260a180c8825704fc0954b4d8cfa0b1431d86ca96972d2c5a682e4a07b04fc0a18904a0772f945f082e497972f245e582e496ab2d445aa82e4819f050c0675039827e0aac09546f18dc61bc281bc69d206b1d2c32750338c02167a35dc7730d7517fe30984b70bfd40c630985fe98731dac33b4bf38c32158c16287390e761b223b2c74b0ec91bee3b986fa8dd31dcc37447298ec21ca2515c69b02b51c5e38b84fe8cc71cc4331437f82aa188430e861b05c20b3c51585cd0876154c2aa8353034e0dfc1bd8b9118722fcc28a8c068db31c1436c4c39987205245f9802d200118d631a86a2a05f18d436d4ffd85d63ff2816c11501d20184337864d8ec619327ecc2e706b23f62815c6d90e0a1a82813c62d00052b0e310861f0a0a141c5614fff85d63ffa808c6210c36154a7ffc3db1ffb0c041dd86d38da61d8c3774fd98a2a4002371c74b0dc528ae30e861b14561732311c62300053f5e0a49010949b144427f46978c6a1a5a515cfff17f210ec30e861b0b9e300460382d7059e099c0aa82e103520b740ba81490c42187c30d8c0b18223f647eb855f149a168c8138c171ffa28aa1dcc2eb07713fc60018ff102a5195e3b0865681cf009407f80e6a033052480c50298e0a1bd2813c2eb0aea408a38dc71b09fd40961758577204713fc1dc871b8e36408639886f28d3713fc34d87630e2d407e13385cea03b0bac1dd81db20371bd438286b2a03306640af4fff88d63ffa80bc16d02b9400e27f900303b5405607f809ca0273f743574b8184162e02808c20d03b5403e38d84fea01b1ab4805c7610d1940260f681d8a00f0ba428a862aa00b07bc27f81d920071c6c358c7310d6118a63a58628a0033f9c1964fff98163f6416e82e102aa05d416781a90c42186c27a84e3180e30042af8a4b144606642a08b27148200241c04a4d8c42187c30d8a4d148e14f45124ffd83ba1662315c32b0dc618ac7fdc62900053f9e7f386e29ff33fa43704ff78c3e186c1fc85969feb057c313c6270d3518c627f871d0c5f18c431780029fe7000c7f8c68d0ec2188a7f7c3011fdb1b4c313c6270c4b18940014feb8e2e3fa63b186d29fbf3f7c5f54fe78c563f9638c84fe9fc7165c10f84069fc30fec1e34fdf86ae2fca7eec7630d3530e617382e918713f6e0a48bca9fb330040b68baa9faf14446034fd58292057a0ebc14b03ad0ed617583b49fa70e640de85050ac5) (q (ReplayFast.packedGroup 6 0x41de1d3904c8b17162c3a6c74d0d3d40161ef9004a0eb0f6c17f5045a08a17f2839c3d7060141c61e283c307ce417a7f9cff3029d41be2ea906d8b9a41ae14585f0a0d30a442f8422d848616c2114c22d059208a2833c21320cb05bc0ae506388760f5c1e3505f88b6118c27c505d8ba617c41638610a0af1ca438a504b86b2412636c8300a07f157c286410981ea050408484f8a02f0f341db4b7b88962dea806c20f1b2940261e483b8a00b084c057500384761b327f7c16b029d3fae1ab83009fc7084c7ea4fd98d120b123accff906591c263ac874e8dd71bac3844fd3885616c26edc43b077536560f681d698f30c3c17f4c738b4615f2632c75909fd314605e80ad0cc6409a623c6b303ad30ce38686ac97cb0ac4099403b80ee00ea5ecc35915c52f361ed83df1bb52ebe0b8814e9703080c82d4b7b865a1bc43a14a4ba0521a5250dc2950be1241e0f5890692fb064c2ae855692e701dc7fd86490075241e0eb88f5a01a054a3b9c21b20b51dae31d877a87972be41e584da8ec70bac001476184ca078a3acd029076d1d2e3128fe905fd0ca619e83288e87112c1dd474186b20c0239dc5610e721c2233bc1390ced040609c81008e6304e44b9472b82964012391c61514951c4609d88f48e0b241c82446cf827625f21a0c48706811b0e30a8a1a8b57185c2d545a98c2e16a2082c1390209040e09c8102820f04e408345fb8c2617ea2fec6130bf917e630985f88b4f185c2d345e18c2a17820a7c147029d0bee17382fa85ff0b9c17f4151828e05422b2c6190ac9031e09d80c68bc718542f145e78c2a179a2f2c6150bc90ca6174832886570ba4195432785d20c9a192c2e906490cb6174832c8ac318642b046c18d9e1b0233fc6cf0cfd1a26388868880071b0c00146b58d861ad2333c6c30ccd1976361865c8c8f1b0c32346658e0a199232dc7050cb5192e382864a8c8b1c1432246eb8e761baa373c73b0dcd1aa639d86a88d4b1cec35246fd8eb21bf237cc7590df11c063b587008d7b1dac35e46ff8ee61bfa390c7310e8519ce39886728cb31cc432c471d8e961caa324c74b0c911c4e3b187228c831d8c320470d8ec21d02385c7610e4113fe38e84fe89b71c4c26d47098e1a136a383c70b09b51b2e38484da8d931c1c26d42c58d960b12319c6c90589000e319800288a3185425685b7090611421dbc2eb076d0eee17583ba824b04dc0924127826e049a5b9c14b201107660a581d882bb05240ae4159829205620adc14902b50c061738300825304dc09443858a2e0e120dec3990379293e2648a4e957b12fc55e4ac58c362b1255fc61d157d2b1e0a28ac6819b050c0664b61850e413a040c13d0101268624289a095fb051c82b408d828a0232043c145010d02160a28084811705140454089828a0222085c1410215043e0a0810e826704fc099412f827e04ba2b6c6210ad915ae310856a8ad318842b44ac18c323f4a068c14301a1032e0a180ca8be318742f845b38c3e16ca308c61b0c2116c630f85b08b5f187c2d745ad8c3e16b2096c13f025904c609f81308c1f186c307460d8c361832305c61b0c15182630d86088bdf18742f745ed8c3a17b22f5c61d0bd51c3e0a28ac08167050c05946cd858a136c38786cc8d8b1b141624af9858a1b3c3664af58292405a1c5c51b0a263cd21c2c5111eb506c61c584e1070906ae0d582cb03612bce28c851118a12b6e0158fd895b3145c56d46a385ce1a8a353c7730d4d29b67f4868e8d47052435142218b3208845364abb8296407237ac14b0c3e186c2cc82030de924f630f861b09e2138c55d46f589fe1c74801870515b21bd20afc2e70292145c49e815f060124f628b82e7029224f20afc54102bd2bc630e861b0b9d2a7630e861b15390bf67f682fc95df0f841804abb9fc6166255ac2cf05ba089430f84f109c628c4206803f156a160c55d4629805218a2570ca3518012b7e2d1858a946b188451a8ae10a0e140c56f4ae18c42187c57a850515c12bae236833895d3187430d846b0b991d36398874c82a7051c0a947678e621d9a1bfc47106fd2b9e29e8c789447187c5114a358c42187c51a4add95ce305a54ec4710b9928966238add1901288e5118a9d144a140450f4ae797f20f6c5f54ae58bb20b8a56ec3db18c1076e0a581da949b0b9c17e468d89fe417c3464a458a22403a38cc72f0da91c0e2b88a4488a311442fd87030e221dea2e2c5170bb229342e287650e312b3e016862c8e5f1d2c3974aa18296400a511c6210c3e288a54fcaf9154214f457a4a3195ba2dac518820f17992a762818505153d247605e891c94472a94511850715392b362a086210c362b3429e8ace95c70b9c7f7471b8e360eea37ac6f507752b76518820d04262dca521c69b02b928d65208a430a0228d256dc5f50a911cb63b1872c8e3f1c7c27f4ad98b7e16f417145418a8214fc47948d991b223ac02e88ae9457052451549f193e2188430e8ae90a7629f42948aea95372a6c571853d15bd2b2656e8a730a522b6a473c5a31821193e4ef88e68c53045403080030c52193a0dec619037a14142b24ac783960222562c4c10c212b061d781d301152afe14b85ee957b0e748254aad874a125427c45638c32158a527c143016204ca088c1410221286e14185e4816702cc12080cc940310a4262839f09f1) (ReplayFast.packedGroup 6 0x302c6038a9109ea00fc271861d0c420b3c0ee8af7070e002411042cf8442301c01f8c0b059e2ed46278c57028e176462e82d718b6168c51142d78c3618742e782510b9a10ec01f861f0b2e16647fb83d70406312c853901d18490b3e6088c0b180e08840ee82e3180200fc31084f509c617641678bc5001e00242f3838714810b3e174803f15e6187430d82e105ba0b5c16785cf04a20c941328a7f0e3e1ad45d58b7320750c9630d861d0b9e0b5c1678267064a186c30e85cd08760ba401f8af31fca2e443718405805a0cb2192c6210c3e17dc43542e383ba301c01f8c0b15e6187430d855f0a4e2ee46278c6b028e0ba42ec8c6f0b9a10ec7f3832483bb08846038c0b080a0d6c0ee855f00122cca0eec22100120774605840506b60d4c11086210c3e2c7459982e316750776605854106a6077411044eb8c6e1c1a202cc0b0a820d4c110840503bb42640ee4405807e2ed41a98221180e302c310861f189e315c2af82e385c60bc40b88703148d0b8e84c88e6844300fc6058fdf007e13d42718381180e302c310861d04422a4457b422185ae0b840c4803f09ea138c1c08c071816088429689f105de2b82110c2d705c2062401f84f509c60e046038c0b0c422a445414163a01e057e35881d6807f1cdc0b182eb007e188430e861b09e2138c0af90a10aa615545f58353214a301c110840515ba0c047f482e30876173460f85130e2e21a4409852910c90b8e0af90a117d6186c310855306a600fc2aa90a504422b747fe816282bf057c60542218c3e186c27884e30441058e01f8bf882bf00fc5fc8c070a22057c0b18c0105d618842af861d10de3f9438e852f067613ac30d861f0b2e0f5c37a82e105ba0b5c167833708760b8c81d44eb82be16d429b8ab882c7057c6038c010b6a14dc55c855f11e616dc288816305c7187c30d859707ae28fc7ed82eb0e35077617186210c3a2a5455141638c3e186c2cc82030b2e0f5c2ec85b9157630ba0afc61b0c3a057c2e68c1e82bf057c54e8c1e82bf058c0af843b180e00fc30e861b09d6138c23b85cf03ba2fe21bfc55f1031077660b82eb0a22188430f861d182230042af85a311e621ac57d8717201e409438990211566421c28483bb03ba161c5614163807e187430d84eb09c60b5c1678163203e11da0b1c15f0876301c288803f153a31846408c3505d6052c8079021077628941ef800d1709057e21d8c070a2200fc30f861b0b2e0f5c0af8c6105d6058c61a814b0e35058e01f8c6105d6187c30d85990406301c2888a3f127a2f740a4800902c62d020afc61f0c361664101859707ae10ec01f861d09e2138c2e7837f153a09440af840715e228fc5c58b6b0cde0024590466f822a00a4074866f015d057e0af8af08b8b05240b1c69b2031057e30f861b043e166201fcc070d16058c01f8ae905ae0b3c136815f183e2e4460882d70c3a13ac2ec8849108e171406c810d133d057e57482cf05ae09b40b1853702bd25161e282f3066d00fe01f8b910d1711b45728b26807f2ba416782d701a609b401f84e3025e058c29b86211522057c4fd4163951a2d3421d8ae7164e0d4c01f8ae905ae0b3c566804b04da302c1b98945032642945b8868b02c607925b8cb71172200a48164b4d95ce0cda593c46d066d2b9e546832f15cb0bcc1e24acd98162a341bd8b2693db27dc4f680a512152a3657482d7059e2bac1368aeb20222ba4546815f8c3e186c17082dd05ae0b3c6058c1f0d1607941018ab91fee165c51f8beb07ae057c5e54ab99572301a548c55f18012a365468a91059e4044170909c9573307c80d8ae518212a368088c0a807f2ba417082d7059e00fc8088aeb04da2a343458005035a302c548cacd15212a3601f8a8c956b0d2419a403f956a0ff401f4ab58c3e186c2cb803f8c4213d4006803f001642945a64a8d95d20b3c16b8aeb04da079405c833514630bcc1e1403f95d2188430d84f109c60b7416b82cf000e0014852822b081a15541e3846d04da0794518868b156a00fc55c8ae71519429e30e861b09d6138c8534a2389ea138c5118009070d17de7ed8a3f0bed288e84c8a22a16705b40ad50b180de0e0a857c1f502a12f565ea81d8a15b18d4393462b85d218aa855c2032153079c0f050a78b9e17341328474a037406c60550a58c42186c17082cf0352069c1bd855295e30b5c1678af1153a099a2c4c5a30b11428e08a8060a143188430d83730aa5427e36c8a4ca13b06b484dc0070351426617082cf0012003c0d750978d2a053a84ac19902b52a9e014862e953f003c1154a239446188430f861b153d2a5629d8aa695232a44310861b152a2a62550c20b154100ee011803a92e7008c4b9501b983e17d460b4a958a762a5229cc53909fd2f5680d83b89553053c552c68f1fba057251ac62702b9191e32386da8ef31ce43bc4a238a82188430f861b154a14ec55448e79446150451a45f791ce305a2f3c16b02e22f522d2c2e105ba05f22b2c1bf07360a0c24881390eda1cf42f285e70ac215942d285f70589424e24f8289021d42462498478a11f071c2b6508d801e06aa845c2b50261415e2af90570a65422623783c4a10f168c285508587b60c025bbc4cb07012dd65bb8b7505c9420e21680d0a10308340ae507f8426057283ec46f078d41ee10781daa0f317542e7849720d1))) (q (ReplayFast.packedGroup 6 0x5044fe80d913391a3609f81410d191cfe0a281410cda0364152889712fe0e6c2a6899a8cdb051409f88ab07360e4c4fd854b13e90b0609f8141028623fc06c890a857f0afc15e82c1088e10fc09f8135028213dc16f84250c761d7439e904d0b4e17642b089fb01b2266a129c5b509ca0b34094860f0a6e18342c084ed05aa17bc0a2813f026a13dc16f8143209a27fc12989f911c62b5c49f8ad515a61854141823b084a06fc1cd873f0caa19b457c811b022e095e04080ff018d094e0a2813f026a094c12b84eb01ae285c50c88b3122628524ffc145026a05040a18999137e26f445089031376094c12b89138c2a08ec21281bf07362be439fc75f0e7e169c2ec85608d6b035c2488a1889d704fc0a081431226035c48142378c2e08ec21284eb0b5104a627682d50b6a17bc0a2813f028213dc16f88d30d6a27fc4718129046e06fc63042378282266427682d50b6a17bc56b8491050604fc4fc84bb054e184c09a84f705be08dc57c877d2062160462e8c61a09a2b4a62ec135028624fc0a288e309e60b6c1cd86cd084a16c456a4237828624fc279823b046e2b5460b8aae8c3f13dc16f904c825313b416a85b50bde04fc0a088d30d6a27fc4cc8ad7050627e425d82a7028a238c30984f705be14dc2b68ad30a7a06fc30f8143127e0514471813f13f204d416f82cd035206b40258129156e0584519c0131465316e31c8632825302841188fd902511ad609f81410b7e16e435a49ff827e05042db868d8d1a27fa62bc21d03c20874627c6010b3240cc625c249085616ca24cc23d04550a4e24c8292986b12f420340e58ce20392617c24708660342612c41d0ae2169a60fc4150962136a60bc2490b6530460148002981705240014b7b805a2dea5eec51900562f72292c14715fa07d427f85250afd301e19b839d06713006527842d01620b240674bf9892a0d425f5d0270cb21ac404e80dd03b12f76174835b200125d61ce81cb078e25d41e24bc58a221c525dcc3eb07812ed632c869295f73f943978a0295770bac81148e9887613b42728afb076223a423a8473176a050409f902f17c205040028b6f027e03cc128800700122f2455d8be8976b23a45994bab830a053a5c8c00917d12c165c8802300522c125c8cb01004a2c62474c8e917f928de28b8a2a91d313cc57d8b910012001416f82db000e05ec27b831711d12506300855291d313cc1d884e5080e2dbc5f483dd061e05140a188e91282004c51b4b91828a05044708b709717144482b4b85828a04fc16f82cd213601ca5b8cb0900462c9255dc3dd04162aea5b5d02b14992d56597846d16312d060fa857e95f72bec5a08bf6969b05140a08040968311b45c78b3b804a2c240a2814111c12cce5f7802b16492c865f7802d171d2c761058bce95f72bcc57bcb09004e2fba579c141028a2bc60208ae985aa0b7c0c44ae782060494340867495cb0a6c162452f80a22c020c7c493097a14ba0c5c18b05a6063a207c1bf0736158a205c40f09be102a570c051054a04a256ec23f038605840bd4acd899e04ca1fbcadd03ca40e4155813107ee2b3256ec2b1016e04c4566c4c3078d2b2e26e84e9070d2b0e24c847695730acc26385950c212ace1bd8334956310ac2d648278c7e007a3f2c3dd076d1f761d085688f2f002c6f7478d892e17ba3c2c78d0fca1f743c2478d904e1e3402e8796904f01443ee8826955b13042e5860c9547154c0e3c55b038e41323eec05500a61f7254ec5d90afd2a662518110952f127c088461b8c3631ca54ac42708192a4e0078f0e95230eac2b64a8d8da21c2c81f46bf8d4a1afa541c14702963a4a53fc4cb0c1d290e05e80209483168c4e9850e8de311243784a3f897e13141e34a2588d60f1a378c32d0de20eea511c28901de04323d9c347062a09c205bc2b1016e1e8626481328eff05140a08a231612010c16f8149059a0b6c16a8bcb16aa051409f81410286001c005800f164a2dbc05e877f0f4204540298b8f0f662af407a4a2385be052416682db05aa2f2c5aa81450286001c0058b2516de02f403b877e940f1bdc1db4a0187ba3ff24f8c26901e5274e36c872493570eac2b4498d899204b24bac42712d31314138493d8c02165a479c5cb03c9239e1749000913305241058a3485270a4c086486f884e0ef4204486b87fa0f0a126c24d0b6521a626382b30b2a1832432c865006600dc462486592ea00d444c484782de143c856815c902710e4067475b923228a404889688e6f11ac19b471b89d2139c26e8007001e101c0e581090932127c1e241cb892a126c1e24109808e010c0e5808a807f00fc0844703807e41c237ac03f20bd13e601f8aac85cb00fc5004271807e13e2137c03f05c907fe13782c704e107f60ff82d103f91ad616e8a188d372ac449d809113191a3606c899e8c43008c317461f952e2a642db8a928c3b15fc1dc861ba0521d122fbc6630151179e38b8713207d16964d58a0701ae2b2a2c3c46f01e915064a589db01ba274a297c3bd08e9142608284f5810218e433d44f1847610942d485630e721d6a271c14914850c960b7815a85c7271c51680a312350b8610581d685bb2b5c06b89be85af00a485141dd8c9a017a01fc6210c3607742aa8553007e13d42719059216108860a38220859f402c0a842218ae61a340a841dd8b4a) (q (ReplayFast.packedGroup 6 0x56431d876d023e15b44fd85f10d1a1b0c28e8630823f13dc16f904d027e037c08f89f50a6e046408b82c1025223fc212814112a6121409a81590d921ba431d873d01b6051445587e10efe13cc27b89fb0e7e158400a89f3062e0bdc1b085150c61047e29b8119022e0b0409488ff084a04fc0a080df12a6121409a81590c761cf40a288ab09e60b6c27b82df023e27ec39f8563002a140c4f990411391056608b813f0282037c03f82d509da0b7c25589f5023e27ec0ac85ef18ea1694346415985aa13b40ac42578c1e05662f885d2823f13dc16f854b0ad9046609f80df09ee0b7c30c8118823b0e6c08cd04d13f5037e16a84ed0be204640a0811701b2187c4cd80df00fe174463a8c7b0abe31b208cc1450282045c06c88970c3e266c1cd813f01be234c3098119095e0b0403f84f305b604d416a84ed0a6e17f43bd85d50bde1a34241863b084a16cc47f40df8282045c06c84f705be037c826899a81bf04640a0811701b20b0403f84f305b604fc0a1811d02b2037c47f85910b7a263c05d80a1170618042d840df8a6e05140a080d9112e25fc028839b037e18643e480df095e0b043bf8135084a047c31d86c90d561cf4340819d0ac62b8428180a11469056608b80d902b1047608c811701b204740acc15911fe047c08b82c1084a08ec0a2814101b2225c1cd81bf0c320464257813505aa13b416f86cd0be206241404159859a050406c82c105b604fc16a82df028616442de898f017602845bc8b7d0abe2dd208ec1450282036444b839b0c3212bc16081350a6e15444ca8053023e047447f85910b7a263c4cb80a10832270208ec4250239047e0a082d509da120c2f8899e823b05140a08897073606fc30c84f3026a13dc31d86c90e7a1ba42b183650a020bdc18b8992823305140a0811701b2225c3e480df058201fc3bf813f054e0a9415188d312fe263c009862f12da1a842ed816102b217745ed86010bc1045e15e84f705be31840a182bd127e0afc56a843f028226640a288e3027e27e409a82d509da0b740df842504760a0c08b811f023a046416286530cd6095a08bc28309220e6c0df842504761b3426d811b022e195404080ff0e2110fe15e84f705be186463042bf857a050c49f814511c60afc51942dd8be20b7215fc4f304990af603f8145027e04d40a084eb057e035c13c88b3057a134c26c8419084a283c50b84470b7a234c32e866d087e2be2336c4f3027e08e412689cc8cbb13cc16d877d0bf6177e2c085b08b7b13cc16d858f0b61111e09f814105320a7c4f7859111a50af609f82bf01ae051445984eb057a004c4e642bd827e0afc06b8145116613ac03f813502820b5427684470b7a0af4118823b13de285c30f8a150736164446985df0b02164c50784b30bf61dec31d85f10d69177e27982db0b61164627982db0b2216c22dec2bf01ae04fc03f81410b7a0a6c14c829f13c227bc46981610bb617742ef85e189ca0b342e9860c8bbf180460d45dd85be0b340d445db85aa13b42f845bd857e035c0a2813f116616f421fc1bf087d16f615f80d7027e04d422382790c3e285457c876f05aa13b42f882bf01ae01fc09f814105aa0b7c35a8a190d86169629481890a81111e09f8619087f187c50a42bf82820b5427682bf0be226fa1f1c303062d0afe09f814112be0a74275827b025226f42eb823b084a0f8c2e886150282051445084e5026a13dc16f82cd209a26ec0df839b15f20b143af86530cd60afc2d48bf30b0214dc30842bf8ede050416f84f7209a26ec03f813f0a02269415f85e10bca15c424689b105da169215fc14105be13dc82689bb0a0226943b7814511420e6c212823b0c2a1f3c09f895f00fe1dfc09a85270a3a169415f85e309b615c42b9811d02321c7c04080c70cba405215fc14109120afa1f1c61502820514450813f12be01fc272813509ee0b7c1668c7507c6183446984bb087e41344dd81bf0abe411221fc13f0282257c25d8615028a228409a843f137606fc1cd8af90d9a1d7c2ef85aa887f04fc0a0895f097618540a288a1026a13dc16f856d0a6e17f43bb877b0efa18dc57c85ab036a177c4c1863b0a9e0e4c4d743e38b0201fc63a861502820514450813f026a13dc16f904d18da26ec0df85010a4e2be44d285a50ebe309415fc2ed1361094e0f28595078d04a627982db0b6501fe272813f02820b340a185b50252183412985910b1e02ec03f82bf09d60f8c06b89b51322029c5b743e3827e050c05d89ef141e02945b742bf827e050c05d84ed05aa16d42f789f915ae2b4455b80a716f217645bf407f8b6a1394166860d0b02183c27682d50bde04fc09a8143087e113422382bf05821a3430a807f01b219b44f689f708321c1c37e83e280ff185409f81430176051409a814112a6225c4c78997014208c4151841907c62de437d85dd0d8a01fc36442bf827e05042de4253825213b416a85b50bde04fc0a08253057e16f607080dd0b7a259215fc5b509ca0b3430685810c1e05140a088ff057e176c33680d9112e0e6c1c9899b0a9626522edc2c1084a08ec27682d50b6a17bc3468615088e10fc0a28135028213dc16f863b0eba41342d385db0d9a1cfc06c8897037e266a39fc145027e22ac0df89fa857f13b416a85b50bde1a3416084e5059a183c29b860d0b021cfc15f48ff827e) (ReplayFast.packedGroup 6 0x2bee350815c95df14546c24ae1828e35ca56bc67301d11c263848ade95ab082c80c4ad384b23cba159c59b056629fa567c18512e51d0e567874295a30f341dc4acd848616ca55fc2ab025d2ade0b68ff28eb30d643ac87408577157c15d4aad87ba2ab2557c941038e159c2b74aad85ce13fc36c902912a20eec18f86309307052c4c14aab8c32185c285474387ba1d0a553c5111e6d2a9630a86170af52a3617383590c5129be3bb903905721752525c35916f5025e09c813b012d28d61738fed127d28ce30085ce8c97192c34a4a1992a605c4320868f1399285e0f58d8493cb04544f24a1586a641ca34cc99302da1a6480589cc93ff18042ea49fd868e41ba4fdc02319f927e61e6825693ef07d47ba499d933a167a12bc025028e07d412b47e5830a2bf2316c14b05ce18b2369c93f0da61f921b2c1cf06c9260e014898293eb073482649f3879a1f924f7c1ed03d6363a4f6c15313d73ba40c28cae85c30b84809899293d32a944e649e587c202ba4f1c5110c6127862388338939b07ac0a849c983d626fe10589bd82d626ee5528150936b00a431849b19caa144c72649af8b42143a4d2c2e7154d267e1ed820d02ba19ae33586a0932705b44c9499d8be615224cdc2e71821266621d8bd4932f39f42888e7a932b376c19b407580ea017a4c9c20b02b926460f38150931f1b6c37b865c930b0f744c2893e931305b485748b3951a2932299c8b30a65261636983ba9307000c5f586f7077125fe0b886e989d61ba24b6ca4b215d25a605e81f5079a05c404d8bb5215d259634b90ae92c710b4065496182e223de4a988f7215d257e2888f408577151c15d90b292bb02f4490495b9e4e25562888f28838f18040e3894092a70c3c0b88a4292a30f74180494f861a0bd2336c3dd0cd9253655a834906a619b419b462d8c5a1f9249fc3dd05fd24d626e84e7080d128e020804509460432499c4bf212124c60168cfe868b0d1413883670669074e0e681d300890a3614681889227091c066490b850a079247fc21702c923de322869491c708740b248d39a3a1454691453582a614d4459c71d0d2122ae5368a4c829b05342bd434b8db60bfa1a2c345069508c64558231129e03744f5423181c208c2455c985155e03644f248a18512043244bc5191a4921be19c8c0712d1204e30085cc8fc304cc15c82b50ab51ece55589e3014624c23bbc4c302591db63b689e9014224d23b7c241019d1db605380a512111da60658932838b0714045475f87d209c2349c15102bf057c349474b856e183a39fc4970bd51cee51f83828e37002c67a4711986615fa37dc6010b311bce10e81e08dd31a540a846cd9a4a144469146c38926126c19b46b582da1ab6109815d0e9a2b7a355c43b066d1a361b48345066919b621d8ffc8cd71b64814865d860219561a98ddb0671194e0b5815c8c3f10c41e145f9a0161ab45b945e78cc202b2170c1ed05c117960b582cf0d59178e016874a8bc3178428d85131a8517866a585151aad0d2e1a582708bbb11dc03f45d1885a0c2a2decd2b0a26348a08ec13b0239058e0a581628b4b144457d459185d6319208fc13d023d036e09d80da8acb052c379456180562f622a5c5110bcd08de09d82368a8b0e4460f45398296304228ec3130f6513ae0a3862e89b3185c38842dd873a0b72241c2e7181511f6005871a85030b9c5774179884a0a020bbc17905b205da23dc4bd10dd0a0e1568282888f10c460b42b985722b32126c435049910fe127881288330ab455643e3894a2afa1b2c3a301110d86142820085bb13a4277839f07aa0bd2160c47d09ba11ea15fc3cd15750af61f082fe85771cbc34e42a7843e0782152c4210a0216a2151c1b70ac50a0e2e584c10c1d0a0611d85a884f7404c0ae4257a02a195c311423181ae2622116c70d0afd05661fc83c682530dec19c411f837e0e6c39d411d884a400a08cc0a115cd045e00a8a6e81bf1cb42a240db8476109482a407f827e050407b8b8f01be050408b80db01c2051409f80dd1116187c4b0839b037e18640a188f700fe0b5427685f112ca120c13d811911a6174414f8c750a4e255c08e841f0846256c1768954823b04fc0a1814111ee13cc09a86c90d9a1dc4118823b0bf625444b18581045904660a0811701b6038409f80dd09da0b542f8896504f6120c06f81451116187c4b0839b0c3201fc09a82df02321b2c3b485a50bc904660a0813f028623dc20c842512ba16f44b140df822e050409f84e505aa13b416684ad11a6095c0a0811701b60374070813f05aa13b406f827b0be2259206fc0db022e038406e813f028212b446984ab12b215444a6829b0a6e050c47b84a912ba16f44b1823b028a222c30f8961073606fc279813509ee2fcc28083e312a9036e0a2813f09ee0b7c06f88ab023a187c08b82c1025223fc2128135027e050406f8953090a046408f88d3095a18ec39e876d0ef6036c0a288ab0fc201fc3bf82d509da27ec317828102b214dc2ea85fd0bf217bc15d85a30bc61a32140c539081d056609f814501be22ac08b82c10282254c09488ff084a04642428135023e234c25689fb0c7601fc16a84ed02b217542f74159827e0504469868d0ba215942af8c7a823f045c160812911fe109408c813f0282037c4a980db090a1f8403f877f026a0b5427b84ed05be)))) (q (q (ReplayFast.packedGroup 6 0x220a4acc13f02822604028895898932934547c0030db5277637188ac925f139416a84ed059a24ba46aca8f11aa014c4ee4c118876239a4f8c13f02820b54166858713e124be136847900fd236e16d82d505be0b34497438789ca13dc29b804b070e0b7c16681a905b60b545f78bcb06b6066446d492f83322f2a46dc145028624bc46d801314412f761ab835b16552f161ac8a4c974b07d40b8875a97170bac1748c4897070b9c1748c36952f152434a409b81362a5a310c09b0c411db604d876c85fb026c17e474381361d0a5bcc09b17052b8e04d8c6493c7026c4f14ae181362de255bc09b156d2ab604d8aac95b7026c6084ad781363fc2546c09b1519269604d89a49337026c4cd4a35813628d255dc09b2039178e04d85e2857f026c15f4631813618c22b0c09b0ac12a0e04d8bdc948b026c55d49df81362f122d2c09b0b49239e04d88e693a7026c522454b8136152a2c8c09b0b2118ae04d862a92e7026c5c5490b81363142312c09b0c49188e04d8622915b026c7fd485d8136409a38fc09b0e3d1ef604d900e8e2b026c38a47b981363f9227fc09b09fd1c5e04d87168007026c0014629813618a23dbc09b15c51ebe04d8ada8f4b026c803478586be0c023bfc09b15ad1c260b8816f1749193e04d89728c5f026c812461f813625cc58444fd828a04fc27e4549813618ba27ec9df09fa235c02e88ac89fb051409f864e829310ec128807e828f099c03f409b8292051c04d8e8c84370ab4136419f8016375a04dcae1033e051c75083cd0016375c04d800f017a3a541ee885d0f6e085e21980ca81370f5c0a3800b1bae067c5708ea1079a0edc10b86ed0cae026c0f381e11505085e0cf8a830406086c10e82171bfe37f46fb854907b6003c6f84217950608740cf821707be0f740078f2c842f2a0c10e821b042e2b8427e819e8a932b840cf83cd0e1113f61d880c9017a1edc007840a85ff0c3c28789d305fd067e0a48147033e3a3213ac2ab04e911f610e890b0de509be1e383c5084e131420642478bda17c422d849d0789067e82f87b9033e091c2d88fd30c3d091e54186f3088e312c1e1419f828e3a6c82f87b915061dfc27e8247043a1bcc2cc859b03ca17cc1eb83fd07d20fe414282ad1d2a09bc0038d0b05720c3c17f86d10daa18fc397847d02ca064c0cf8e9f06be152223ec147000e342c3bf8167038607240e7801f0f0a01dc654847d008a0e744bd4247828e3a8c74d82470016003c6eb8e950f7a0f840b38ae1028e003c74a8e9b061e002c6eb80bd0f4a1ebc21487b6958b003c74a4a438c222b1426383c68f7b0f8418782ff0da218fc5218ae08f73091c541821703c2002c5708147048a09246eb90710f4b051c74d800f1d2a02f418787bd0f4a1ebc281831707561ee2838c1471506375c74d8ae11d4209141248217017a051c3de87a50a0e168c3d78ea30852166a123ca8320e2085c12381e0a0e710b421983c2a0e3002c064505f828e3a6282cc59918961262252c4a5052e17c282bc1cf0119410e213849d04e12bee2cd860c84c309840f1448186361204365870108ad1de629d85630ef217f2563c1e304450ece1d98454807b00f4563422b8b2e08aa54bc62115f50a3e14781108f670a3c54b476d85d618ba249c76d0f65113e24984c104e103a601480e8889b113471e8e37089238d2226d043089e11347604ebf979a0f7475f50398d8640e22a7c3a10a9e423a82ac495065e11e2617c86b07fa087c1538c2f0175126610e859e8563079424c81e284eb0ac40f2423584ea08d2086c49f021908d611a86c4a08b0b4c086504183ae1abc7f482bca07f010c1d18065021140ee49e8acd206540e6213886e85fb0c3c17e502d8926109c25e8270a05707ac6bc5025889a2b5a811c0231a3101b603680faa03f008c6544acf828e2b3a5c1c2e917051d66015875896f30ba45bc501d85ce18ba2b2c2eb0ac9047e30c811e8ec705243b14931805624c2292c7450a49406e2888e9c8ba310dc2e85013841605ac349901183d6360a5f5c1eb1b11052e0a58beaa00700a468d43238052344a190c6991b050c761ee831d06420c8c500431d82962b8c18e8564a0031aec12e4099827204ec04c4ff7884e166a7fac6130c2a170a7f9c4c70e953fb60e8856c99c714446714fe78a263c9a7efc25901cd3f6e797851b1e413ece79785171e513eb61ee844906ae3ff27bac6a121293d8606a80989cfb073c0454609898e1822715c51b1c01376e1e490148ed3027c05e87689aaf3d2428b8f429a973b0428d8ed29a8700b40148d3e81d304540744c819e7a145c79b4c7b87163d6a63acc750a3614647e84c759f66145c7d645dd859a13b416a826b0bb931be28b8e008d8f1b1c28d85171c211b1e70b85191c5514ce299814e8b4f1b1c2d34c6d898e183a0afc15f13993196014811518ca409a635c20301752b5e014811515ae409a159c2b30b2d319633180ae98c300ac6894c5d8a263d8254ec1ef153930ce1568610984b09247e949b5829226d260fc5151e792fae1058ff497b707bc75e4627828e05b43134a7f856e154453f4bd9833201825dac1ef02c5280e2888a028577144415d4b838a321c7a04dc0bd01352df65be8f34954f14545534b7f87f240ca313c62721292df628c8f5496f703f404e4b798a3213fa5bac471066d) (q (ReplayFast.packedGroup 6 0x13b42f884f305b616cc50f814102862efc6388c7718d2157c0b8892112de292452380c101861c8a1c3cc431762308461e81ed02e21a4a111c2cd05aa099c03f88e9087613cc16d85b30172088c2cd83d7070e2f842b28bf6870f0b7c16682d504ce01fc37d81a909ca13cc16d85b30172088c2cc860f11d2166c1eb8145027e13dc1fc838716ee01cc592895911a91bee47484f305b616cc05c82cd0446166c1eb82df02ea13dc8268a1f09ca13b437d847707f224746218bb118422f3c1708c3c923b287c173834b0f6e0d4c2ab80f30326052c48e48d581720b6c1668223143e308458e88d4951f2b8c5c74a7d96be2d942d18b6693ab0b6c16a82df059a2f2a2cec4e5059a07942ce85cb15f5255e3d28bf6924f009458449018a2213fa47dc51309fd23ce442887b0066220601b888090f705140a08143110a23ec01a887a81c7287c42e867301c5126624c821d11e522a61ee87b69117222c45448858282050c4428900915f003c0d34885828a050c4938031110905260128a1f16b62cb407f80e3822a038c0a480e49117051409f81411116255c01888ae9117051409f8141006e00d444549a78b66165a4c8c6971321252e1ef86e09153051409f814113aa252c01988a891d705140a088eb14fa00c44d34a738282050c47d8033124d039608a80e511591bc628d86f0947b0f743704a398d2e1c7a514c26d03c51e96236862a8d3705040a1869b0ae21e9250fc0b916dd27c60a2814105aa0b7c47081908653009c28a832892f3083c5eb48bb8a2a31d245bd00b215d22d60128548818b0b9c476815a817302e45748b4d161102e60028b2515d202e404f82db028a04fc09a814105aa0b7c16681430016069c0b98aff17962ea40b580771176223443f88a7116e22d4242827f01b212bc0d9819715ce04940628fd891b32e54384cb5901fe2c2a05dc0bb0e122f4a112ca1f116e005448b40f391b22f3a05dc16b02de2eda05cc22501e60b5416680bb001a11b4235826d03ca2fa405c846d059a0b54235826d03c60f0c1e481e711d205140a082e7171e23845848b51202a195c31148ed8a921a8205dc143027e03cc47683d7001a02ec10f8bf7182a0f6c5f448db91b63022476cbf711d2227e21d86e185d625e2193c89f119600dc476422581e6139409f814109da089423a902f08e508965f7800d15d2002c474843b05b6051409f82d509ee0b7c166814317d22f2c002873b034e2c941ac8891064e089437083d71fd23f7405d8a4d0406057400b8019110d22460a28141067622440248b0893473fa438b40f381e62f824bcc9390775024e4b888fb012625e2073c0e70ce222b21c3c2d5059a11ac1c340f3801a03cc5f448d596562f3c2728145027e13dc16f82cd188206bc1c4819911a923966358bd090cb05140a08865134623940188a7293cf10ec5aa8b01162a3f7c59f49998a92311a4c3c46d133118ae09f814101e90bee54782fa82bf07ac0af40f381e6003427ec4f309ee0c5a1c3c07f13e2099a1a5c2e7069503ce0ea813f05aa0b340a18987001613f407980bb000a0e1c0a344a387ae15821c3c3d7087623a40c782f506760e1c31582250a2a2cd21c3c2df05b605cc16a81f70282050c5e88b5b1766308c0b5875a844b0d643a08ff9064d03ce27e8987001603cc00681d509e6139416d814505aa13b4166822507fa0f1c23c800520760e1c57484a2870f13dc16f856d05aa13b42f882cd035e13941c182db06a22ba45648173070e262a27ec98701e604fc0a184fd07fa02ec1e382031333076c4cc86b289fb261c00580f303aa0b6c09f82cd0286089405d800513ce05040a288e1160a0f5c27284f7059a0ef423582f50c1a0cbc55184fd13161edc1af830f18cd279e16a82cd028d266617388e90a91076e0eb81db04a201fc235899903d62da412c8b4293330b6c16a82df059a2f0c12c8b86930f03cc0ea89f092b3314c3db48d9861e2f4a2f2c05f206e056a079cbf7130e0b9c0ea84f305b604fc0a082d509da0b7c1668c0f00160f540fd85e504a201fc07988e911b22d2c5a381ed11bb05ac37448d985be0b6c0b983cd03de23645148b8902d62e1a2f2c0050016303c4c381d509e60b6c0a2813f05aa13b41ea81fb0bca0f340f7895911b223740ec89e717122c64357805300a2312a2f2c2db05aa0b7c1668b4b168e07b42f28b72919323245b9495983de256227ec4f705be15b416d817b059a06bc27e8b1f166e2cc454d816f147214ec51e498b861e2cc24c3c00d17d1256609f8141079a03cc07a8251133124e600186f691b304fc0a0898713ce036406b8bd49193152435945dd89ca17723d2c98b012224e21a5c00306950cf619e87a4917b051409f889100ee2362448c145027e23244ac8891006e22a402e88bc9123051409f8141112201744454959827e050401a80530066252a464c89d0066256244ec1450282232401b889c959313f40a2814116022cd44328ac89847308c5ad81ef18a93fee1ee83e118bd27764ee832c9fcb02f45ad4b179fca2c5a7f8c3e10f6d3f964858b149863082c1098c30923b13cc27b8317028630846138b57061e05bc48e4c6b86b22c7a632c26508de01fa629cc53186e2f746204c5386b20d7c6294c5181461eda1c3c3871811312e09f81431fd23f741808fd507ae31aa4c0c019002e) (ReplayFast.packedGroup 6 0x50416f817b008202ec47c887f122a245c81e80310a5d01fe0188b08807f2fa401f8141028a23840048b710dc2255c037403f81aa01bc09f8141007e2bcc57b902f0b0e002461d8565184100fe06a8b33007e01fc59986e116b901fe0378a1f20fa11bc6328b5916b60fe403f8b5705d22d9c12885490d6641ea01fcae901aa01bc07382e9171611bc01f40e781aa039c5f48b3300de287c05c80f3162e2ca42b2820f165e2cf40a3c3f920f903ce50f8b3300de2fbc5f0890b150615941078c0917ee3054237826a807f287c7f2803e81cf287c59980d500de416c101890a81ab2e445f480d517dd00fe03784f309ca051409f814109ee050c01f8903111224ac0188b0c81ab2ccc17480030dca2ba416f82cd164a306c28d832d06560d4c4578890818718ac037c0d5125e01bc60a80c317d2287c5c78141028a238406a82d5059a0b9c1f08b3b0a9209b403f843b01e6039c06a8c1a81cf035427682d50bde152407388fb16c5039e27282cd00de035430684f30172030c206814101fe039c4dc85b9136d03ce58988fb161d035606a8b8e81c7000c4c740d580de305403784f301721394061840d01aa038c5128a1f0282051447081fb05b604fc16a82df059a0b8c7fd81db0f6e1a841a980730326001c7f18bca81c705040a280d511c207ec03784f301721394061840d143e04fc079811501c605240a387090f85051e03784f301721394061840d01aa05040a288e103f603cc07181470293287c08a83e1069604fc0a288b10286005448840e38282051406a88e103f601bc0618c4505ce038a079ca1f0282051406a88e103f601bc27980b909ca030c2068b2b167a0b9c1f08003144a263c59740d595e6030c5c1806f143e051409f81fb01aa2e8c5ca8b9907c21edc2a4862506a60d641ab86a11fd22c645d080f3034a01ca071cb11167a2d9c07f80e281ab030c5c181fb05c6189403780d50792052415e800706790af658882bd18f90cf67f4833d077e2c54580825716350efe50f83e10e822fba19eca1f07c231543a08b3882932c24607806f05c6030c5c180b903f6287c3128fe9115a19c42a486a101aa0f2415e83e1050203cc472814904261d0458b42bd96ce095c5e040f3943e051409f82bd05020d4c03981931fc603ca171c0c317d107ee4938b8e81ab287c03784f301721394061840d01aa0efc5c181fb05c62e8c62c874318bd0b8e03784f301721394061840d01aa0efc50f81fb1ff6176c2e685f309da13dc1a88b8305c62e646268c55124e076c3a7858885c701bc50f8ffb05c62e6c5cf851515590b8e4a785e283f7030c61d8b95186e2c2c61f892708960cf20a3c0c3172a23640718b2a81ab01bc27980b909ca030c20684ed20a1030e06182d5059a051c16680b900de0b6c0618227028613cc0a082d505be16c40fd817d001e02ec06a847b0c3e0b8c4b58a2f1236289c0478a7c85c7287c618897881ab0b8c06a8a1e85c7287c09f814305c5035606a80a7014a40f206aca1f027e050c48f80a11395030e03780b905b60b541668201153e0782060caa716f901be27982db05aa030406a80c300de0fe41e3820103c6172c4d3406f81860b6c16a806f0aaa0f1a037c0c311d2030406a82671706177424c80030dca152435084f305b616cc2ce8203087601bc27e8145027e0b7c16681a900e627545c78fd511b62cb459b889717ba10122eec2db05aa15561eb820101820354061806f09fa099c5c18a1f028a04fc16f82cd03c21bcc10181a900e62a3c59244fd89ee071a037c26709ca13dc16f83810e761804826806f0aa9099e235894481872e3c5fb81450282099c470892701850e1e80482f481870304133838705d6030a1c3c0b909e6139416d821d0b66166c0078406818705040a288e117fa2c245e48ba901862ada133c0d509ca13b423a8b2104ce09ae16a84ed0be2204a133cbef05d6112c1338353181214644ee4267970a0bac50f807f04a2112c3bf8b248447268c4a841db8a921db41738c3a81ab030416d82d5059a080451440c1818203540ed40c183b6030416f84f7209a02e427984e509da177423a894120760dcc20341db81820b5427685f1059a01fc409826a81ab088c06082db000e13cc2d98a1f09ca05140a084ed11d2035481d83c30b3611e417982f1040623844f8800f070e0b9c2a48b090d66222c432898b022a076c5c940d58446030416d82df000e0b5427685f1059a0fe41de84fd0c3e099c06a869b14662f0a34dc3bd0c3e0fe427e822301820b6c00382d509da17c427985b303f20b3413380d50d3628cc63f469b83da2d4450f84f30d361da230fc2db05be05f416a81f90282050c5d68c27185a2e945ab40d58b6a2fa40a0814509ca13b423c88e111d20ec4173885d161219cc4f382f50676187c5d480c3830a3012060c4f305b616cc2c084e505aa13b416680c10b6a1774135860f00fe16642cb847904060fe40618987070d030616f84f7209a0b5427685f105b607e450f82cd028605f406080c301aa2eec5db8bbd1692157c0f780bd126d035616f84f7209a287c09f8141028607b437d817118c62e745af80bd121224ec49b88fd0f5a14a406a8ad68df7287c09f814312321a4c05089c481870b6c16f817d09ee413450f8143175a309c6148c2b16ae05c42af895c81830b7c27b904d05aa))) (q (q (ReplayFast.packedGroup 6 0xe3414a828b0522295c14b897101ae185c09c82d10bae108c03c86810d92108420b842514b2298449283a5019a093c52d4079871a13a452b829d01ae185c09c812700f230e43658421082e29645308135075a297402988be80f3295c14e80d7024e04941c684230792185c4038273020a040c01180c90a9224943a2811d084a02fc27b80790eba22fc1d783ad14ca2964280857f0b55108e52b80d70c2e04e41398a5f083a1b2c26d8c390c7a040c064808e87cb0a54145829114ae0a7414b897101ae0b4c1f284230cea1a042c444578b7e17f41ad845687cb0a4414a83e514c20a5c4b8848b0b0e109c52f442385220a541f28a610516295c14e829712e2035c30b82d104e6040c2118a5f011e107406680c9013e150427e88be88470a4414a83e514c20a2c52b829d052e25c406b861705a20634213803f14c6131c535851d084a2494066809f0845147614a828b0522295c2df829d052e25c406b827305a614742b285fc87cb0a54145829114ae0a7414b897101ae185c09c827305a6105c2c486830d0230e41f281050d9200bc1c9858f811a22fa1f2c2d305220a5414b89710516295c06b829d0b121a1437e8417058e122c2428a5f14c6161c26f8433085e249452c80a305f20f942c0858314d6171c3064587852a0a4414b8971090a298c23f858702411626093804b00a6022c45f451d82721dd43bd8c390d1218ec0828127072600bc025851c8b0f0a54145829114ae0a7414b897101ae12f42608a6114d6160c2c385ff0ef61a24092809f014e028c52a876f1249161e14a829105a6159629b853b0ada2992211c1250d02185c09c84230d9210942aac0d11249108e1c8838f14b20bb452d424f813e0a54145829114ae0a740928683187218f434084ef071a13a414b8971027209cc2478105006622fc1d783ad0746299452c8a5d0c3215143648a610842108c5338925049e0ff41ea413181ae03744e88a63098604c22a0c2730d0630e4082802f052a0a441e4808f05a20b4c06884ef0119032652b829d01ae0b44092809f019114be1ca86cb1872041401780330a3b022445f408f811e24940488a5e811f0254047892889fb04dc1c9805309722702155c2ab0265126e24d83a50241093e21c824f0b6113e627c84fd123e029c48d44fd8142028c51644f99396241405289c689ef04ec212863a89e7163c7e944ed9d2a3c9c0c28cb689cb3c94793855f1e5112d61fa83c689330664695448187a20482227c39f062d103617389a320e902b610983e10159101601289fa877f384c6ee81ed1c050e6e1b6812087170ba4318435182d603121a2c45f066d0cf66b881eb1cc10cae19581eb13ed0cae6cc81ed1b810b8e1718e2e85cb14dc2fe42e39946061472642df89560e3c24042db81160b6c034806b139d0b6e4eb806714a50b560db8ae4822f104426f84ef02760f5c08b808f0122298c52b8a5f14ca12a406e84310c32136c33f8105005e0b5208bc41109de045c54482df0c32022c046802f0cee12d425889db00d22a0208bc41109de04ec25482db0e62136c017867f011a268408b88c285b7186453880dd01f22d1216ac13b011a0b5416d82df090a12a417186170d9630e4172808f14b20c9e00a88be85cb136404f80a30206034c097854085c729ec00a88d085bf29dc00a88cc85b70b6c53c839b11890b6e00a8399119d0b5653a80151195039607f80e481e330bc1fe80b901e20f1a166c4c309920f1a15ec5170b89037e2af80df0e2d09fe1e18933078d09c622488e684d70e2c60f8c7a84833a547518fff1d3108e601583590de107ee1cf83ab128107de346845f024100fe01f904283b700fc81c41a5807e21ba0c6c03f2059058601f8344829300fc4ba4145807e14720a1c03f0e05050601f86f4827f00fc27c4135807e0b92091c03f12f5048601f827081e700ac00140e7807e113c071c59f159a165a06ac03f0672301c1e383770ebd030e01f80bb066a0ce4176902d061502ee1a183348173087c0f2406f84820342020c51911cd00fe0a0814515e200fa01dc64b007500fe276803f09ee0d4403787a517ee03cc50f83dd008101fe17380e28083010444f80c2807f02ec5928b09027e02ec03780b909e6139416a82df00fe1e9406184070876063401f8041143e222c0a1805318a2035203fca1f017213cc2728145026a050427b82df059a2ba41c1888b00fe22f4091812118a6014c0d3853701ce02840a1840d0b020524463888f11820e3c24785930b2a23444528617084a1dac2ff41498b02050c4458a1f01ce02840a281350282052444d88df04fe05842c98595117223bc47882390372185c82941498b020b6c0a2813502820b5401b889502c2164c2ca821d111a228c45281f7047206e430b85ff11261df413e8af88287287c44580e7014605140a08326827f0bdc079c03f0876030a073c14502862214440887a817701bc09f814101ea10ec0a2813f01760d4c039819316122ba40a28143111623cc50f803f05ce01042a486a1000e02847ea8bc881772ba40a281431612222c05d88f281ab221401a8a72817700fc50f804118a101fe0a088eb113a00d40198976808323a4061403f807e2fa450f80d50146003c0a282db027e050416f8ae902f6010405d88a7129201fc4e140d58012003c57482df059a069c0a1814505b6) (ReplayFast.packedGroup 6 0xa5c4b8828b04e60b4c16384e7007e10ac21c8a61124a023408b403f852a0a4401f8a5f082201a4535804714b20224532839900c601ec14b897102720b1c5338501018e18ec26d86c90eba1cf433f86ff01922984083860f0c1a14dc2c08563058616a2083c297052a0a444b8828b14ae16d42e38a6301ba0eca064c297052a0a444b8828b14ae09cc163842d124a023c4d081070b8e298a063c295052201a45358063052e0a2c16380c70a6e183c30885c714c612a42578a6113a20fc407c812e818f0a54148804714b202245328a670a0200fc0348a6b00c601ec14b89710516295c13982d3058e031c530842d124a023c08385c714c612ac06441078c1a21a46df858102f2077c3aa8d971872096408140c7852a0a4427384a914c602362e385ea807f0a54148806914d6011c52c808914ca0e6403182c7007e10c4063843314c2299c2e389250a02183c30685370b0213c411b81b7096229442a88a5c80d30a54148808914ca018c0238a59011a0484034843114ce1404083406980c6023409082950522011c52c808914ca0e6403d829712e209cc169811d14ce1404034411d882210ac21c8a61124a023c2598677005e00542c7408d80f60a54148804714b20a5c4b8828b14ae09cc16984a1093a125c52d8a5f14c6106c0464069852a0a440238a590842018c03d829712e20a2c52b827305a601a409084a1092e296c0468a6280d30a5414881070516295c14f804714b210840448a65073201ec14b8971027209cc16982c709ce0464530842d124a023c08e84b7097629744e8806914aa161406d8179037e06dc3aa88bf14a230e4035807d0205047608e8677037e00bc2c741198966160c31d877b0bf616d42f54107852a0a440238a59011229941cc8063093a00fc0908a61086612cc2c18237124903de29b82950522011c52c808914ca0e64031807b052e25c41458a5705a209cc16981210942127452d8a5f08360234535855114a20a8c39e867d027e2682064c41114ae25c45318a5914ca0e6409c808f134219ec61c87390d96103c15184af05b622fa063c2950522011c52c808914ca0e64031829712e20a2c13982d3058e00fc5308433022e2492058ca5f08360e6409c80dd095618ec26d873d0cfe2b042078105143a22fc0179056814b02c40664069816e01a4193408d872a04e406e85bf05be12b42978a5d09b6012c33f863d024e04144e8803300d222fa044c2d3209901ee148829505a618648268a6480c70a4414a828b14ae0a5c4b8806309be129c26e804714b204e413982d300f622fc04689d1053a02243be80a5018e136c1c8839914ba299409184bf14d6298c2b685bf05c9031e14882950516295c14b897100c6137c26e8a590c2629ac09184c1098e297407b8a6105f20c2c5cb40a589be129c14a828b0522295c1688421082a299c53085b1097a131c2c08a6314d616fc2fd408984e60b4c33f863d020a049c017804b011102360318139011901ee1488295008e2964168807a811b130c26784cd0992298c5358a5d14c216fc309829f0a8a1b0412e407b89be012600a8554808f0a5c14a829112e20a2c52b82d104e6012402388bf00f60484031808d020604140198a5b01a20bb4047408d94ae25c40908063094e19d43b886810dfe023405289d1053a014c0928a5d026a048c25f8a6114d6298c2df85fb07be1152052c4a70986133c2668a6314d6297414f8456811b19d437f86810ee219fc52b897100c6129c09c823114c2049c4e884c3099e13345318a6b14ba184c14f85bf0bf60e4c22a83d909b501ee1488295008e22fc14b89710516295c13982c709be104421a8429086e03245338a61124a08ec03d807d020619e433480c70d9e027c09989d080fb034c098407b85220a5421b8925086a299c11d86170852298414b89710192104426f81390516295c168827305a60b1c025808d006601ec03e8a5b014a040c4d080d301ae298c4e8812f013e136425884b314ba29ac2e39054814b19e433e8c390cd20b1436586cf053612c44e88a5100e22972046c437124a004c50e843514ce08ec2148a610192104408386750cf219ec35386690c72031c04080a514ca295456e817b152229440aa8537053606d40ce4047852e0a54148897102720a2c52b827305a60e5c4928047082210d421480c914ce298430b823b011a022c01781070cf219f433f86690d9e2744033806914a2297416a84b114ca136c1c7907714b5018e06b80dd13a2130c531404785a602340248121094e0a4414a8397124a0a5c4b8828b14ae0b4413982d3058e022c002800700c6011c56389d105da295406b829d011e0462118c4a714ae132425e89d10462049e14e8126872f0b4421b80d080930a5c14a829112e20a2c52b82d104e60b4c27384a10bd2127424b8a6301ba093c61c8049008e0232024c97114b604fc52b8a6301ba297c09c8049117e00cc1cb80d1124a322c6498b03083e1b2c221844519222c9c647424f820604fe068808e819310bc21b808e817f0a54148807907ca297414b897105a611fc245848514be298c25f8121086610bc4928a59002a22fc032808a80f30a54145829114ae0a7414b897101ae0b1c27084ef00f2123c2428a5b14c604fc1d483a7073a296445f8a6514ba140402981270d0e1ce420785370a7629ac2e3860e80f3)) (q (ReplayFast.packedGroup 6 0x2f1c04b8483140d0a2628d8270812f09cc5f383dd16da002c5a7813b04e62f9c5e38ba702d604f400d86430cb20f6c60983dd16da025c0f381eb054e2f7a13cc9af0b3509ce007800d16da04dc5e382731826401410986630d3e194c5d34273978e00345b6813b027a04dc5d3816b0036190c33180ab01520f5c10180090b3e166c0bb82b9087e13e2127c37d073508de5fd816f001e2f1a119c51b06b209c2035c3a300d508c6175813b026e0f740efc6250cc202aa0e5c11515be02bc3338750838b083c82041bf8e320c02072c02301c906d62779046835b00ac55d419d8a2e13fa0c6ce45061e392a0bcc2eb0c4904fe2188ff6826324e41db4127879a0ee4376902920161492092c3c5078611641f48120824711b41a48343068e0f4409080f5099a2baa07ac0fb01ea0a2454c406b80d60712042c1cf0109047630089411546159c83b4119861e22ac5d7410382de4194081850e822f191c010410384061684081410781ea0aac07c41058aae019c2a9410387fa166a080c51b1ec903de1ab909f15c1022613c808881bb11c45ba860113f9036e041804281ab034470a83fb1efd03461fc83fd1c0d032623583c4818f0d2419b40bf897e2af417a839f070602de1e18459026902c619b81cb01a902962fb885c8113035c081407d8276122c048865080f710a4181844e80e30b1c16981ac80d314dc0cc85f5104620fc15b860a80cf0adc306406385ce0bea024c20d13d1011e1e983c4807f0a54148829705a225c401f84ef009204fc14a8291007e011c45f804914be0ea41d78a650c320e8c13982d10516295c14b897100c6122c270838d09d204e403384db0e0e19fc37c810313420f3c0698a6307620cd423a4067852a0a4401f8047117e0e8c52e83ad14b20ebc532829712e2012452f848b09c20e3409c828b14ae0b4413982c7096e12c425584b914d6298453189d10b8e13cc434860f0c1a299c52a85370b0208cc2808299054a2fcc3aa81b718722944081806700f9011e024803f05220a5414b89710516295c1688273058e01c403484d5008e29641d2839f0756296c52e8a650066259c25b84b1095606fc33d8a6b14c2298c31c85c709e602044348a6700962954119807d05320402023c2c704e60b4414b8291052a0a2c52b803f009201c4034897100c6297c245838d011201f408186790cf618dc37c86e7008e29940528a5d073a01ec52d803306820f3c19f851f088200ac47340a5807e1384148829505a20b1c25b84b1095612e45358a6114c627442e384f3016e18345338a550b0208cc152404784e60a5c14a829100920a2c01f807114ae0b4403483a114ba12dc255804714d50226163827305a20a5c14882950516295c01f804900e201a426a84e1071a13a44b88139009601ec52e84b7096212ac5358a6114c6171c27988690c1e299c52a853704660a640448a65074e153452d8ab314a200cc23c81b501a60402044c1bf0a022fca03dc39d0742296c532803309ea259a03cc2f906c501a64b8806314be122c27780d1124a01a430c8a65002a0eac52c406989de0e3433b803314b60e94034407185a225c4277813e80c7297c24584ef09a6106c20e841f08262964533892514c20e7c1d584f314ba2994535829f0a76018c12780d7014a2742031c6750ee2177c8184049852a0a4401f806314ca0ebc45f83ab14b213bc168804880c700fc277829505220b4403183a9074a22fc034c04914b1018e14a828b0522295c14b897100c6298c06e8485007e09cc1638a5b00d212a425584af14c229744e883a3073e22fc52c80330a12012c5278015124901a614a829114b60a2c52b829712e2018c53180dd090a186401f838d027209cc0348a6700f2274403888bf006601ec082875714c101c614882950516295c14b8971007e0e34277861900c6298c06e848509d204e41d683a314b22974210831b0d921bfc038845280f7186409c8033020a142461c804b0d963004212892480d30a54148806914d6018c01f82d109e613bc27483c707a901a614a828b0522295c14b897100c6298c06e8485007e13bc27482d1053e16fc256806914ce16c42c085fb0eea1c0422a807187620f52034c4ad052a0a2c1488a570b7e0a7c14b8971090a186401f838d02720b4403c89d100d21dec31d84f7082e24940528a6080d317ec2fe85830b0a14ec29e8a6114aa29745288071016d018e01f84ef09d20a5c14a829112e20a2c52b806314ce01ec2da85c714d60a7c0448a5b091e01a4530808d877a0f52044c38d07520e941ce88bf14b229740df8501096e1de203dc03f09d217aa034c4170c3200fc1c684e9052e0a54148897102720a2c52b829f0231018e168803f09de16ca01fc291052a0a5c4b882d1007e122c52f806314ce10c42d94063852a0a2c148806314d60a5c4b8803f090a298c2458a5f031a123c52d84d709a211fc13982d3058e02fc4e884c3024210bc219892500d208ec52c8a610b06295c14f8501054a036c3a981bf036e1dc445f8a512062019c830406380c600fa034d07714c9018e14a8291052e25c4242804794c6171c39f403f852e0a5414889710516295c1688273058e011c52c806300f60224532806914d600fc09085e9093a125c30785b314c614dc533850101ee02c452e403f852a0a440348a6b008e29640448a650732) (ReplayFast.packedGroup 6 0x8c0128d0687770ed40048cef06e627841da8d6f07720ed41b98339066a10ec014894b023a370a1dcc00d076a358c1b989e1001a0ed46e78373001a0bac1da8ab5193e389c4fc8de0876b0dcc19c8467066a0ed41eb8524876b0dcc19a833908be119c00682670812048408e83b90ba210ec4f080090eee030c00783bb0832077c67d850b1ba5077e4f080bd03be345c684852f076a243a297c3cd1ab10ed617583b50dda1bdc32b8f611815077e05e82eb03be390429783b5121e250c37b80590ec514be1e68e8a883339e46a9853d1c410eee29783b906e60ce422f8467001a099c19a840902420cec4f080090776372c67b8ab505de386470f810b193a0c2c6ef85a3159e03fc21587d2877714bc2c083b906e60ce4233800d04ce0cd4204843b001e0eec37786ed0e92402c55a8aa30be610642a08dd51bda1f9464a45418b1a080c10681e51bb238143f28c988a7b04540ef80bd0f4514be1dc858106e6003413383350672119c204843b001e2a8c2f984190a5e0eec37787490b1a080c107821303ca3a3c77a89691ded14be133852e8a3f084c28f8fe28a5f003c74c8f3f1e8a1ad477243b986e60ce42338335077214960a2830a87730dcc19c845f08ce0034133833508120484007800907ae0fb44f0843b0771147e3a6858c8a3b05bc35643b985be0ee455a851d0a3e1b846b0451f8dc236c46bd8db50d5a36da28ec0230052322a204c4ef074e0e944a084090615142e01486e08a1305bc28643cf990a0f3c68540c386e6030a27ec34d008910be1ed874087030fc464040b7947e0e0421780b7078910be361842f024113de6588ca51936322466c84f5842619ba278cae320c61dfa17cc02905f1037e2fa80de89d72bd4273d0ab02a1136e423850f04061c9c4c881e089b3080c0f042b183c60794158823d058e0802240c46108b212041e144d7883e13565368c7885ff05c417f443984920802148c2e90871098601583590601091e123829104c1134e1e281e30f6603e2098c3db079a04c2268c3db131d0b5e0cc8ad5206e0b5a267ca971fdd0a9e153821f189d122e1a682f48113122c044441b885a0cfa044c1390836025426d867f0111130e11f824503c112fe2fc842081d701cc0028abf01d6010a25cc1c709de40ea25bcd0f0abe32b404380770f36278a259c35f050112be1bc8120895b0f3425541df822a00a405e81de83970f7c0e544ab85d6260a254c3491565129e1bb8120893700a4275449186920bd2247c48f09222a142bb8a8a892315d42b98a86891f29a4533857114bd12260b884f881bf144406f40f381e62de2243c34f05e910fe012843e890b0bac791447f86922dd213dc20d04f5114e0b68453139911d651c89cc88af25b45684455887604a2229c4eb0d29113e016838a888b080c4ce427b84f63652221c20d1379110617485150e3d10fe0c28ad6887300ac2a4443782de4252112c2251302235c009892c88471164090442183da107e0b8815080fb107c03e430185ce3122093c2e7060102a617380a881270bac093408f811e024a03cc4b100f1107610e9058882f027c75f441385d618ba207c2e70f79101e173890083ef119c0fb43f1863222ea162c28b05890f96217849a87b300745f343d5875a39f208bc30f02de045c63c413185d604c21ccc1851fdd0c460078176837b0e6428281bd0dba0c421e7c1851a450ee66768cf319d233c467286b519cd0e5e0f78396876f06147aa43b388520eb4090439b87da04821c1c3831ed2251c753439783d63b6a1cac37b13c106a616981a88727333c03b8d3887231c2c285438fa0021b121c1d01117b635d21bec02b1e210d8e0a083c68683131c619433f892a12f4090405d8e0a221c43e805d11050b7e16f8d72864f12fc22f836702410c061af851713460c0218fc3f906150c6e38881d885fb07b40c288f516e50b5614b8465024102e610f80b907fa0a0c2cf421b8c02086a13ec44b15050846187909f0539081e27082d4837f06fc56c41bb86be42540cc869d0e5e151a040c16f061e0f7449f86a30da20844103863f20161c2c00f8baf02a214340dd808104fa316a17dc2e705f90be6173863085cb0ad43d042df82d605c46be42db85b60b7c244848b13590b7e16d89a909222bb216dc487091a123c4d942d586ee2a8a162c5c90f190b0e27084ef080d0ae60fa8c7302da25943a342b7804e0e2a155c34302410a960b689ba85470bac38a429f83321692111c2eb04450a7617384fe81770d9c05d429b8b3616641568c6c852f0f1c1e2829587e60a4e1e98120846f010c14980448277087482d4137a112048c5ba40a992020d7c824409986d60cd200dc01d17ce006c0068b6c8037006c04b8bf5027604dc04c865f0152080c11b8bc70426082c6098bdf07860784139c59b027e305a11bc01d001e2f9a04ccb4f0036025c5fa8657013204f61e483c2803704ec09e823704e6197c31f801a84e700745f3809717ea0fec5b683d7027604dc0554237803a08dc5f3401d827604f46068bfb174e0c3c0b8801d0c821a3c8578b4e8463119425a409782760a545b68097026e09cc5f380ab0cc61b5c4a882310cc21bbc33383bb063e263c5f64295800a0a545a783cd18190a5604b8b23052a00ac011802917da2c1c5c6834918062dd460c85130b210a561398be70016))))) (q (q (q (ReplayFast.packedGroup 6 0x24670980bd1b59023e7d58fa30bb23e9a00ac01510a102160bd82e905ce023c6648d331ef601f47c0808500ee02443cf85d91ef902463cc807d05d20b9c1f187831b36025404887910f020914841417b85d20b9c0478cc91a663dec03e8f8101420f4c7be85eb0bb2021403b879e81ab07d429a40d185d20b9c7bd8f811efa17643cf873f0789023e050807d05d20b9c0bd83f907ea0ff41f480d11f023dec6998f7d0bb203540c884e90bd6023a0c8c121062e0642047c863091601ec1ea824d10b61e7c047805505ca20ba06ac2e705d23dec7c08f7d0bb20f4c10b85eb01aa366a0bdc31102f506461e9848682f701f417482e71f023dec7bf8f79019a10a418b84e915623df42f5817a819b0b9c1748f791efe3dec03e8f81156203347be417b8bb2168c43a410f8bd63df46cd85d901ab02f43df40a185d20b9c1758f77060e0bac17480a11f3e3e647cd807d1f423e7455880cd8bb2168c43a85eb093a0332050c2e905ce0bac7bb83ff08063e6c03e8fa11f3a1764050800f061200240bd8d3f05a6070c0e785ed105e1e7c02a885a819b128417a40a185d20bac7cd8fa11f3a176470582e71eee0b24168823f049617b441e87bf01421fb4004813280fb0bac17483ef1e620f5c29e83ef07f60fe403e83e707e60334090800f01aa0db41748313156205dc17a83a70aa6155c2f9819302ea043c706417582ea21b442785050ffd05d60ba87f50a021ff20bac5070a062132087c2e91f52147c77e40d58a7a0f241fc83ef05d20f5c00780d51e723a5c7998f3b0d6a3b8a06ac53d07f60fbc17482e701aa384c7068d5f1bba0ae46f5407d80fa033622d84e90a7a0f9c14b408f811e014c3ce85710f3d023e3f585710fd902261748089011e351c6a48d150a3a3502047c1150fce1e1c02a87de811335ac24a8d0280fb14f41f983f900fa2ae41a0861103ca0b1c16481f90a7a01f41f983f90c22003c16484f305960b1c20085c7077a11bc1f3812107f60fbc174856b0626122c0ba80cf021e0644113808f1f5e3b2466b8185058901f629e83f307f210041de83e702420fec1f782e907ae01f42e783131562122c066836101120a1c1138f38811314f41f383fb07ae0fbc1fc83bd15620fcc090831309160334067846f06c2094421d82e9021e003c00482f502ee13dc11d83a9011215340e48469084508ee7378e131f6e351c27a8f028393043c1748227011215345b081910392168c211800f08be39c407f8dae819b0ba416c82d10ad6064411d8227047a0914007842d1c1a3ea40668efd04262022216c2e9058a10b47658e910a3a3772216c42d030a3ec477f86b51c1d10b664d8cd90d6a32c2162c8191036140c3f7423b85a20b640c8856b05d23ebc7d38fb51d92335c2af81851031089e174848f011203342d18fb11d96061466c40cd9f463b0c0c28cd28113218441a857710e901f629e83f307f2100423783e702420fec8348a1b0be2091c16382d305a204bc113853d07f20f9c2d882c5094a0ef41c683fb07de0ba42b58313091603342168617011e01f4280885f10e61fa4421883301121f4203ec61710a61ec442587e30f9620dc25d823b014201f2047cfa31d86334c6d48185011d10b643687eb108a21dc43088350fa6213c30c8089897602221f7c53d014a15141f783f307f211ac200d06f068241721f7c5450a7a02ec2a8853d0a8a00241f780bb073602942148427085a12442b482eb010e131c200884d0f7600543cd44c785d63efc6a68cdb00ee1532200c5630802157c2d18fc488033f2c2d18fbc87df14f42a2855505d6029405d856910da0fbc09084c5098e132420089e110b221dc3f5853b1aa2387408a8e7487df0bac29e80a5017615142aa856910da0e6c2b183d708520fbc427854705d63f2c7de8e1d1da21ad40078f0c8a8f0bac2b28e191d9e35340078f0902d6151a2b2c55f0a0a3f1470d86ad001e3c2a1cdc3ff0735158e7e38fcd0abe3f022aac0bb0856154609084bd034915363cc85750ae21e44834879e8a8f4254109858a8a8b0d1c1a2454185ce3c8206cc0e101b2202c84987c68a7b142c17582e70a5f099c791403f807e17c2285c2e705d23c8224ac0bd00b90aae1a382aa809305b402444858bea1f0223bc2e905d63cc2234cda901fe39b2233cc8f1956334c6588cd90572335a22fccd5191232c40cc822488471f1400b87ca8063108c0188033101d108e3e680350f8d10661738484881312f4262833087db21043c980330f910f96023812087770f7c0fa83cd0c36405a1c5c51507150ee6203835f213d0a160f2828503c10ed60c28cba86e73d242ec8f4485df3d040a2c5131e910416192897d0a11030e2308422814b030c1b98335014a0dcc082830b074a0ce423083e5024a019e0338aa2820b02941b983f907e60f9c19c833f074e0412061c3730672030c0528373092a0bbc23480bb028a0484551830b07da019e033860d0aae0b2c83b42ef81861254052847703bf130410340c386e60cd2052c37300122784007800d04ce0ce419a877708ce117c20481210ba20ed40618e1b1ce6353c6d98115017a1e8c08e8e731a9e3f1c6d98f0b0052045410980bd0149030e1b983350672117c233800d04ce1024090811d07760ee41da85d10876278400487770186003c55a82ef197e0c2c1eb81df1296) (q (ReplayFast.packedGroup 6 0x1f7416982d9006a0cd417482e71df23de475a8f7d02da366c10081f50fe500d605080d900a214dc2b582d30ad213a42f881cd05b20b2c1d784ef09c21f740c9830b0176003403e80090266033c0e9803505d201740b880d0842f3b940cc8d1e80ab0284028853700aa1f7419a4055801e028406c805505e9036602885371355015617482e71b36014429b8007001634cc0d8870f1c0e085c05e87b500aa1e02028c0a100a2036412682b103260b4420c42d581420b4614982f5078a0f0c2308429026a04841d5855685630bac1738f2301420f44097424d80a20932149c459008d050e0508736825f0cd419b836901850366285805181b204bc0c980a105d2076c0e1805106260bc400683c3078a050c00a83f906061cfc2d685571f4a09d606580d102e20242028c0a103b6070c097819305d20034004800f05ea05dc13a80510aae0c2c18f82931f49014617483a306da01447da427587a60a541b182d504fe0c2a0edc3d1062a0bd20e1c0bb0386030c1b883e4825f036409780a503921f744d5830a825f002406c82e9025e3cda028c2e91f4a3c040b78e111a8a3b1c0bb82e10f123dac02880550fb21fe42668275026504be17481db03a204bc79941db8e1e003c006819305d215bc82684e107421f840bb830b12c604bc02ecd411c1a0c1c02e412f8e1e003c0c980a105d202240e681d3006a05c40b78e90806b028417487f70f121fbc01a8cb881131c3c007800d01420ba42b7904d05ea13a427084ef07421f84065855b06160c7c1eb807d08f616b42f5860d055a0ac407d81db0112025440040d988ee0bac0528f4281430b94518801505a20284174807d07f2036409783a5074e2ac40ba808e825f0b4406c84e9074a0ea42f58851025e1e7a184cb7b01f10c1e05e8da885db385470685a31c2501a6106806885cb028423b42d185d202842a0424b817a1e9a097c017100103fe039800504ea04ba06ac0090355028606a80a101fe092c176830a85570f44061424b81fe03540508525049611841e0424b81fe002407f834305d602942b4800f06920b4479f42299b42369c2ec8da481ff028420c80ff078d046e1148f0e81ff028420c8343090103d61e883c281ab0d241558379099a132c1bb84dd05ca0cbc05082eb05ce03d4085824b060e332c69a8d9d1cc603fc3e187cf01c21f2483680ff0f861f3c07087c90fae0bac1738f890bea035408d430781420cbc1e3424b82160bac1738f87199e368c7338a2501fe17ac12587d4823703fc17482eb0f861f5c3e787d502361142162c2e71a7a34dc6438d011a7603fc2ec87d485570b9417582e701420cbc15582c51e450b961ba8371014a0cbc1ce80a106920aac00782c500030d4c00082eb0fba0b446a68cdb1f7a3c24767819900ee05ac2f242d182ee021c18382eb010e05dc1688d4f1e160b9466e430785d63c3466f8d5105cb01dc0b7878885a3000417584b70abe05c43fe42c587a20f0215cc2b910e10a4e558817481430d0c050428b869203d2114cad31c890286050842901b20c5a0edc2e903b605bc0078f05045237ac77985a3041e20ea0edc2e902de003c781409185d21fec40087ff0f4e15c404840d9860e028617980a081ab0a2c2f740cd85ce062c27688170fb6207440f80d90b6e39aa050c0a1002a033400780d517f20f1417482eb1d823e6c7cc8efb19a205b40c2818b0fdd0356066800f014201f417482eb07ae0d3c1cd800d01aa0f147608f991df63e7c7ce86b51c15035625e847307ce0cfa066c0a105d20bac1738f77078a03341f4833e81430cec00a807d069203540e483c50186106c21580a105ce13b43f7880d00321ea206ac34706920cec06a833f0349035600a82eb05ce10ac0ed8f8501aa3ada0edc42b002a01f417580a5001e0e6c304856902ea3f0c7678fbd1f823c242fa816b1005035617582e709f6332c7c1818502ea15744fa8533101a141c40d40d185d23b346ee8ec91aee02f43df85d91d89028617384fb02fe27d40ba8f911f16367c7c78eb90bb2035200ac01501a2028426281db04760a4c19783c48527034405084c503b608ec00a82f5085204d406180468477109c14941db81420e7c1ce82f5002a03441de81da814301f400a80d1047613bc26f8427078a1cfc55a83e903920b9c19a80671fda062c276881d10222064050824a857321e429d885a849b0b9c794424b9f2e3e4c2ec8f948477005411d8343067e0ce2122c2e7031613b4408878b103202841c9423b866a0052113c527103107261f383f30556070c1f983e705560d9c181829505e9070e05d80c30661034600a841901a2043e1848ab481a3005417584191e8232ec06883751a3e0d940c58e99076a01dc3c540d1802a0bac20c80a51e863d040b3807d09f6062c74c83b5029e2044348871d01420dcc29840a180fa14ec29f881f1fe6201200ac0a1002a0f9c1f48429019902161748226802b021400480a1021e0f4c27484dd038601f417482e71f023dec0c89057078a3df406883170e7e176400a410f85d2072417380850012381c0e1807d05d20b9c7bd810f1f01089e04882e91f6e01f47dc8609090a3ed20fcc1f90bb23eec3568f0683f33ec43568efe812b025470941c981420ba417383fb1e41070e125908282f7402c5d54015802a1efa04ace0f0bb2385a042c3110109) (ReplayFast.packedGroup 6 0x39ec72d85150209036673f8e8501b2398208fc0e7022d046e00088dc822f000438f869702d6139c068410f80021522086c51b1ca904160f6820d02c5039e28a8e4c81b3083428a80d582da0282068c16b0141033e0f389bc819b0c3c20640cb800205ac38f80a10d2e080c061d0a9083d02261ee8088817307b44df40b3948241d2053c3db061e290463c40a3800228e41cc40a18002138a04ac00102d611d2048c3c7078607942cf84c1050618048484015878e0f0c05c821f185e40cc00a408f83da083c1f0900d038a1a4c35780190bcd02360008162811302f408b4087800223b480c40858002003c1fc8159001238b467e8e3902de021471a80a5144a38ec71e8199146d021621d83c306322a0c71d8071212209fc2708607154501f61a9810480f305bc1eb83fd07f23714719820b061e1a8a038c601127a10c4071406f841a082c70a40699fce3cba02ec001145501561058dfe808f185c0f681e90b4d010e0f58d64807b0c3c5b58324806f000431840359be2002467a4031a0e6032a00ac2cd2121004e2f5873f008d000600082e90a820054000803501420ba40ed831100260fe400680cb006213841898009063e003c17a836d007a16cc223824305920b640f08133035e010c1df88208063005400983f90142076c0ac80e70785004e050801503b60174018829507e60484009807d0c1201540008311001a032c17482970b5a15a424b809101a205c47d2808f057100c602e807d07ae028400a81db00020c4400680cb00260ba4274800f010a17ac2d6803701a200c40b881f91001017602a805d06260c2a02ec0a1002a0c4400681db019616b4009800f0ad20354000803505d21fc4416882b0f560bb4281830680ab004c000805500122b2a02ac0a1002a076c00685ad007a28fc090404389f2000417481fd006e0b7c24484931d9207bc754403d814200540ed80010622032c18983a1001e05d401b4013801a028400a81db007a093c00983c300260bc41854013814200540ed80010622032c01e83f302420c4c1b68009001e0bd404685ad006e0f243f081750e1e159c04481a7058e0aa400980fb0219004e00080a105d2010c827801308cd00f600780a1002a0f4c27480010622076c0238141092e00cc00680370b5a09d2019c00d019500c600082e905da025443a4015800211da009c0a10061000600a82e705d63c8c0048001156a02ec05280150ad20152000c03d0026028405d803305d6029400a8371001e0c142b482f502ee000419b86c302120584511813f086207940ba8f6f1f7a353478480691f8100f600a82eb0066355405d80a5006a00f4670808700ee42343c7403d85d6029400a80331f9e004c05080bb006a043c0848fc907c63f0c2b4805d0abe20ac41c8867038200340078e23035e029c15a87e88027003c05281ab007a00d43c781770fe2005c00988250f560c54037403d807a08fc0e78172807b02940d5803d0176021a01ec0350fe22ad438780351056043c414803301420b9c1b38305207e209401e83e3082a01740de403381420cd401980a1060a0bd202ac18b05d63d0c7a08e991e7e0ed41bf4033814a003c0d580a1066e0cd41938433006a1eac1f7882906e22dd400a82eb001a04b43ef80a31be9005600a80a100a900560508b27002a028419a4015802a028405b80a1006600541498071018601e41f583c280f302840198015052601c4061841108c2050c2f582e70a6e2acc16a812d14fe153c03582370216062c27682db0fb6017440f88190f1612ec08f4071878204d417a4053824a11841e24033802a0e7c05082f4802b050c05082e707a617ac00a846d0556014c1d083a3046e042c0c584ed00ba203c3e3878b00663332029c015055611b4050805300e2020c11b40718142005415580531566012c1c683bd08da11840a183d30bd6042c03c83ab075a01c41d680ff0e9602ca03cc0a105d20b9c0c584ed101a203c3e38811102a207420a8079091a04e425886150dd502ce00380050166078c0f28447047a0abc11540b3855206a4136407181420b9c08d81ff108221241f688430a4e3332029c015055611b423083d3028602840d285eb006a0b9c085818b09da2014408881d211608a43ed82c500a61e2c1d7805d1e4d005605083330d16050c05083d107a602640e18071002a0f1c26280b304760e8c2f583f71142238406640b3855a183a038c0b307a60f440e180a10132050c01a82e703fa0e0c4188821055201c413440b387a60f440e180a10132050c1738251002a2c9c08d401587a600d40f181e5078e08f40598015098a08ec09a83a3040201c4112409986620da4253405d8142036402e85290a5a215202ec0a110ae14ac438405184b2076201ac05d006a0b9c793403583a2033c02e803500a214dc05081d305260bd41e183c5026a10a420483b301862ad404c824483a7033c050805d03a2050c01a82e707a617ac0e981a58d160694155823707460cd20d2c3d107a606941e340b785ea0e7c05b41d3831613b406c41d180ba142a0e1c36b095d0366050881d044e203a067c05d083100de1748efd1b523b0c706816b049500c601887950f0600dc3c5405d801e014400482e900ba34740cc8ee280bb002402880a105d6085c02ac1db038500d60288537006a07442b5403580aa014429b80a10ad6))) (q (q (ReplayFast.packedGroup 6 0x40e78641090613443b687250d421a540b580c502ba0dac150801d1b023624102802086830d041b5c36b02da0ae45d58f1686d73c547a581eb05a50da6559837b02390b7e0aa82df1b7a042c6dc4367804a1db434a816b17560cbc7a543419b120d046c5436584ce32ea1b0c3dd0cd6264a04dc30b1b7101ee03d809b06620c4668c8d21057233aa110c2b91b19026e03d8331013632d465e82b91919026e13a8695013605b45d5832b02a1026e78a8f4f06223d2a03dc07b06623214690832f044101ee198809b197a05b4646807b19850d3e1af829e81370cc413a8695069e05b404d434f9e963d3c3f28d88868305b45d5433fa156091204dc09b21560ad219ec3991a5d0c9611f8f168443347c0648ceb1a4e0f24110431d82ba080c0f081e702350c1e28880a285ab00a416a414382da0c9209cc2f5087604e2000c001063a0294183800902d60d2455a833706a6003421d814308ae362c6c48d8d053e33aa18ec00100120cc405283070eda1a5419f833d02d642bc18e8cea867f349c1858f5c8287349c7ae8dfd0332050a19ecd2106163d3218ec16d063a1db466083b7212d0cc6012802919090c5680582168003000418a806581a60d2455a833700ca08da18ac30720060cc47878f250572360a000c4ed062a0002198d0031e4a0cbe0b6876d064f0ad435081e709b20572192c1850abe1444299431d8052092a18bc029010d0c560128cb6860f0c1c1338f230012347c15ec2bd02d63dd2188c1ed055d0c2e0b582d585aa4252183c52f014a3d0c00480a508d60034512815907ae34947af8dfb0426091204cc2f307a60262181c16d061e135c85586a285d7040c85742e584ee0e3a130c51904c10a960f38203054903661ed80d884c30d5c08f417d82fa0592092c30f04c1039e1ed8560808f391c023812501ce00da170d04b05390b460b882b084f3168c0b8850e83fb07b404641d389aa2eba0dbc1ed056906b617288e282b7087423e81e504da0b2409ac2cb055204b60be88e2824b001c498411f8f6e043683188e681b30b6c7f540b98a2a0216015803680f707d415a4079835a0a72023ce3f008e391c03c807b1c5e04340428e7f1d02146c22482bf1ad901ee03c80d91c8e01ec7258e2f02da02e408f85151cca3974085868f139a35ba08fc16d02c6042c72b82b11ad1042e7ee8fe90c0205740ad8203032640cc50a855a81730b44042407b80f2391c7258e2f001a039c03d408582da390c1588d6480f7058c7ee8e431326371a03cce2f023e391a023c0791c9100860b6830f083e0084284850f084a06dc0234079810a01ec06c80b91c8e043403c8125025a391c086810b10d60ff41e983d1078e04d423c412d834e402c096418f82061082092ce5b012a35b203cce391c6238cc0b78079061e058c0508713040609e2085c16d024902e606c808500f605dc05c41038d2e06ba05cce4705d6040c05c816d05c2042c1e9818f00e20b440e98125834e0284805820b0249063e72383d7031e0c0c4ff906b1025042e0b683c3078a0f5c1f4845b02820c0c0fd848b03fa258c08583071ade145417643078eb607d419e430385a20bb60b18fe918f10b8672b8e6905c23722081c2eb10d60ff403882ed02da0c0c168810283a7397c0e98e5c8207058c7ee8713061e040a181cd691cd2399c857869716f10bb672d8d6d132e0252175ce391c6238cc03c80f7078601c471d42db9fd2058a042c07b01b2391c04282db1cb239dc0f6811b0056002468242db81b20b6c173c3f902b20f0c1e8813521210b6e06c807b010a003472382e70a2a0b6a173c0d907f2391c0ac83c30876118c22d83d102420024189831f06a624c44734085810a38da03dce2f05ce01ec72441358982038a03dce4700f604d20e9c30f05d101ee06c82471c8e05dc175807b1c8e392c28a80ca80f739ec7328e851d0605b418784db01ce16840e9893d147601ec55742eb9c8e3934725816d1c8a063417440cf8406033a174c35711650b9e06c8e2f1c920fe40ac80910786080c1e880e3098242442e580cf03c503de18780f685cb059c15a429b8536079216dce5d1b9e082c0b5815f1add0b5608786a085a7061411242d18a32393a000c001099d037e00080de858b000427842bd8002126a15cc00108a50ad600086e8853f000414f42b1800211d2157c001087d0ab6000897e81e70004079419d8002067214bc00112010a5600082bc81cb0004072429380022662141c00111f509fe00088c884f7000445a409b8002026a13ac0010c4109a6000877e829700040a5425780020c72126c0011541092e0008626848b00045714243800226d211fc001159d08f600089e2845700045da422980022ada113c00115b508960008ad68443000412b421f800214e210bc00113bd07fe000889883f300044e941db8002152a0e9c001044107460008972839f000431241c58002188a0e0c001115906f6000885c835f000438f41a980021ef20d3c0010e2905d600087b882e7000427f416380021c5a001c00100050586000864e82870004314413f80021caa00ac3fd002902e672d8e7f0172373206cc0d91c7d04e61e48a44826b043408b412d9cb639844c48d66824b37346e889891ab504162ec8b4081b3394c0008e2f1c8e047c06c810502da09ec72e85150e3e25946b341058002) (ReplayFast.packedGroup 6 0xc9a05ac0b51a39035e016806c816b00b40368d2081371b6463c4065849e0c7a019c0b50052019400181cf0db600cc04d835902961d045e2811f07ae14641e183c901ae0c3c16f409b8052073c7ee816b0136264c15c80370a2a36840068d628137043c34a89cd02a207b46dd40338052073c7ee80b500ca00cc1ac811f0a2a05ac17d811b02ba079c10181e11ee100ce01481cf1fba05540bb806502d600cc04d814920ca080c7878b7f001a00a40e78fdd02d6074678e907f1bdd052608786951b2e42bc7b9409b805201b4792800d0236079c0f081e3040609441628df6806700a41858f1900520c2c0b580d307ee01b47c6809b001a389408a80bd120a41cc01940b5805200040fb81d1039e0af40a4816b0169074600081d083ef00a40e881cf021e3f7434a816b139a366c6d4800d1326357a0e8c0290287050c788415786b60b5a06bc029021e1a540e7864d037a1ac432c81eb139a027414981d901ae055c03041619ea20ae46c8414b8052073c7ee820d21020a4c0b68bea8293073c7ee814902da420415c8dae829336a41b38fa8828701b4799411987ae033e81d81b50971032e0b686950d4213aa05ac10b1f4a0ae46d5406d821e01b2032c00100ca350c0008f3107163d02036c6a10169019600080651a3a0004469844e80cb00a4000806d00ca0e2c0148f4b02da0cac15a406580521db435080b500ca3d2a036c0291e6a3ccc0368f11006e0ae457740b582da0c72036c029065e3cca032c515022d017e0b68f32802f41e40f1400184ce000400b8e9880770c3c02f40398332052a000c03916ea0d24000803913c211c45ba8149002e00ec65d8f41000a06146fa820b02d62aa201dc001002e00e44f08b7508e201340a48f128003099c00b8001007611fc724403b802e00e423889e116ea052419d8d1f19763d040c2803b073100e6000801704ce392200bc03908fe005a02fc16f03b5005e00b8e2f002e00e41a483370876393472880931ac900e603680650072017c4f0839506a63a7c74e80050a22088c6eb406d807232a401c806500be342c01189e106a60bec74d40658072008401c805f13c20d4c14f405f802e38bc01cc03900be001403289e106a60e540368cbf1982325c288822280db019402f8b75067600e40268395000a01b40c280b501960d8410589071b11032e6fd81d11bed02d678a81431e3101b678b8f4b06c237e2032c0390012017c1ca8cb71e520c1c793405f802e017c01c8d651c8605ac4f4820b000a371a02fc03900be005c0028dc707ba0c0c725405f80720024125404d88e22784132806c807b1d84067905a807300e402f806513c20d4c64280b5197a05b4187803d149a013441386d0816b32fc4f083530f6e08f41ed8cc101ba3312032c0171946017e01c805f00ca27841a980b500460f3c08c8d20816b075408786950681019600b8cff04ea1a547268bab02da392a02fc03900ca02b4811805e815b11c405a89e080bf27841a98471021e1edc34a83dd015a2dd419d805f064a0cf205ac05f019502b60658dee80cb005c67f802305c608a47254039802e019405a8039196e02940068c97197e02b4660403996ea0cec4f0847102c202941b8800d020e03f401c8d25060e348a01cc0230382192403b803882c313b40b08d1a816b328c67f8023016901960fb89e116ea11c419d8065019632d41928d1883ef092c0528017194633fc01181f68497005c72241f79c9e092c72540cb84ca032c26585d48197416c1328be501f502d672280a51c9e08f4726406580be0034787405f88e2416c13280b501f5005e1d8801700ca032c0008ca9004a043c0e7830d1d463a7414b805e81970ec406580168043002474a4017862e07dc000801706922ad419b83530876342c014821f0041005e18b80011a1600041a7836b039e005c02fce9b1d3e05bc0854017838240d41af82d503320c0400b805e86d700041868ea2862f0c5c0fb429f86ca3a6c685829f1d390c5e000836500020dac10583171a150dae00082dc86cb3a540528e9e869f00940148c8285bb3a5411bc00d1bad07de0008e99046e07dc00082dd06922ad4002833706a619b46eb4345853a40a436c83db0cb90b7611b81f7000232a474d8025061e28d4120c0051bad08de0fb80cb8012032a0fbc0011a160b7411b800104823aac7568349156a0cdc1a98eaf08763ffc1a78ffd1d663ac41eb807103ee24f421a82f484830b7411b80011d32000417b8e9b06922ad419b83531d3a10ec120834f14023a7c1538dd685bb0004685802900023a540528e9f047a3a7211bc2dd00023a4c11b80011a1508de11b833100023a6c1a28e9f1ae6120c37b8001061a3a8c1538ea113e6375a1a2c19906be1db43998a031d390c3624184d0846f08dc16ec0011d3108de06580011a160cc43b686a1014a000474d84371d3d032e0008e94815b05ac1b5408b8cca02b2000c00100ca000413380d306922ad416e807b866e0d1411b8109208a022a010c3010dee0c341c3401d800a37ba000c01d06ca000403d801d004232d465e816d133e33140658c8c86d7082c28880a081970ac465f83690a223302010c01d000201ec65e8cbf004233141b48cc10a22032a010c16d09a21a5c31a84ea803b0074010436783d6031610682928043099c13d869507323d0200ec367004a)) (q (ReplayFast.packedGroup 6 0x3a7c74d8ea30abe17d40ba872f0a860d7c0038d0a82bb11b408080b700160f141e384d3004e048c12f811106661314083410b82163a5a0acc3d106c5042e746810b0002051e75285131d39042e08581471d6a14dc1b24147828e042a03ec30f00f9055e0b9902907ba195411141479d363a340a1c30f02e6069c0d786d90e1618d403ec07d1499046e1af8222811335cc0448240820311b41e283c7084e0f4c09181008217042c74a40b78692069405b8ab48217042c746411382de032a085ce9b1d3e05bc18781db1d3904060e1833281f70c3c1a540f1861e0ee2071ce9d00063d6a06bc5151dd10036004800c818b043c34a8bae81770614746406580ca3a5a037c1011e71017e0118ca280730e1401b4033804600da006c0bb018a02ec06b8003007200cc02f800d1eda000c7dd8fb10a26045a006c003006600e4006806f01c5017e06b80030072003402f8e171c1a384c707816d0a2606bc4b28d5e80bf000c109826b00be028206bc0d7017702ec0e48481078d035e01c80d681c705ac0af8dae81af003c77140cb8332145c02e40c580723a5a05ac20b0529026628b8055844e06ba026c98d0eee0f1a019c2e707f200340ac83c308ba11941e8803301c60c4c18f824f0c1e0acc16485b28073013402a80031a1600e402a804d000608da01cc04d0632015401c8149008e045401581c1206a031404c80031d3d00e6015804d01320154001831900720fe40a3800d008e02d46ec8de3043e14641ad8199010e1cd422240b58632051c023802b000604540e09035018a02d475840c580560d6c5ec40b58632051c023800302ae3a7a01cc04d01320154001802b007202d46f28edd04523f8205ac0031d2600ac10680b48073013404c8055000600ac01c8213016b021c74f40399d6600e476e409980aa013404c80031a15026602a800d009a000c6eb809900060a443508ea320ce3a6a04cc3f900e1015604c8d0b009a026402a83190bc2045a057c31904d5019628d8ea480ab01540068cf51c56021202ac04d063201541fc8065070202bc05a82030b3616840428d2d1a6234bc68681a702da157c1c840b5809a021469680d51a1902be18c80650702013410580af009a06bc050863502d6419468840af841600ac14880870d420a4c1cb90651b71019602a831907f205641e182e708ba0f44178806480ab0134057820b00a902be18c826b010a02bc68c409985220262057c08d1a4e07b46854099863209ac0b940978a363c7a038c071078501b60ae857a809b003c630838b1dd1009e26e802680930f4404c4013848e004a01ec46d051500560788014806b0134056402788ba009c1e24033824211741e08027893e041a00ec0011d2d000e013801d000636240b589e9000a082c6fb40278006001401380351ab9009e0018027000a00740008032804f009c00e804903d600d40018001057200b4023907d07ae00146ff814709ae37c2013c003004e06ac01ac01d0002027c019801d13261a7c35886a10cca1b64105816d03fe1a640138001005a011c6c3846f20fa0f5c057811301f6094483d8c790411007601e8035003a01b40b68f1b11ee3602036cf15007b00740008035007a032c036864512a6361201ec03d004e0004798806d1e7d01561098f1c806b0314787800100060a5c0368160803b007401a803d00020524001804701ae05a201ec0010292011c799802d07163d2a01ac027016a37d2013c027006a00f404b81d7000605b40028d5d01ee07ac4e68dfb00aa042c3474097807a00d4013800303ae095a01ac097004e000c025800500120c8401a4097804e000c00280091c1227246cf403d804e000411a809f0065009e1108003000200f4025809717c63c54788816d00123c3c08d80270101046e1ee809f021e05e43db86a106ae065c0e8403d800200f408d802d03ed00f604b82210006012c0008f3317e2050c01e8047004a02040b0406d800201b4016824a852f000c0048f24844308d4110801c84af00146fb422184ae0004110824a84af02d46fb424b808e1d84152905a803b0074001423d9702011a11ac003000205a2110c02d065d0816225802d11cd07a64f7808c811702f4045405582d6110c02a89ba83af095c55641ab800a37d20cbc10b1e3105a60028df282c3002479040c58012000a05ac005000500ce7998d850d3237ca001c003016a0004690816d11a60ac4675400380060bdc05a8001006603140b4802b0ac20f5c0b080cf06a206641108f4c82d3000401980b50006031479d80011e6605a479c816d021607b4347815082d30bdc0d881551e663cdc0d5816d03320d7c0bb8a20818b092c01582910d421acc0624003847a02d4019802b05221acc00185b50036065c0f68d95044a0ad4102816902da2ffc0eb419788823d5a062c5b5041a03148408fd71faa07a40b4816d032e097400d8bff0d7608d213ac00308823c9a11ec0b500023c840008a170479092e1068f3302da27a46c242099b0e36440a38d8283b309dc0c386bf04b9075e0eb81d904120b9211ec00d137e37ca114c51906b6304205ac2291a3208a405a802b07163c5a114c001006607de01e804682bb1c340d3414b85b610ba0a4c46f04ca091c2e940b5800200cc023803d1e2101061ab8040806700040198d1d005a02d4188411f8b460bfa08dc16b021e) (ReplayFast.packedGroup 6 0x1de0058df480d7331c2898cbe809f05c4187801f803e013c526403f80d600fc03b8d26811f204c24e906e80ef234c049406f89ae3482035c1c700ee00e4037806b03da00ac06982f700f20a4411282b50526146c35983d9037208bc2b08b7307ae09dc14c907d01d101ae0e3807706b200ac0354077807e071c0058d851be62864799406f80de347c037871b00de071c01f81d71a3901be03b802f00de07b401c80d3011e00ac1488225056a0a4c04286b30372146c28a8b7305320762047c039001601bc01f81c705ee3cc46f9808f07ba3cec79a80a91e6e032479e82211b0901de03781c7007e00e406281ed01a60bdc03b802b0522089415a82930d6606e41178b73053209dc1ec80850a3603a660e838e80ef07b417b83d919723cc45f88f3d0046089415a829304fe06040c18167045e080c12a81650016064c6f98077147a18b41ae8355087a0f2a062c5b503da034c17b80c500560a4411282b505261acc3a281b9045e2dcc13b829907b2097435d8aa50d8903160f68cb900a23cd2037c1c7007e031479c802b06b23d147b2806f04e1031617b8f451e723d5c1488515080e052c7ae80c91ec501861eb80a8807f00e434581c7007200fc0308d270b7a024e0c78d2080c301847a081c7007200fc0308f45028a063c79f4061838e00e401f806101263d6c7a58d8b02e212fc0c785c108ad024e03081c7007200fc06283490126144c0c782211b11024e6c986ab012503160e381ed00a200fc6638221191901860e380391eae00fc7b28f4f1b1e144c168403f88e22dd41a3834900c2349c6918c85079e07b417e803f04a2174a030cb7506920cec4f0835300c207b40628cbf004601dc14982b50326080c070c16702c903165ba833b069201840f6823f018a084c06e8cc5011e002c64b40c5845232f2030ccc3047e3d5a028c02305a500e601c8e430072346401c8051038e3c441ac802900c102c6187827880a300e40288f130052071c4d281c701623c640248f1f05063c5a058c35f00c30bec78a4051838e00a43b687251e2a0c3c0b880c5055a00dc2868521065500e601c8cff0072014468e89311a4e071480584211a4101460e3803900c2349c0f680b10092348c0288d2480c3347c0308d26816334ac12c84bf1a4101860f68d23055e32141a483371a4210ec005830f130a33d2028c2291a4100e60e38039008e02c401481ed056a059c4d286b31b2a080c5b981cf0c9a01441ac81650016064c54680611bf203843d740b5801637ea028c69500a102c60148f3906b201ae17d8f4e80a310847994039807201ac0e38e5100a2012472a8e4d0a26063c725405185ee393c726818d077100e603581c704ce002c01481bd0ce6198c4d286b30d2a00e405881ed084201447a940b184ce37f47b28f5d032e03a40588f62807300a401c406b838e01ac724800b1b8e0f7402184d71c9501ae035802913de0ab479f406b805227bc1498225056a080c0bf8167016a0d24022816500d62ad205ac9ef016a12ac1e68f57030a330a109cf55047e330202cc0590155076e187817103b502c621d80b0838f2b140078f0f001e346c109800f038e08de7ed8235810a3c82114c315083d08860f583cd02f217643a2831b0c3a196c128843b0611071e00781c704421a2c7224221801e002c7958f231be23c944b48d82838f084c0078ad3005209fc7954033806632da0dac023030a0312067c51319c50326300800b019e24d4161906f038e06d461a404988d6012406442139526084c562421f80420d92109c213001e346c6c18f21005607ac1568f248427003c6c1800b04ce37c47918f2512d23caa107cf2701723c82106c7670b85044e1c28112841317cc2c6874902c507fe6f883bb1b0507e607d8f4c83ef257c7a141dd9c9e144472640b3861e05c405941c980423a7a089cc5d1ea902d66c581851919021e63781728043008400685370385008674c8537016a00840e481dd02263a346858e97005609f411e8086804314dc01041dd8a6e044c0008e8d039314dc0e4411383923a3475280211a16044c74d40b5804202d40798d0a816b070c05a800f1d2e000474641d1801a3a5209cc305027102d601081c91d2602747528e8d1a1602d416e41c9813a2b120e1c09d1d29008604e8020837f176449141ab87c202a2086c02b021a15820d2c037033b0d3c2028ca083332aec1414197841e27920adc02905f501de0118076827f00a407c40e984b203a209bc3e1037d03f61e28a95078d03e61af87b681ef0f74525409d9d3e027474b80f71d3501de03b81dd039d027674f8e9d02b635cc04e8ea10692144409f81f90e4203f407c8e9881fb1aac15f40f98e6e065c752409d9ae63a740ad8ea11952144409f81ef03f2094432c8721013a04dc74c409d879a0afc04e9015087603f407c8e2e826f07bc65481971d4a04dc2358e2f1bb60f120cbc1ef0bb209642bf8e2f079211b41e2415b82b63a4a0bcc3cd1539056e74f817905ee406c0ad4179863205a617b810a82bf3a94717827b050505761af908482b7056c0ae83451d31056e0af8ea3043a056c0f081e5000e058620e85cb0c060ce4603838882bf057401a81611d46057c76b80cd1da5058601a821d0de60a6c142843882bf3a6c0ae8e9f1d320f6c04d819c82bb05740af82671d49057e74e85b502b6)))) (q (q (ReplayFast.packedGroup 6 0x13401e8055008e00a47af82611e75013601e80550066013423683c71ebe01847ac404d806601341eb83c7087600f40068e53016e33140728d90809b015401e8f5f027e394a01ec05500660f8401e831906b21d0436b8663009a0f841f882e0809b00340d883e1013e00e40a48263009a011c521811513ca283450482030b0a07846128a0a807b013c028803d00aa0f8479b8f3d1b0a0d7c25981370dae3fc43318057017a02aa027c051007a015401c80330292011c01483e101b100f602a809f00660034133803d07c2013c0938f54809f3f4402782271d0d014602a805103563cda028c05507c2027c019826700ee01440148023001a02dc0548ca680ef003401e405180aa00e4019800d016e0f84028819901523a22028c3e100a2033c17c4051867e014202fc21d03ca11f4379868b0436416202ac05f006600e418c8055001a3f6c0068319046901b626188fe80bf00cc006805f0d163c8202fc039006601540068e45005200347978fe7006d01560a48267008e00a402a800d04e900f623680fd04de0ccc166803c80ab00341338f20809f1b6c2594033809e00cc01c805500be347c17780e91e7d017e62b800b1bea3d1c79f807f1e890156027803300be3cc47a18f4100aa3cfa02fc04f1a3e00cc027805f007201dc049821d0de60a6c0f385a11aae3d047a2837300d9024e7a18f4703563d0203fc3e1023d017e68f81f7007200d402f803680ab0c3c0b882e8809f00cc01c805500fe024c0058c57009e347467a8d2b1a420c3c2248984809f00e462b826b001602146f98f3307ba013c07d40938066015403f809311a6033469440938066015403f80ad01263cec0928f50816738ac6f940ad801602b401583590a2a037a056cf3b1e6602cc79c407f807202b4005821d03c2079c03f8d2119ea0f7426b407f807208740f081e718ae002c03f800b02ae37dc081841e80ff01fc07740ad815a34a469080b31a4d02b60618039035e05cc36c899b018202b40338353210a08447a8406786720cd40ef834300cd03c66c585131b25030e01c80c300fe002c077ce010a2637e203fc3dd00fe008c4a6806a818700d400580c10052266c03f87271bfe37dc0588dfc8183394c72580b31ca1015601980550186030407780390016349468e8cf506ae08147d68047027634aa077c0c3018203ba061c0f10072002c67a83dd01860bb469040f18072030c077c00b01de37e46fb80f11bf503be1ee80ef0236013c7a640ef81f207e2061c21d05ee07840f28161022501560198055018634a47af80f31e7503662b080f91e6d030e06180c11a4a036468e40cd819a3482061c0c107b6030a06fc8a91bf1030e17081730db20432049c3db05c210341878f3280ab00cc02a8d29012600dc0278f5081273d642888f5e80ab015401986cd0016055c0668cf880ab00cc02a811302e61b64066809280ab00e400580c307b601540548df8818700d403d81dd02ad01ee4cd84d080ab38a40598e24806700cc0078d1a8067003c791800f00f601540198039043a002c0f081e503ce3cbc1288f251be23c9c20f8413036a1a547228cb705223c841a4868d066e03bc0844033801e015400582371e5e37c47f38f2d07be06a401990210692265203dc07b001e015401c8f231f660a8c8058f25043a030a03dc00f00aa3cb47978fb302c61cb401b8f2909ca3c9479385f50a86016c06f405580aa003c107405580720154052800b18ae3c947968f2303fe3caa01fc03f006d015603d8039006a003c02a8e4480f701ec0078f2680f7003c4aa403980f600e4749411186ee2b0a03dc03900f6342a047c601011e0f12064ce9700563a5c75282331d3102fe04b8e9680f702fc064807b0072071c03280c51d2d02fe03d81c70072027417b811106921a3455a8337055602fa088c1c70072027403d811102b611b45758b27180e0ddc091834717720482088c07b038e00e404e815b08da2bac5938377007a0d1c0838133058e04420adc0c9038e00e40ce8abb028e0a72064c07b038e00e404e804901733a5c06280978a2a3a7203dc09700f602e406481c700723b046a580788193071c01c8ab506a60bbc1088ece817301ec04b81c7007202e40058e9700560d6414482fb1bce0f7411c8ed68173071c01c8ab506a63a9474e8e9b0a26084203dc0970072071c03d80b91d820d6401582fb1d9d02e60e3803906922ad45ba83531d9e056c71b407b812e01ec0e3803902ca027417b80c91d9602e40ae416587b604c62b08e9680f7071c01c809d06921a345ba807a812f071c0988039012d05760e38039013a0bdc0648ed8812f00ac0e086e306b232a417d80971da904c60988039203e00e474c81c715761d1401c8d731d4a3a840bc8e9c8263071c01c81311d8232ac01181bd204235dc76489f300163772098c1310072407a098c0391d32071c01c8d7302ba02747178ea102620374751415d9d4207bc25641458a2a0312086cf371e76057479840d38052390a04bc3590651017e0148e48807f0cc402f4039807e00e468c407f87ba01fa01cc039021a00fc0e3809700f100e608680d30072071c251907c821b00fc01c80d30d163c42069c03f1e2600fc0e380d30f2d03a6027803681a73c541ee830f09ae0bfc36985751e3503161ac810c809f05cc36c8645009d024e7a8815d1e99) (q (ReplayFast.packedGroup 6 0x17600581ae8047344c011800e80ab002c0f4405380160282020c00b00b9004e0058012807b002c01e40378016058a01ac3cd00c500a680580278016069a00bc00b02e5005600580171a2600746908ceb002a349a012c0030039003e01b800b8016009c4ad800f004e01ac0058025000201c2013c06b0016009400080a500723b82012c06b02260294034400b801601540358113007201ec0788027004a26c40a3816f0d160bbc0298457215e10ec34a8129003e16f2013c03900f60184089400b80d60004013802900163b9a014c027001601ac0008ee90a223bac01a8ee5004e3bb40378171014e3bbc1b482a701ba344c76f8e3f005206da01ac26700d5009e0358267004e01ac000803900de3ba47738de91dca3b7c18783dd130a074c26b843b017607b419b83491965009e0358035000200e47748ee71bd238fc288830f1dd601d40138ee5146a261422a8322804f009c235804080d701ac043800711a501ae0358076810f012c00b406b84d6000c05f4025805200942de84a900d502160ac83c280ff07d46bf407b9de2144c774407781ae3b8a03ac605040d01c677585111dd101be01c8e8c80db01b400e8d731d4208ac105824080db02bc001809680a33ba47758d7903d608a4773403180563b8a00ac16d05d5004e08b80131d363a54044801c802705540858e99063200540aa81771d3605bc6eb801d00a200c46b98e9d1d4a3a8400980bd037d019e0b684e701a901960c4828d050e078a031c1f500bd014600181c3011e01c41de8050803f0c3c36c8645003d018624181cf0db61c9c7ee807c80bf1764289822d034d01662248ad080af360c0528d8c80ab3d2c2898f5280a73d942898f5680a30fa40a0836f03f6047417a404f869a036a026c00d0321010600680fc8073001c00b401d9a16005c7468039003a025c042403980720194020803680930d2455a8139066d00e610f80171d1a005c01c800102d202fc042404180563a5a01cc2f7002e00e40208e9706b200ac1448ea4807300e474c40418632042a01cc03903a100fe01f805309de0d0c097403f87a20bcc097403981720c6400680170215009e235808e802f00cc6858033001e070c01c8027002e003c005803318ae051c74c8e951bae055c0644027806600340e1800d006600e4020803f1d2a002c7518dd7009a01240a38026809b3a8c1f08130808300340a4868b028e3a5474b835904223a6a01ec29d07c2026a013c1730db20a041a98066802f005c0198d0a802f00cc74c801700663a8a00bc00f006600e40138017007a0104032814b1d2d01060198e94807b003c01380330072005c0a38033068a3a5200bc0350ee6416c13280bf179a005a013c033033e0104007809f081600cc20b803d00720134023844d05820454507812b05920b2c10c8026809b010401e8033028e06941a48ab5207e044419b4041801e027c20580390066027c537804d0082011c05f80f7081a0c3c7614041807200cc04f8a6f009a105c0208344809b105c7198eb91d7a04540e585a3040628440f082490b5d0106717811500820d2455a903f066e28141a984a50876284c50085231d75010608a818b13b201ec27640178406082400b403d839200ce01c8033007a087437981e70032003402683d700de346a01fcc57043a079423e826d05920b2c0d1812c807b00f400c871a807b00cc00c803d003234a4693807f1a4100f60068d1a804f068c0be4019807200cc013821d03ca00f4128801900be315c379805504d610742f98041007e0f5c026c273078501061358f3d1e6a3ce42ec820d081d00fe1ac802b00721bcc23e800b0e821d6436a843b206a0f1c1e284b5020e08ec10087b305b201b40c4819300ea13f201ec03900660064013805f043a079437981e718ae11f41368047034600a40d64027807200cc0058055004e0524345803d016603146f9403d8072009c019868b0292015401e803f07ae0f841e183c71e763d9c21d802b06b20cb436f870d07923d647b181051b2100fe01e802700661a2c02a82e11e76058c0b98fe90cc20a046c28abb017a016201ec039004e00cc345814904d5009e013800b007a371c01480ef006d009e01e8055004e011c13582f8804f00f402a80390066009c1eb83e107860f1c7298f67079210ec1138269134a1d1c12881e303ce3d8c2bf85bb02e5009e02a8039007a009c72989b1053a1b641408353156a00fa013c029004d00f6019800b00aa099c023803d1be6002c0a28df8807b00a4133803d07ae0f841e38f3b08760d6447385151eb100f62b082671e763ce408f8f328033002c00c8dfb003201540198039007a052402686c7009e0f5c1e3843b1be600ac020404d88da0f1c0058dfb07ae1e1436c8086807b00cc02a8019007a0134023404f85b61e12026c0b50052002c1308df2807b00640058dfb003200cc00582671b8e02647004027848a080c0f081e5050a079c13682b50552038200cc03d003200e401986f3043a052414d824908fa080200cc033001a009c0d88039007a1bcc0f3821d013e01541fb8047012200a408a83d7122603e479b8359121a018c00c82b4804f00e4019803d013e0134379800d08da009c25a8107016e0a3a026c6f3043a099c14d824903ca11f409a826c807b015401c8033007a013402781491e760e04062404f8066) (ReplayFast.packedGroup 5 0x3b8a00cc00d00723b8401c80131dce3bbc77680270e1602c2009c01d0003000400c8013195200a4133810102bd00a600080131952029474b40138026010c049806080333a740098001197e3d5c0b580188027000401c8e8d001727ac0058eec8003004c01c800100863b7a000c013000a00040144013800a00b40098039001a3bbc7708de9007a3b9a016c013004a024c7518d731bae022c0434025801a019c74a4013800e00fc0038039000a004c7718eed004a00c4270823107ea181c02383c3010a165c01683c91de216847468039021e1d142bc857d0bb201fa018c04500620132022c3e901e900c6003836f0106013c1a6804500ca06840e6807301fe03ac2ac80ed04a5004e0008013005301847494025800200e476f401181a63462005c02915fa35e2003c00d000e3c9c7948f251e5600e477082171d2a360c8058988800f0274003803900223bb40b68f5d1eae157c0448d270086002c78d401180be00440128d131dd2157c02580311de2176401383b90e521c34283814d00d100c61338ee300620982025c0ad1af100960b68051004a34ac02580e306be0aea028c0cb00a1017e775816d015a363200cc0ad004e05ec6c54011800a0004013900b0022076c774401182da026c0a8820321520182003c011013a010c78a800701263b9a008cf4d1d3634847a78f4b00323b9c0128d891ea607d402f8011015100ce0198d12802700340094067801a01566c180551e5501866c08f1b00ab05ac0564051815a33aa021c005000100461eb813c800300e40578011041600040e8800d00e10006008806d015e082c000846d00aa019a000c0010416010c7b280611d49010e000820b00860142033c01d02520272028c0511d49010e03d804280a301ec71740118022019c7464011801a0044746806d09520142036c06d001a3b840068e95202602ba038c0a71b0501b605781d500e201b47768d7912c23b9a036c20b03aa026403640af816602bc01c8de8815f02bc00e40b3800e37a46eb80af812a3572038c06d1d19002e02e86970015012e01284988033012c00c4043808601c203dc25900f502b645b802681570b3c013406d9d2e01b474940a783d601c2033c9eb005240ac0a940238012008a005c00b00cd029600582b68147002c0a140498016012203cc00b00f1028600580c4813f002c0ab409b8016035204ac00b0129026600580d0812f002c05140938016045a048c00b0561023e00582a2811b002c1114089801606ea043c00b053901ee005824c80ef002c7fa40758016090a038c00b011901ae005817480d3002c2984063801606bc34b89ed03ea35e2030c00b03f9))) (q (q (ReplayFast.packedGroup 4 0x6cc02982a1005e006c55586330d4a1aa40c3803b0335001600c800d0072002c01780030036364c5a98d8902da008c675800501023572011c0371fd2017431a808f0e16032c03e8d8c803300e4005800305ee002400c8d931b1233ac0b680170196015c1488d848033002401c800b003234840b680ad1a4d00660078039001600ac0b580ad00923ce200ac0390126002a009c0390016323404b8d8a802300e40058cb5012e3c5a005cee900023b94008800d00263bac0058ee306ae00540468de8802b002c7718011001a01e400a400b80023b940058eed002e40a4063843b15a235e200ac0050065004e0008011001a3b940098015013e37a200ac011001a01747768005002a38fc031800100263bb4772847f1af200d477840159336344a009c011001a005c36c8ee300263bc400a8de9000a0004771800d1dca344c073874102323bba00ac0011dca005c8148eed13e635e2009c0011dca005c8148eed00b235e2008c011004632ba008c0010012344c772801700920a44771400d80723b8402a8e94800f361c000c00d000e00540008011001d001e003809300250056007800d000e004c04980150d160df2006c015000e0034009816b001e005c04a801f1b1100560008014801b0094003c039001a3b8401c80070032000468980a1007e) (ReplayFast.packedGroup 2 0xe40058003003600640068005004600940138f53002e007c0074027812200e4005806b006e0104029800f015601d43b28fe90542065402d81f303e2023484282150d721adc35e86c504b601da012c03902d6002a011c039001605ac002808f015a02ac805870b03e607c40a78f4f0072002c00c800d0082)) (q (ReplayFast.packedGroup 1 0x740018e9f0012028c006400580023a6a001c021000300540018039001600040b580910021000e0098001800200e40058003000e05ac0568f448007) (ReplayFast.packedGroup 0 0x2800100de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24276 : (runProg 6 (evenMask 217) (s24276,get4 s24276 0) p24276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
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
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h50 h51 h57 h67 h74 h85 h98 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have good : Claims4 f s24276 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4307,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),Z5267,(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨Z2233,(R (R (R Z6472 u21 21) u85 85) u116 116),Z2233,Z2233⟩,⟨Z3248,(R (R Z7342 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z377,Z4736,Z377,Z377⟩,⟨(R u32 Z1534 32),Z5483,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),Z6712,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3460,(R Z7478 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z692,Z4912,Z692,Z692⟩,⟨(R (R Z1791 u3 3) u51 51),Z6030,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2645,Z7073,Z2645,Z2645⟩,⟨Z3735,Z7608,Z3735,Z3735⟩⟩,⟨⟨Z1107,Z5107,Z1107,Z1107⟩,⟨Z2024,Z6288,Z2024,Z2024⟩,⟨Z2999,(R (R (R Z7227 u21 21) u74 74) u85 85),Z2999,Z2999⟩,⟨Z3975,Z7775,Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z4371,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨Z1406,Z5332,Z1406,Z1406⟩,⟨(R u48 Z2259 48),Z6498,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7381,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z518,Z4763,Z518,Z518⟩,⟨(R u32 Z1577 32),Z5563,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),(R Z6932 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3505,(R (R (R (R Z7509 u21 21) u82 82) u85 85) u122 122),Z3505,Z3505⟩⟩,⟨⟨Z741,Z4948,Z741,Z741⟩,⟨Z1887,Z6120,Z1887,Z1887⟩,⟨Z2738,(R (R (R Z7112 u21 21) u85 85) u116 116),Z2738,Z2738⟩,⟨Z3793,(R (R Z7652 u21 21) u85 85),Z3793,Z3793⟩⟩,⟨⟨Z1184,Z5147,Z1184,Z1184⟩,⟨(R u112 Z2064 112),Z6334,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3052,(R (R Z7260 u74 74) u118 118),Z3052,Z3052⟩,⟨Z4053,Z7802,Z4053,Z4053⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4519,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1445 96),Z5393,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2306,Z6586,Z2306,Z2306⟩,⟨Z3352,Z7421,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z573 4),Z4801,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u32 Z1631 32),Z5697,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2430 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3596,(R Z7539 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5015,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1950 u34 34),Z6168,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2807,(R Z7146 u116 116),Z2807,Z2807⟩,⟨Z3842,(R (R (R Z7668 u21 21) u85 85) u118 118),Z3842,Z3842⟩⟩,⟨⟨(R u96 Z1229 96),Z5186,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6394 u82 82),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3125,(R (R (R Z7284 u74 74) u118 118) u122 122),Z3125,Z3125⟩,⟨Z4119,(R Z7821 u116 116),Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4663,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1499,Z5437,Z1499,Z1499⟩,⟨Z2332,Z6652,Z2332,Z2332⟩,⟨Z3424,(R Z7441 u122 122),Z3424,Z3424⟩⟩,⟨⟨Z634,Z4848,Z634,Z634⟩,⟨(R u96 Z1656 96),Z5765,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),Z7021,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3663,(R (R Z7569 u21 21) u85 85),Z3663,Z3663⟩⟩,⟨⟨Z967,Z5069,Z967,Z967⟩,⟨Z1998,(R (R Z6212 u74 74) u116 116),Z1998,Z1998⟩,⟨Z2864,(R Z7181 u74 74),Z2864,Z2864⟩,⟨Z3866,(R (R Z7684 u21 21) u85 85),Z3866,Z3866⟩⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5230,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2209,(R (R Z6450 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3180,(R (R Z7315 u82 82) u118 118),Z3180,Z3180⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4323,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1371,Z5286,Z1371,Z1371⟩,⟨Z2238,(R (R Z6478 u21 21) u85 85),Z2238,Z2238⟩,⟨Z3258,(R Z7364 u116 116),Z3258,Z3258⟩⟩,⟨⟨Z403,Z4746,Z403,Z403⟩,⟨(R u96 Z1548 96),Z5499,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),Z6893,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3465,Z7485,Z3465,Z3465⟩⟩,⟨⟨Z706,Z4924,Z706,Z706⟩,⟨(R u67 Z1809 67),(R (R Z6054 u21 21) u85 85),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7080,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3759,(R Z7612 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5122,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2028,Z6298,Z2028,Z2028⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3987,Z7781,Z3987,Z3987⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4399,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1410,Z5345,Z1410,Z1410⟩,⟨(R u112 Z2273 112),(R Z6514 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,(R Z7392 u122 122),Z3321,Z3321⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4769,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),Z5585,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3540,(R Z7514 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z749,Z4959,Z749,Z749⟩,⟨Z1894,Z6126,Z1894,Z1894⟩,⟨Z2749,(R (R Z7116 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3810,(R (R Z7656 u21 21) u85 85),Z3810,Z3810⟩⟩,⟨⟨(R Z1196 u85 85),Z5158,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2071 112),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3077,(R (R Z7266 u74 74) u116 116),Z3077,Z3077⟩,⟨Z4063,(R Z7806 u116 116),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4547,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1452 96),Z5413,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2312,Z6602,Z2312,Z2312⟩,⟨Z3375,(R (R Z7427 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4805,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1644 96),Z5707,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z7001,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3617,(R (R Z7543 u82 82) u122 122),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5057,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1957 98),(R (R Z6180 u74 74) u82 82),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2813 u51 51),Z7150,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3852,(R (R Z7672 u21 21) u85 85),Z3852,Z3852⟩⟩,⟨⟨(R u96 Z1238 96),Z5197,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R (R Z6402 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3141,Z7298,Z3141,Z3141⟩,⟨Z4147,(R Z7826 u118 118),Z4147,Z4147⟩⟩⟩,⟨⟨⟨Z335,Z4685,Z335,Z335⟩,⟨(R Z1514 u85 85),Z5441,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2336,(R (R Z6662 u116 116) u122 122),Z2336,Z2336⟩,⟨Z3434,(R Z7458 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R Z644 u9 9),Z4862,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5792,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2478 112),(R Z7040 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3680,(R (R (R Z7573 u21 21) u85 85) u118 118),Z3680,Z3680⟩⟩,⟨⟨Z990,Z5075,Z990,Z990⟩,⟨Z2006,(R Z6230 u74 74),Z2006,Z2006⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7193 u74 74),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩,⟨Z3874,(R Z7702 u122 122),Z3874,Z3874⟩⟩,⟨⟨Z1312,Z5241,Z1312,Z1312⟩,⟨Z2218,(R (R Z6458 u21 21) u85 85),Z2218,Z2218⟩,⟨Z3194,(R (R Z7320 u21 21) u85 85),Z3194,Z3194⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z4339,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1377,Z5300,Z1377,Z1377⟩,⟨Z2242,(R (R (R Z6484 u21 21) u85 85) u122 122),Z2242,Z2242⟩,⟨Z3262,Z7373,Z3262,Z3262⟩⟩,⟨⟨Z472,Z4754,Z472,Z472⟩,⟨(R u96 Z1558 96),Z5534,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),(R Z6910 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3491,(R Z7493 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R Z723 u74 74),Z4931,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1839 u34 34),Z6094,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u49 Z2682 49),(R (R Z7089 u82 82) u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3763,(R (R Z7635 u21 21) u85 85),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5133,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u48 Z2035 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3032,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3032,Z3032⟩,⟨Z3999,(R Z7786 u116 116),Z3999,Z3999⟩⟩⟩,⟨⟨⟨Z261,Z4427,Z261,Z261⟩,⟨(R u32 Z1419 32),Z5362,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),Z6526,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,(R Z7400 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z545,Z4778,Z545,Z545⟩,⟨(R u96 Z1604 96),Z5636,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),Z6963,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3559,(R Z7518 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z774,Z4979,Z774,Z774⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6146 u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R Z2756 u50 50),Z7124,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3823,(R (R Z7660 u21 21) u85 85),Z3823,Z3823⟩⟩,⟨⟨(R Z1200 u85 85),Z5173,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2083,(R Z6366 u82 82),Z2083,Z2083⟩,⟨(R Z3101 u122 122),(R (R Z7272 u74 74) u116 116),(R Z3101 u122 122),(R Z3101 u122 122)⟩,⟨Z4083,(R Z7810 u118 118),Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z308,Z4583,Z308,Z308⟩,⟨Z1466,Z5418,Z1466,Z1466⟩,⟨Z2316,(R Z6612 u118 118),Z2316,Z2316⟩,⟨Z3395,(R (R (R Z7431 u21 21) u85 85) u122 122),Z3395,Z3395⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4810,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1648 96),Z5738,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z7009,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3642,(R Z7548 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5061,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1974 u118 118),(R (R (R Z6186 u21 21) u74 74) u85 85),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2833,Z7154,Z2833,Z2833⟩,⟨Z3857,(R (R (R Z7676 u21 21) u85 85) u116 116),Z3857,Z3857⟩⟩,⟨⟨(R u96 Z1245 96),Z5209,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2164 98),Z6418,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3155 u117 117),(R Z7304 u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩,⟨Z4175,(R Z7845 u118 118),Z4175,Z4175⟩⟩⟩,⟨⟨⟨Z346,Z4715,Z346,Z346⟩,⟨(R Z1518 u85 85),Z5460,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2341,(R (R Z6678 u118 118) u122 122),Z2341,Z2341⟩,⟨Z3445,Z7466,Z3445,Z3445⟩⟩,⟨⟨Z660,Z4875,Z660,Z660⟩,⟨(R u114 (R u98 Z1752 98) 114),Z5815,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u112 Z2482 112),(R (R Z7050 u74 74) u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3701,(R (R Z7577 u21 21) u85 85),Z3701,Z3701⟩⟩,⟨⟨(R u4 Z1005 4),Z5089,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z2014,(R (R Z6248 u21 21) u85 85),Z2014,Z2014⟩,⟨Z2958,(R (R Z7199 u74 74) u122 122),Z2958,Z2958⟩,⟨Z3880,(R (R Z7718 u116 116) u118 118),Z3880,Z3880⟩⟩,⟨⟨Z1321,Z5257,Z1321,Z1321⟩,⟨Z2225,(R (R Z6463 u21 21) u85 85),Z2225,Z2225⟩,⟨(R (R Z3210 u118 118) u122 122),(R (R Z7334 u21 21) u85 85),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩,Z4259⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z4355,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1397,Z5305,Z1397,Z1397⟩,⟨(R u48 Z2249 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7377 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4758,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),Z5541,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z6921,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3498,(R (R (R Z7505 u21 21) u82 82) u85 85),Z3498,Z3498⟩⟩,⟨⟨Z737,Z4939,Z737,Z737⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨(R u49 Z2693 49),(R (R Z7107 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3769,(R (R Z7639 u21 21) u85 85),Z3769,Z3769⟩⟩,⟨⟨Z1167,Z5143,Z1167,Z1167⟩,⟨(R u48 Z2047 48),Z6318,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7243 u74 74) u118 118),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z4023,(R Z7797 u116 116),Z4023,Z4023⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4499,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1430 32),Z5378,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),Z6572,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3335,(R (R Z7405 u82 82) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u67 Z558 67),Z4790,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1608 96),Z5659,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3574,(R (R Z7533 u82 82) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4988,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6158 u122 122),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2789,Z7141,Z2789,Z2789⟩,⟨Z3829,(R (R (R Z7664 u21 21) u85 85) u122 122),Z3829,Z3829⟩⟩,⟨⟨(R u32 Z1212 32),Z5182,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6380 u82 82) u116 116),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3109,(R (R Z7279 u74 74) u116 116),Z3109,Z3109⟩,⟨Z4105,(R Z7816 u122 122),Z4105,Z4105⟩⟩⟩,⟨⟨⟨Z315,Z4639,Z315,Z315⟩,⟨Z1485,Z5433,Z1485,Z1485⟩,⟨Z2326,Z6622,Z2326,Z2326⟩,⟨Z3417,Z7437,Z3417,Z3417⟩⟩,⟨⟨Z622,Z4817,Z622,Z622⟩,⟨(R u96 Z1652 96),Z5746,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),Z7014,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3649,(R (R Z7559 u82 82) u118 118),Z3649,Z3649⟩⟩,⟨⟨(R Z958 u51 51),Z5065,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1990,(R Z6198 u74 74),Z1990,Z1990⟩,⟨(R Z2838 u115 115),(R Z7170 u122 122),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3861,(R (R (R Z7680 u21 21) u85 85) u118 118),Z3861,Z3861⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5216,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2192,Z6444,Z2192,Z2192⟩,⟨Z3163,(R Z7309 u82 82),Z3163,Z3163⟩,Z4191⟩⟩,⟨⟨⟨Z356,Z4731,Z356,Z356⟩,⟨(R u32 Z1522 32),Z5469,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2345,Z6696,Z2345,Z2345⟩,⟨Z3454,Z7472,Z3454,Z3454⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4905,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1770,Z5836,Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R Z7062 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3710,Z7597,Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5095,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z2018,(R Z6274 u118 118),Z2018,Z2018⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3884,(R Z7770 u116 116),Z3884,Z3884⟩⟩,⟨⟨(R (R Z1355 u82 82) u122 122),Z5263,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2229,(R (R Z6468 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3232,(R (R (R Z7338 u21 21) u85 85) u118 118),Z3232,Z3232⟩,Z4283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4311,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1360,Z5269,Z1360,Z1360⟩,⟨Z2235,(R (R (R Z6473 u21 21) u85 85) u118 118),Z2235,Z2235⟩,⟨Z3249,Z7345,Z3249,Z3249⟩⟩,⟨⟨Z383,Z4737,Z383,Z383⟩,⟨(R u32 Z1535 32),Z5484,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),(R Z6887 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3462,(R Z7479 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z694,Z4916,Z694,Z694⟩,⟨Z1796,(R Z6035 u74 74),Z1796,Z1796⟩,⟨Z2646,Z7074,Z2646,Z2646⟩,⟨Z3739,(R Z7609 u122 122),Z3739,Z3739⟩⟩,⟨⟨Z1112,Z5110,Z1112,Z1112⟩,⟨Z2025,Z6290,Z2025,Z2025⟩,⟨Z3005,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3005,Z3005⟩,⟨Z3979,(R Z7776 u116 116),Z3979,Z3979⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4375,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1407,Z5336,Z1407,Z1407⟩,⟨(R u48 Z2260 48),Z6502,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3317,Z7382,Z3317,Z3317⟩⟩,⟨⟨Z519,Z4765,Z519,Z519⟩,⟨(R u32 Z1578 32),Z5564,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3506,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z742,Z4950,Z742,Z742⟩,⟨Z1891,(R (R Z6121 u21 21) u85 85),Z1891,Z1891⟩,⟨Z2742,(R (R (R Z7113 u21 21) u85 85) u118 118),Z2742,Z2742⟩,⟨Z3794,(R (R Z7653 u21 21) u85 85),Z3794,Z3794⟩⟩,⟨⟨Z1192,Z5148,Z1192,Z1192⟩,⟨(R u112 Z2065 112),Z6342,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3054,(R Z7261 u74 74),Z3054,Z3054⟩,⟨Z4055,(R (R Z7803 u116 116) u118 118),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4539,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1446 96),Z5394,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2307,(R Z6590 u122 122),Z2307,Z2307⟩,⟨Z3355,(R (R Z7423 u21 21) u85 85),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z574 4),Z4802,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u32 Z1636 32),Z5702,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z6979 u21 21) u85 85) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3613,(R (R Z7540 u82 82) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5029,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1951 98),(R Z6174 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2808 u51 51),(R Z7147 u118 118),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3847,(R (R Z7669 u21 21) u85 85),Z3847,Z3847⟩⟩,⟨⟨(R u96 Z1232 96),Z5193,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6398 u82 82),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z3127 u57 57),(R (R Z7285 u74 74) u118 118),(R Z3127 u57 57),(R Z3127 u57 57)⟩,⟨Z4123,(R Z7822 u116 116),Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4667,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1505,Z5438,Z1505,Z1505⟩,⟨Z2333,(R (R Z6654 u116 116) u118 118),Z2333,Z2333⟩,⟨Z3427,Z7454,Z3427,Z3427⟩⟩,⟨⟨(R Z639 u9 9),Z4854,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1657 96),Z5767,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),Z7033,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3665,(R (R Z7570 u21 21) u85 85),Z3665,Z3665⟩⟩,⟨⟨(R u67 Z979 67),Z5070,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1999,(R (R Z6214 u74 74) u118 118),Z1999,Z1999⟩,⟨Z2865,(R (R Z7183 u74 74) u118 118),Z2865,Z2865⟩,⟨Z3868,(R (R (R Z7685 u21 21) u85 85) u122 122),Z3868,Z3868⟩⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5235,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2212,(R (R Z6451 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3181,(R Z7316 u82 82),Z3181,Z3181⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4327,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1374,Z5289,Z1374,Z1374⟩,⟨Z2239,(R (R Z6480 u21 21) u85 85),Z2239,Z2239⟩,⟨Z3259,Z7370,Z3259,Z3259⟩⟩,⟨⟨(R Z404 u68 68),Z4751,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1549 96),Z5506,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R Z6902 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3467,(R Z7486 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R Z719 u74 74),Z4926,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6066,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7083 u21 21) u82 82) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3760,(R Z7613 u118 118),Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5124,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2029,Z6300,Z2029,Z2029⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3991,(R (R Z7782 u116 116) u118 118),Z3991,Z3991⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4407,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1411,Z5348,Z1411,Z1411⟩,⟨(R u112 Z2274 112),Z6518,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,Z7394,Z3322,Z3322⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4773,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),Z5592,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R Z6951 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3542,(R Z7515 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z771,Z4961,Z771,Z771⟩,⟨Z1896,Z6134,Z1896,Z1896⟩,⟨Z2750,(R (R Z7117 u21 21) u85 85),Z2750,Z2750⟩,⟨Z3813,(R (R (R Z7657 u21 21) u85 85) u122 122),Z3813,Z3813⟩⟩,⟨⟨(R Z1197 u85 85),Z5160,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2073 112),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3078,(R Z7268 u74 74),Z3078,Z3078⟩,⟨Z4067,(R Z7807 u116 116),Z4067,Z4067⟩⟩⟩,⟨⟨⟨Z300,Z4563,Z300,Z300⟩,⟨(R u96 Z1456 96),Z5414,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2313,Z6604,Z2313,Z2313⟩,⟨Z3378,(R (R (R Z7428 u21 21) u85 85) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4807,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1645 96),Z5720,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z7002,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3618,(R Z7544 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5058,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1959,(R Z6182 u74 74),Z1959,Z1959⟩,⟨Z2821,Z7151,Z2821,Z2821⟩,⟨Z3854,(R (R (R (R Z7673 u21 21) u85 85) u116 116) u118 118),Z3854,Z3854⟩⟩,⟨⟨(R u96 Z1241 96),Z5202,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2139,(R (R Z6404 u21 21) u85 85),Z2139,Z2139⟩,⟨Z3147,Z7300,Z3147,Z3147⟩,⟨Z4151,(R Z7827 u122 122),Z4151,Z4151⟩⟩⟩,⟨⟨⟨Z336,Z4709,Z336,Z336⟩,⟨Z1515,Z5442,Z1515,Z1515⟩,⟨Z2338,(R (R Z6664 u116 116) u122 122),Z2338,Z2338⟩,⟨Z3437,Z7460,Z3437,Z3437⟩⟩,⟨⟨Z647,Z4868,Z647,Z647⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5794,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2479 112),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3684,(R (R Z7574 u21 21) u85 85),Z3684,Z3684⟩⟩,⟨⟨(R u4 Z992 4),Z5076,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z2007,Z6244,Z2007,Z2007⟩,⟨(R (R Z2888 u116 116) u118 118),(R Z7194 u74 74),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩,⟨Z3875,Z7708,Z3875,Z3875⟩⟩,⟨⟨Z1315,Z5242,Z1315,Z1315⟩,⟨Z2219,(R (R Z6460 u21 21) u85 85),Z2219,Z2219⟩,⟨(R (R Z3205 u118 118) u122 122),Z7324,(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z4345,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1380,Z5301,Z1380,Z1380⟩,⟨(R u48 Z2243 48),(R (R Z6485 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7374 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z475,Z4755,Z475,Z475⟩,⟨(R u96 Z1559 96),Z5537,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),(R Z6916 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3493,(R (R (R Z7501 u21 21) u82 82) u85 85),Z3493,Z3493⟩⟩,⟨⟨Z724,Z4932,Z724,Z724⟩,⟨(R u98 Z1845 98),Z6098,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2686 49),(R (R Z7095 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3764,(R (R Z7636 u21 21) u85 85),Z3764,Z3764⟩⟩,⟨⟨Z1148,Z5138,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z6306,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3035,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3035,Z3035⟩,⟨Z4007,(R Z7787 u118 118),Z4007,Z4007⟩⟩⟩,⟨⟨⟨Z262,Z4455,Z262,Z262⟩,⟨(R u32 Z1420 32),Z5368,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),Z6528,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,(R Z7402 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z548,Z4779,Z548,Z548⟩,⟨(R u96 Z1605 96),Z5647,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R Z6968 u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3560,(R Z7520 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z775,Z4984,Z775,Z775⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6148 u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2757 u50 50),Z7137,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3824,(R (R (R Z7661 u21 21) u85 85) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u32 Z1203 32),Z5176,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,(R Z6370 u82 82),Z2084,Z2084⟩,⟨(R (R Z3104 u116 116) u122 122),(R (R Z7273 u74 74) u118 118),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,⟨Z4089,(R Z7811 u118 118),Z4089,Z4089⟩⟩⟩,⟨⟨⟨Z309,Z4587,Z309,Z309⟩,⟨Z1476,Z5423,Z1476,Z1476⟩,⟨Z2317,Z6614,Z2317,Z2317⟩,⟨Z3397,(R (R Z7432 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z618,Z4812,Z618,Z618⟩,⟨(R u96 Z1649 96),Z5743,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),(R Z7010 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3644,(R Z7551 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5062,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1977,(R (R (R Z6187 u21 21) u74 74) u85 85),Z1977,Z1977⟩,⟨(R (R Z2834 u115 115) u117 117),Z7156,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3858,(R (R (R Z7677 u21 21) u85 85) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u96 Z1247 96),Z5211,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2167 98),(R Z6426 u116 116),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7305,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z4179⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4719,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1519,Z5464,Z1519,Z1519⟩,⟨Z2342,(R (R Z6680 u118 118) u122 122),Z2342,Z2342⟩,⟨Z3446,(R Z7469 u118 118),Z3446,Z3446⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4900,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5816,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u112 Z2483 112),(R Z7051 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3703,Z7580,Z3703,Z3703⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5091,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2015,Z6252,Z2015,Z2015⟩,⟨Z2959,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z2959,Z2959⟩,⟨Z3881,(R (R Z7720 u116 116) u122 122),Z3881,Z3881⟩⟩,⟨⟨Z1324,Z5258,Z1324,Z1324⟩,⟨Z2226,(R (R Z6464 u21 21) u85 85),Z2226,Z2226⟩,⟨Z3211,(R (R Z7335 u21 21) u85 85),Z3211,Z3211⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z4359,(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨Z1400,Z5306,Z1400,Z1400⟩,⟨(R u48 Z2253 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7378 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4759,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),Z5543,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z6924,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3500,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z738,Z4940,Z738,Z738⟩,⟨Z1873,(R Z6114 u82 82),Z1873,Z1873⟩,⟨(R u49 Z2698 49),(R (R Z7109 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3771,(R (R (R Z7640 u21 21) u85 85) u122 122),Z3771,Z3771⟩⟩,⟨⟨(R Z1172 u21 21),Z5144,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2050 48),Z6322,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7257 u74 74),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z4035,(R Z7798 u118 118),Z4035,Z4035⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4503,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1432 32),Z5380,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,Z6574,Z2295,Z2295⟩,⟨Z3337,(R Z7407 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R Z561 u73 73),Z4794,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1627 32),Z5660,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2411 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3589,(R (R Z7534 u82 82) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4989,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,(R Z6160 u122 122),Z1924,Z1924⟩,⟨Z2795,(R Z7142 u122 122),Z2795,Z2795⟩,⟨Z3830,(R (R Z7665 u21 21) u85 85),Z3830,Z3830⟩⟩,⟨⟨(R u32 Z1215 32),Z5183,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6382 u82 82) u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3114,(R (R (R Z7280 u74 74) u116 116) u122 122),Z3114,Z3114⟩,⟨Z4107,Z7817,Z4107,Z4107⟩⟩⟩,⟨⟨⟨Z316,Z4643,Z316,Z316⟩,⟨(R Z1487 u21 21),Z5434,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2327,Z6624,Z2327,Z2327⟩,⟨Z3418,(R Z7438 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z627,Z4818,Z627,Z627⟩,⟨(R u96 Z1653 96),Z5757,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),(R Z7016 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3651,(R (R Z7561 u82 82) u122 122),Z3651,Z3651⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5066,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1993,(R Z6202 u74 74),Z1993,Z1993⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7173 u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3862,(R (R (R Z7681 u21 21) u85 85) u118 118),Z3862,Z3862⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5217,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2203,Z6446,Z2203,Z2203⟩,⟨Z3165,(R Z7311 u82 82),Z3165,Z3165⟩,Z4195⟩⟩,⟨⟨⟨(R u4 Z365 4),Z4733,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨(R u32 Z1523 32),Z5470,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2346,Z6698,Z2346,Z2346⟩,⟨Z3455,(R (R Z7474 u116 116) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4906,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1787 u3 3),Z5869,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u49 Z2500 49),Z7066,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3716,Z7605,Z3716,Z3716⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5100,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z2019,(R Z6276 u118 118),Z2019,Z2019⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7220 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3885,(R Z7771 u118 118),Z3885,Z3885⟩⟩,⟨⟨(R (R Z1356 u74 74) u122 122),Z5264,(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨Z2230,(R (R (R Z6469 u21 21) u85 85) u116 116),Z2230,Z2230⟩,⟨Z3234,(R (R Z7339 u21 21) u85 85),Z3234,Z3234⟩,Z4287⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4315,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1362,Z5279,Z1362,Z1362⟩,⟨Z2236,(R (R (R Z6474 u21 21) u85 85) u118 118),Z2236,Z2236⟩,⟨Z3251,(R Z7350 u122 122),Z3251,Z3251⟩⟩,⟨⟨(R Z400 u68 68),Z4742,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u96 Z1546 96),Z5491,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3463,(R (R Z7480 u118 118) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z695,Z4921,Z695,Z695⟩,⟨(R u67 Z1798 67),Z6042,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨Z2647,Z7075,Z2647,Z2647⟩,⟨Z3756,Z7610,Z3756,Z3756⟩⟩,⟨⟨Z1114,Z5116,Z1114,Z1114⟩,⟨Z2026,Z6292,Z2026,Z2026⟩,⟨Z3006,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3006,Z3006⟩,⟨Z3981,(R Z7777 u118 118),Z3981,Z3981⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4383,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1408,Z5337,Z1408,Z1408⟩,⟨(R u48 Z2261 48),Z6504,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3319,(R Z7384 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z522,Z4767,Z522,Z522⟩,⟨(R u32 Z1580 32),Z5581,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),Z6938,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3531,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3531,Z3531⟩⟩,⟨⟨Z747,Z4953,Z747,Z747⟩,⟨Z1892,(R (R Z6122 u21 21) u85 85),Z1892,Z1892⟩,⟨Z2743,(R (R Z7114 u21 21) u85 85),Z2743,Z2743⟩,⟨Z3799,(R (R (R Z7654 u21 21) u85 85) u116 116),Z3799,Z3799⟩⟩,⟨⟨Z1193,Z5152,Z1193,Z1193⟩,⟨(R u112 Z2067 112),(R Z6350 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3067,(R (R Z7262 u74 74) u122 122),Z3067,Z3067⟩,⟨Z4057,(R Z7804 u116 116),Z4057,Z4057⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4543,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1450 96),Z5399,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2309,Z6594,Z2309,Z2309⟩,⟨Z3357,(R (R Z7425 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z579 4),Z4803,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u32 Z1642 32),Z5704,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3614,(R (R Z7541 u82 82) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5053,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1954,(R Z6175 u74 74),Z1954,Z1954⟩,⟨(R Z2809 u51 51),Z7148,(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3848,(R (R (R Z7670 u21 21) u85 85) u122 122),Z3848,Z3848⟩⟩,⟨⟨(R u96 Z1235 96),Z5195,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6400 u82 82),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z3130 u57 57),(R Z7293 u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩,⟨Z4127,(R (R Z7824 u118 118) u122 122),Z4127,Z4127⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4677,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1511,Z5439,Z1511,Z1511⟩,⟨Z2334,(R (R Z6656 u116 116) u118 118),Z2334,Z2334⟩,⟨Z3428,(R Z7456 u118 118),Z3428,Z3428⟩⟩,⟨⟨(R Z640 u9 9),Z4859,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1658 96),Z5785,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),(R Z7037 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3670,(R (R Z7571 u21 21) u85 85),Z3670,Z3670⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5071,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2002,(R (R Z6222 u74 74) u122 122),Z2002,Z2002⟩,⟨Z2866,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2866,Z2866⟩,⟨Z3869,(R (R (R Z7686 u21 21) u85 85) u122 122),Z3869,Z3869⟩⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5236,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2214,(R (R Z6452 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3182,(R Z7318 u82 82),Z3182,Z3182⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4331,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1375,Z5291,Z1375,Z1375⟩,⟨Z2240,(R (R (R Z6481 u21 21) u85 85) u122 122),Z2240,Z2240⟩,⟨Z3260,(R Z7371 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R Z405 u68 68),Z4752,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1556 96),Z5521,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3488,(R (R (R Z7489 u21 21) u82 82) u85 85),Z3488,Z3488⟩⟩,⟨⟨(R Z720 u74 74),Z4929,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1818,Z6070,Z1818,Z1818⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7084 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3761,Z7614,Z3761,Z3761⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5125,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2030,(R (R Z6301 u21 21) u85 85),Z2030,Z2030⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7234 u21 21) u74 74) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3993,(R Z7783 u116 116),Z3993,Z3993⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4411,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1412,Z5357,Z1412,Z1412⟩,⟨(R u112 Z2275 112),(R Z6522 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3323,(R Z7398 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4774,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),Z5597,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),(R Z6952 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3553,(R (R Z7516 u82 82) u116 116),Z3553,Z3553⟩⟩,⟨⟨Z772,Z4969,Z772,Z772⟩,⟨Z1897,Z6138,Z1897,Z1897⟩,⟨Z2754,(R Z7122 u116 116),Z2754,Z2754⟩,⟨Z3820,(R (R Z7658 u21 21) u85 85),Z3820,Z3820⟩⟩,⟨⟨(R Z1198 u85 85),Z5163,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2074 112),(R Z6358 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R Z7269 u74 74) u122 122),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,⟨Z4071,(R Z7808 u118 118),Z4071,Z4071⟩⟩⟩,⟨⟨⟨Z303,Z4575,Z303,Z303⟩,⟨(R u96 Z1457 96),Z5416,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,(R Z6606 u116 116),Z2314,Z2314⟩,⟨Z3384,(R (R (R Z7429 u21 21) u85 85) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R Z614 u74 74),Z4808,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1646 96),Z5728,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),(R Z7004 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3619,(R Z7545 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z894,Z5059,Z894,Z894⟩,⟨(R u98 Z1963 98),(R Z6184 u74 74),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2822,(R Z7152 u116 116),Z2822,Z2822⟩,⟨Z3855,(R (R (R Z7674 u21 21) u85 85) u116 116),Z3855,Z3855⟩⟩,⟨⟨(R u96 Z1242 96),Z5203,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2146,Z6408,Z2146,Z2146⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7301 u116 116),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,⟨Z4155,Z7828,Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4711,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R Z1516 u85 85),Z5453,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2339,(R Z6670 u116 116),Z2339,Z2339⟩,⟨Z3439,(R Z7462 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z648,Z4870,Z648,Z648⟩,⟨(R u98 Z1749 98),Z5800,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2480 112),(R (R Z7047 u74 74) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3697,(R (R (R Z7575 u21 21) u85 85) u122 122),Z3697,Z3697⟩⟩,⟨⟨Z993,Z5077,Z993,Z993⟩,⟨Z2009,(R (R Z6245 u21 21) u85 85),Z2009,Z2009⟩,⟨(R Z2890 u118 118),(R (R Z7196 u74 74) u116 116),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3878,Z7710,Z3878,Z3878⟩⟩,⟨⟨Z1316,Z5247,Z1316,Z1316⟩,⟨Z2223,(R (R Z6461 u21 21) u85 85),Z2223,Z2223⟩,⟨(R (R Z3206 u118 118) u122 122),(R Z7329 u122 122),(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z4347,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1383,Z5303,Z1383,Z1383⟩,⟨(R u48 Z2247 48),(R (R Z6486 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7375,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z478,Z4756,Z478,Z478⟩,⟨(R u96 Z1560 96),Z5538,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),Z6919,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3495,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3495,Z3495⟩⟩,⟨⟨Z735,Z4937,Z735,Z735⟩,⟨(R u98 Z1846 98),(R Z6102 u74 74),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2687 49),Z7099,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3765,(R (R (R Z7637 u21 21) u85 85) u116 116),Z3765,Z3765⟩⟩,⟨⟨Z1154,Z5140,Z1154,Z1154⟩,⟨(R u48 Z2041 48),Z6314,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3044,(R Z7239 u74 74),Z3044,Z3044⟩,⟨Z4015,(R Z7791 u122 122),Z4015,Z4015⟩⟩⟩,⟨⟨⟨Z263,Z4459,Z263,Z263⟩,⟨(R u32 Z1424 32),Z5374,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2285 112),Z6532,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,(R Z7403 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u67 Z555 67),Z4784,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1606 96),Z5657,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R (R Z6971 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3561,(R Z7531 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z777,Z4985,Z777,Z777⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6150 u118 118),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R Z2759 u50 50),Z7138,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3825,(R (R (R Z7662 u21 21) u85 85) u118 118),Z3825,Z3825⟩⟩,⟨⟨(R u32 Z1209 32),Z5178,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2105 u9 9),(R Z6372 u82 82),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3105,(R (R Z7275 u74 74) u122 122),Z3105,Z3105⟩,⟨Z4091,(R Z7812 u122 122),Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z310,Z4607,Z310,Z310⟩,⟨Z1479,Z5431,Z1479,Z1479⟩,⟨Z2318,(R Z6618 u122 122),Z2318,Z2318⟩,⟨Z3399,(R (R Z7433 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z620,Z4814,Z620,Z620⟩,⟨(R u96 Z1650 96),Z5744,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2459 48),Z7012,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3645,(R (R (R Z7552 u82 82) u116 116) u118 118),Z3645,Z3645⟩⟩,⟨⟨Z936,Z5063,Z936,Z936⟩,⟨Z1984,(R (R (R Z6188 u21 21) u74 74) u85 85),Z1984,Z1984⟩,⟨(R (R Z2835 u115 115) u117 117),Z7157,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3859,(R (R (R Z7678 u21 21) u85 85) u118 118),Z3859,Z3859⟩⟩,⟨⟨Z1254,Z5213,Z1254,Z1254⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6428 u116 116),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7307 u82 82),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z4183⟩⟩,⟨⟨⟨Z353,Z4723,Z353,Z353⟩,⟨(R u32 Z1520 32),Z5467,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2343,(R Z6686 u118 118),Z2343,Z2343⟩,⟨Z3451,Z7470,Z3451,Z3451⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4903,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5832,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2484 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3704,(R Z7582 u116 116),Z3704,Z3704⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5092,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2016,(R Z6270 u116 116),Z2016,Z2016⟩,⟨Z2962,(R (R Z7206 u74 74) u82 82),Z2962,Z2962⟩,⟨Z3882,(R (R Z7724 u118 118) u122 122),Z3882,Z3882⟩⟩,⟨⟨Z1327,Z5260,Z1327,Z1327⟩,⟨Z2227,(R (R Z6465 u21 21) u85 85),Z2227,Z2227⟩,⟨Z3222,(R (R Z7336 u21 21) u85 85),Z3222,Z3222⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z4363,(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨Z1401,Z5314,Z1401,Z1401⟩,⟨(R u48 Z2254 48),(R (R Z6491 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7379,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4760,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1575 32),Z5547,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),Z6925,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3501,(R (R (R (R Z7507 u21 21) u82 82) u85 85) u118 118),Z3501,Z3501⟩⟩,⟨⟨Z739,Z4942,Z739,Z739⟩,⟨Z1885,(R Z6116 u82 82),Z1885,Z1885⟩,⟨Z2736,(R (R Z7110 u21 21) u85 85),Z2736,Z2736⟩,⟨Z3773,(R (R Z7641 u21 21) u85 85),Z3773,Z3773⟩⟩,⟨⟨Z1173,Z5145,Z1173,Z1173⟩,⟨(R u112 Z2058 112),(R Z6326 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3050 u115 115),(R Z7258 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4039,(R Z7800 u122 122),Z4039,Z4039⟩⟩⟩,⟨⟨⟨Z287,Z4507,Z287,Z287⟩,⟨(R u96 Z1440 96),Z5381,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2301,(R Z6578 u116 116),Z2301,Z2301⟩,⟨Z3339,(R Z7410 u82 82),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z567 4),Z4799,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u32 Z1628 32),Z5671,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z6976 u21 21) u85 85) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3591,(R (R Z7536 u82 82) u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5001,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1934,Z6162,Z1934,Z1934⟩,⟨Z2796,Z7144,Z2796,Z2796⟩,⟨Z3831,(R (R Z7666 u21 21) u85 85),Z3831,Z3831⟩⟩,⟨⟨(R u32 Z1219 32),Z5184,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2110,(R Z6386 u82 82),Z2110,Z2110⟩,⟨Z3115,(R (R Z7281 u74 74) u116 116),Z3115,Z3115⟩,⟨Z4109,(R Z7819 u116 116),Z4109,Z4109⟩⟩⟩,⟨⟨⟨Z320,Z4649,Z320,Z320⟩,⟨(R Z1490 u21 21),Z5435,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2328,Z6628,Z2328,Z2328⟩,⟨Z3420,(R Z7439 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z628,Z4831,Z628,Z628⟩,⟨(R u96 Z1654 96),Z5759,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),(R Z7017 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3654,(R Z7562 u82 82),Z3654,Z3654⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5067,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1995,(R Z6206 u74 74),Z1995,Z1995⟩,⟨Z2840,(R (R (R Z7176 u21 21) u74 74) u85 85),Z2840,Z2840⟩,⟨Z3863,(R (R (R Z7682 u21 21) u85 85) u122 122),Z3863,Z3863⟩⟩,⟨⟨Z1281,Z5223,Z1281,Z1281⟩,⟨Z2204,Z6448,Z2204,Z2204⟩,⟨Z3167,(R Z7312 u82 82),Z3167,Z3167⟩,Z4197⟩⟩,⟨⟨⟨(R u4 Z366 4),Z4734,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R u32 Z1530 32),Z5473,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2347,(R Z6702 u122 122),Z2347,Z2347⟩,⟨Z3456,(R Z7475 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z671,Z4908,Z671,Z671⟩,⟨(R (R Z1788 u3 3) u51 51),Z5872,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 Z2501 49),(R Z7068 u82 82),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3719,(R Z7606 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5101,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨Z2020,Z6278,Z2020,Z2020⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7221 u74 74) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3886,(R Z7773 u122 122),Z3886,Z3886⟩⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u122 122),Z5265,(R (R (R Z1357 u74 74) u82 82) u122 122),(R (R (R Z1357 u74 74) u82 82) u122 122)⟩,⟨Z2231,(R (R (R Z6470 u21 21) u85 85) u116 116),Z2231,Z2231⟩,⟨Z3235,(R (R (R Z7340 u21 21) u85 85) u122 122),Z3235,Z3235⟩,Z4299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4319,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1368,Z5280,Z1368,Z1368⟩,⟨Z2237,(R (R (R Z6476 u21 21) u85 85) u118 118),Z2237,Z2237⟩,⟨Z3254,Z7362,Z3254,Z3254⟩⟩,⟨⟨(R Z401 u68 68),Z4743,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u96 Z1547 96),Z5492,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),Z6892,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3464,(R Z7482 u118 118),Z3464,Z3464⟩⟩,⟨⟨Z697,Z4923,Z697,Z697⟩,⟨(R u67 Z1800 67),(R (R Z6053 u21 21) u85 85),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨Z2648,(R Z7077 u118 118),Z2648,Z2648⟩,⟨Z3758,Z7611,Z3758,Z3758⟩⟩,⟨⟨(R Z1119 u21 21),Z5120,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2027,(R Z6294 u82 82),Z2027,Z2027⟩,⟨Z3018,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3018,Z3018⟩,⟨Z3983,Z7778,Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4389,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1409,Z5340,Z1409,Z1409⟩,⟨(R u112 Z2269 112),(R Z6510 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,(R (R Z7389 u118 118) u122 122),Z3320,Z3320⟩⟩,⟨⟨Z531,Z4768,Z531,Z531⟩,⟨(R u32 Z1582 32),Z5582,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,Z6942,Z2401,Z2401⟩,⟨Z3536,(R Z7513 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z748,Z4957,Z748,Z748⟩,⟨Z1893,(R (R Z6124 u21 21) u85 85),Z1893,Z1893⟩,⟨Z2748,(R (R (R Z7115 u21 21) u85 85) u122 122),Z2748,Z2748⟩,⟨Z3800,(R (R (R Z7655 u21 21) u85 85) u118 118),Z3800,Z3800⟩⟩,⟨⟨(R Z1195 u85 85),Z5157,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2070 112),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3075,(R Z7264 u74 74),Z3075,Z3075⟩,⟨Z4059,(R (R Z7805 u116 116) u122 122),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4545,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1451 96),Z5412,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2311,Z6600,Z2311,Z2311⟩,⟨Z3359,(R (R Z7426 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z588,Z4804,Z588,Z588⟩,⟨(R u96 Z1643 96),Z5706,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3616,(R Z7542 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5056,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1955 98),(R (R Z6178 u74 74) u82 82),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2810 u51 51),(R Z7149 u122 122),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3849,(R (R Z7671 u21 21) u85 85),Z3849,Z3849⟩⟩,⟨⟨(R u96 Z1236 96),Z5196,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6401 u21 21) u85 85),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3134,(R (R Z7295 u21 21) u85 85),Z3134,Z3134⟩,⟨Z4131,(R Z7825 u118 118),Z4131,Z4131⟩⟩⟩,⟨⟨⟨Z334,Z4679,Z334,Z334⟩,⟨(R Z1513 u85 85),Z5440,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2335,(R Z6658 u116 116),Z2335,Z2335⟩,⟨Z3430,Z7457,Z3430,Z3430⟩⟩,⟨⟨(R Z643 u9 9),Z4860,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5788,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2477 112),(R (R Z7039 u74 74) u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3675,(R (R (R Z7572 u21 21) u85 85) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z989,Z5072,Z989,Z989⟩,⟨Z2004,(R Z6226 u74 74),Z2004,Z2004⟩,⟨Z2876,(R Z7191 u74 74),Z2876,Z2876⟩,⟨Z3870,(R (R Z7687 u21 21) u85 85),Z3870,Z3870⟩⟩,⟨⟨Z1307,Z5240,Z1307,Z1307⟩,⟨Z2217,(R (R Z6457 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3184,(R Z7319 u82 82),Z3184,Z3184⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4335,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1376,Z5298,Z1376,Z1376⟩,⟨Z2241,(R (R (R Z6482 u21 21) u85 85) u122 122),Z2241,Z2241⟩,⟨Z3261,(R Z7372 u118 118),Z3261,Z3261⟩⟩,⟨⟨Z471,Z4753,Z471,Z471⟩,⟨(R u96 Z1557 96),Z5524,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),(R Z6909 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3489,(R Z7490 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z721,Z4930,Z721,Z721⟩,⟨(R u4 Z1828 4),(R Z6082 u118 118),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7088 u82 82),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3762,(R (R Z7634 u21 21) u85 85),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5127,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2032 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3031,(R (R (R (R Z7235 u21 21) u74 74) u85 85) u122 122),Z3031,Z3031⟩,⟨Z3995,(R (R Z7784 u116 116) u122 122),Z3995,Z3995⟩⟩⟩,⟨⟨⟨Z247,Z4415,Z247,Z247⟩,⟨(R u32 Z1418 32),Z5360,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2279 112),(R Z6524 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3325,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4775,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),Z5603,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3555,(R (R Z7517 u82 82) u118 118),Z3555,Z3555⟩⟩,⟨⟨Z773,Z4971,Z773,Z773⟩,⟨Z1899,Z6142,Z1899,Z1899⟩,⟨(R Z2755 u50 50),(R Z7123 u118 118),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3821,(R (R Z7659 u21 21) u85 85),Z3821,Z3821⟩⟩,⟨⟨Z1199,Z5167,Z1199,Z1199⟩,⟨(R u112 Z2076 112),(R Z6360 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3100 u116 116) u122 122),(R Z7270 u74 74),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩,⟨Z4081,(R (R Z7809 u118 118) u122 122),Z4081,Z4081⟩⟩⟩,⟨⟨⟨Z304,Z4579,Z304,Z304⟩,⟨(R u96 Z1458 96),Z5417,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2315,(R Z6608 u116 116),Z2315,Z2315⟩,⟨Z3385,(R (R Z7430 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R Z616 u68 68),Z4809,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1647 96),Z5731,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),Z7005,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3620,(R (R Z7546 u82 82) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5060,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u98 Z1968 98),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2823,(R Z7153 u118 118),Z2823,Z2823⟩,⟨Z3856,(R (R (R (R Z7675 u21 21) u85 85) u116 116) u122 122),Z3856,Z3856⟩⟩,⟨⟨(R u96 Z1244 96),Z5208,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2158 u34 34),Z6414,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7302 u118 118),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,⟨Z4171,Z7829,Z4171,Z4171⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4713,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R Z1517 u85 85),Z5454,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2340,(R Z6672 u116 116),Z2340,Z2340⟩,⟨Z3443,(R Z7465 u122 122),Z3443,Z3443⟩⟩,⟨⟨Z654,Z4873,Z654,Z654⟩,⟨(R u114 (R u98 Z1750 98) 114),Z5813,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u112 Z2481 112),(R (R Z7048 u74 74) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3699,(R (R Z7576 u21 21) u85 85),Z3699,Z3699⟩⟩,⟨⟨(R u4 Z999 4),Z5084,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z2013,(R (R Z6246 u21 21) u85 85),Z2013,Z2013⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z7197 u74 74) u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,⟨Z3879,(R Z7712 u116 116),Z3879,Z3879⟩⟩,⟨⟨Z1317,Z5253,Z1317,Z1317⟩,⟨Z2224,(R (R Z6462 u21 21) u85 85),Z2224,Z2224⟩,⟨(R Z3208 u118 118),(R (R Z7332 u21 21) u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z4351,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1388,Z5304,Z1388,Z1388⟩,⟨(R u48 Z2248 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7376,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4757,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),Z5540,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R (R Z6920 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3496,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3496,Z3496⟩⟩,⟨⟨Z736,Z4938,Z736,Z736⟩,⟨(R (R Z1869 u68 68) u116 116),Z6106,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u49 Z2692 49),Z7105,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3767,(R (R (R Z7638 u21 21) u85 85) u118 118),Z3767,Z3767⟩⟩,⟨⟨Z1165,Z5142,Z1165,Z1165⟩,⟨(R u48 Z2045 48),Z6315,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7242 u74 74) u116 116),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z4017,Z7793,Z4017,Z4017⟩⟩⟩,⟨⟨⟨Z267,Z4475,Z267,Z267⟩,⟨(R u32 Z1425 32),Z5376,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),Z6570,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3333,(R Z7404 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z557,Z4785,Z557,Z557⟩,⟨(R u96 Z1607 96),Z5658,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3572,(R Z7532 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4987,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6154,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2787,(R Z7140 u118 118),Z2787,Z2787⟩,⟨Z3828,(R (R Z7663 u21 21) u85 85),Z3828,Z3828⟩⟩,⟨⟨(R u32 Z1210 32),Z5181,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6378 u82 82) u116 116),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3108,(R Z7276 u74 74),Z3108,Z3108⟩,⟨Z4097,(R Z7815 u122 122),Z4097,Z4097⟩⟩⟩,⟨⟨⟨Z314,Z4615,Z314,Z314⟩,⟨Z1482,Z5432,Z1482,Z1482⟩,⟨Z2319,(R Z6620 u122 122),Z2319,Z2319⟩,⟨Z3412,Z7435,Z3412,Z3412⟩⟩,⟨⟨Z621,Z4816,Z621,Z621⟩,⟨(R u96 Z1651 96),Z5745,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2463 48),(R Z7013 u122 122),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3647,(R (R Z7556 u82 82) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z941,Z5064,Z941,Z941⟩,⟨Z1989,(R Z6190 u74 74),Z1989,Z1989⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7166 u118 118),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3860,(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),Z3860,Z3860⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5214,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2189,Z6442,Z2189,Z2189⟩,⟨Z3158,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3158,Z3158⟩,Z4187⟩⟩,⟨⟨⟨(R u4 Z354 4),Z4727,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u32 Z1521 32),Z5468,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2344,(R Z6690 u122 122),Z2344,Z2344⟩,⟨Z3452,(R Z7471 u122 122),Z3452,Z3452⟩⟩,⟨⟨(R Z668 u69 69),Z4904,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,⟨(R u112 Z2485 112),Z7061,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3706,(R Z7585 u122 122),Z3706,Z3706⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5094,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z2017,(R Z6272 u116 116),Z2017,Z2017⟩,⟨Z2965,(R (R Z7207 u74 74) u82 82),Z2965,Z2965⟩,⟨Z3883,Z7769,Z3883,Z3883⟩⟩,⟨⟨(R (R Z1354 u74 74) u82 82),Z5262,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2228,(R (R Z6466 u21 21) u85 85),Z2228,Z2228⟩,⟨Z3226,(R (R (R Z7337 u21 21) u85 85) u116 116),Z3226,Z3226⟩,Z4279⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z4367,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨Z1402,Z5330,Z1402,Z1402⟩,⟨(R u48 Z2255 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7380 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z512,Z4762,Z512,Z512⟩,⟨(R u32 Z1576 32),Z5548,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R Z6927 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3503,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3503,Z3503⟩⟩,⟨⟨Z740,Z4946,Z740,Z740⟩,⟨Z1886,Z6118,Z1886,Z1886⟩,⟨Z2737,(R (R Z7111 u21 21) u85 85),Z2737,Z2737⟩,⟨Z3774,(R (R Z7642 u21 21) u85 85),Z3774,Z3774⟩⟩,⟨⟨Z1181,Z5146,Z1181,Z1181⟩,⟨(R u112 Z2061 112),(R Z6330 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7259 u74 74) u116 116),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z4043,Z7801,Z4043,Z4043⟩⟩⟩,⟨⟨⟨Z289,Z4511,Z289,Z289⟩,⟨(R u96 Z1444 96),Z5389,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2305,(R Z6582 u118 118),Z2305,Z2305⟩,⟨Z3351,(R (R Z7411 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z568,Z4800,Z568,Z568⟩,⟨(R u32 Z1629 32),Z5679,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3594,(R Z7537 u82 82),Z3594,Z3594⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5007,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1946 u34 34),Z6166,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2797,Z7145,Z2797,Z2797⟩,⟨Z3832,(R (R (R Z7667 u21 21) u85 85) u116 116),Z3832,Z3832⟩⟩,⟨⟨(R u32 Z1221 32),Z5185,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6390 u82 82) u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3121,(R (R Z7282 u74 74) u116 116),Z3121,Z3121⟩,⟨Z4115,(R (R Z7820 u116 116) u122 122),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4659,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1498,Z5436,Z1498,Z1498⟩,⟨Z2329,Z6646,Z2329,Z2329⟩,⟨Z3422,Z7440,Z3422,Z3422⟩⟩,⟨⟨Z633,Z4840,Z633,Z633⟩,⟨(R u96 Z1655 96),Z5764,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),Z7018,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3661,(R (R Z7567 u21 21) u85 85),Z3661,Z3661⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5068,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1996,(R (R Z6210 u74 74) u116 116),Z1996,Z1996⟩,⟨Z2841,(R Z7180 u74 74),Z2841,Z2841⟩,⟨Z3864,(R (R Z7683 u21 21) u85 85),Z3864,Z3864⟩⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z5225,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2205,(R (R Z6449 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3175,(R Z7313 u82 82),Z3175,Z3175⟩,Z4199⟩⟩,⟨⟨⟨(R u4 Z372 4),Z4735,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u32 Z1533 32),Z5480,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2348,(R Z6706 u122 122),Z2348,Z2348⟩,⟨Z3458,(R (R Z7476 u116 116) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z676,Z4910,Z676,Z676⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z5907 u21 21) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7070 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3733,(R Z7607 u118 118),Z3733,Z3733⟩⟩,⟨⟨Z1095,Z5104,Z1095,Z1095⟩,⟨Z2022,(R Z6282 u122 122),Z2022,Z2022⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7222 u74 74) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3973,Z7774,Z3973,Z3973⟩⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u122 122),Z5266,(R (R (R Z1358 u74 74) u82 82) u122 122),(R (R (R Z1358 u74 74) u82 82) u122 122)⟩,⟨Z2232,(R (R (R Z6471 u21 21) u85 85) u116 116),Z2232,Z2232⟩,⟨Z3236,(R (R Z7341 u21 21) u85 85),Z3236,Z3236⟩,Z4303⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24276 ok24276)
