import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31638 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 12416639127) (lf 9150422816960100646942) (lf 12416639127) (lf 12416639127)) (node (lf 65426915254343) (lf 1157554860700041298) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310192311) (lf 135255903092846) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 82209907429036952849072136) (lf 1116979577060089886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341791) (lf 9298122885732774887482) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 9002902895471056437256) (lf 8389369947) (lf 8389369947)) (lf 115457138711704186097745982)) (node (node (lf 52228882915351) (lf 1080980466318344259) (lf 52228882915351) (lf 52228882915351)) (node (lf 1468220762757849154) (lf 801729253485199368) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 876611) (lf 1098986069003108366) (lf 876611) (lf 876611)) (lf 3195163)) (node (node (lf 1062952877965025444) (lf 8043492070646436053020) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 52232104501263) (lf 2105370) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974385) (lf 1126007667169984538) (lf 1974385) (lf 1974385)) (lf 3391821))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639513) (lf 8043618178033072422952) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 1157562559026380908) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 8781695112063214223410) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1080958476085649452) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 8855392028460266979400) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 1071939182068416524) (lf 14832738461) (lf 14832738461)) (lf 2105593)) (node (node (lf 270361) (lf 5756068777307456864272) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877828) (lf 90170758299660) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136355549880520) (lf 90170020102166) (lf 136355549880520) (lf 136355549880520)) (lf 3326245)) (node (node (lf 7583703057) (lf 6863008536317934354460) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 17248436274) (lf 5436465169) (lf 5436465169)) (node (lf 2023669) (lf 9076689887159191650340) (lf 2023669) (lf 2023669)) (lf 3424599))) (node (node (node (lf 15944059559941) (lf 954842291477438480) (lf 15944059559941) (lf 15944059559941)) (node (lf 67623924949019) (lf 8043618181331607306286) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 1107960283042775048) (lf 5973385241) (lf 5973385241)) (node (lf 17114816731) (lf 9224471022924181962820) (lf 17114816731) (lf 17114816731))) (node (node (lf 117659959230615) (lf 963870381587218467) (lf 117659959230615) (lf 117659959230615)) (node (lf 1548473) (lf 9150548947436481200212) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 16509747212) (lf 14967038159) (lf 14967038159)) (lf 3514795)) (node (node (lf 12080971941) (lf 7379535378184181071888) (lf 12080971941) (lf 12080971941)) (node (lf 119310502109321) (lf 270350) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788191944845393964) (lf 9224173760060007530518) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3375413)) (node (node (lf 102816619602099) (lf 9371864809538799108124) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948497) (lf 15973228654) (lf 16174948497) (lf 16174948497)) (node (lf 1675407239156768852) (lf 137450899849266) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3309923))) (node (node (node (lf 43433863667727) (lf 711654507528044572) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094009373) (lf 9371864823832450269238) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978075) (lf 127552476479496) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067180221) (lf 9076861049233799479378) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 50031738724379) (lf 1144016568389754938) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734143692805) (lf 9372081032898448162936) (lf 46734143692805) (lf 46734143692805)) (node (lf 106390194915959185433296928) (lf 891802890870751246) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408145)) (node (node (lf 11879653513) (lf 8043492068447412797464) (lf 11879653513) (lf 11879653513)) (node (lf 59928551661581) (lf 10805755926) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 14093533210) (lf 62129856700463) (lf 62129856700463)) (lf 3547567)) (node (node (lf 12685058227) (lf 8043555122140730982430) (lf 12685058227) (lf 12685058227)) (node (lf 64327135158341) (lf 1157554858552557618) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511223) (lf 127557442535506) (lf 69827109511223) (lf 69827109511223)) (lf 3482023)))) (node (node (node (node (lf 2483101701) (lf 3244411) (lf 2483101701) (lf 2483101701)) (node (lf 16577388723) (lf 8043699237328807100446) (lf 16577388723) (lf 16577388723)) (node (lf 65426781003799) (lf 1157560358258262098) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393817) (lf 137455463252086) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 114361021759633) (lf 774711499381112872) (lf 114361021759633) (lf 114361021759633)) (node (lf 4228243487) (lf 9298140900131284402234) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 8781596009781667708936) (lf 6241820701) (lf 6241820701)) (lf 140204578824383)) (node (node (lf 34636696838159) (lf 1144031961552699427) (lf 34636696838159) (lf 34636696838159)) (node (lf 14362935495) (lf 1157540562082611208) (lf 14362935495) (lf 14362935495)) (node (lf 66528037642313) (lf 1071965570347876366) (lf 66528037642313) (lf 66528037642313)) (lf 3375389)) (node (node (lf 1062952877965025444) (lf 9371657643955939688476) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12322848423588720590862) (lf 141303082745882) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 111225898279995991730552880) (lf 97867541135396) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3457359))) (node (node (node (lf 9740205152083657170948) (lf 684626310546522128) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16711622839) (lf 9150539916047970631720) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 74767730311176) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732002907) (lf 7748524331441874059332) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 47832447049751) (lf 837765192699297838) (lf 47832447049751) (lf 47832447049751)) (node (lf 1056831) (lf 9371909869724328706120) (lf 1056831) (lf 1056831)) (node (lf 6376087631) (lf 945846087204503564) (lf 6376087631) (lf 6376087631)) (lf 3195139)) (node (node (lf 1319065) (lf 5829873768000938803216) (lf 1319065) (lf 1319065)) (node (lf 114912455614661) (lf 2105356) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621220008) (lf 107762206408726) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3522857)) (node (node (lf 16174686383) (lf 7379535384781250838556) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 17248583748) (lf 7583965257) (lf 7583965257)) (node (lf 2056439) (lf 9224317882944665042980) (lf 2056439) (lf 2056439)) (lf 3318163))) (node (node (node (lf 42333143965709) (lf 1116971880478695440) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126004373065261234) (lf 8855337970971087274030) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384981) (lf 6567716504954852261896) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084829) (lf 9224416980828165046342) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330428900450345598984) (lf 900822184887869498) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515697) (lf 9372081013107238862932) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 945863679390810124) (lf 14966972575) (lf 14966972575)) (lf 3211529)) (node (node (lf 1425576) (lf 9150548910053085855760) (lf 1425576) (lf 1425576)) (node (lf 8560226109437932765320) (lf 107762944606222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 8781532967083465801750) (lf 139104127393965) (lf 139104127393965)) (lf 3408183)) (node (node (lf 1482805) (lf 8855419025868775440412) (lf 1482805) (lf 1482805)) (node (lf 1522263958689046594) (lf 16375881844) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16980582645) (lf 129755526299716) (lf 16980582645) (lf 16980582645)) (lf 3309929))) (node (node (node (lf 9961593105864873607183) (lf 1116978477548199964) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 12685107373) (lf 9372026953419035902006) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 135249057988616) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345131228) (lf 9224444009022999085138) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1270064576834273307) (lf 1117002666804314179) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 11953868501719538221060) (lf 141303082745889) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2105567) (lf 13288128526) (lf 2105567) (lf 2105567)) (lf 3522833)) (node (node (lf 15637749897) (lf 9372080980121890029592) (lf 15637749897) (lf 15637749897)) (node (lf 12249124504285802504204) (lf 1157540563022135318) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13503584177088541573166) (lf 16375513114) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3260741)) (node (node (lf 16443187381) (lf 8043591150937750011934) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530437) (lf 1157554859760517188) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684415537923153974) (lf 135254024044626) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3309941)))) (node (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925142) (lf 8855419026968287068190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 1157560359734657128) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 9224254840246463135794) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14295474329) (lf 918826688061136936) (lf 14295474329) (lf 14295474329)) (node (lf 12819325103) (lf 9372080998813587701818) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 9076870015751124008968) (lf 14832853205) (lf 14832853205)) (lf 9445881518900173848766)) (node (node (lf 104464343359638) (lf 1135039055815114819) (lf 104464343359638) (lf 104464343359638)) (node (lf 57729259987013) (lf 1071945231127920648) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361844068098120) (lf 1062964968028782606) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3490077)) (node (node (lf 16040468655) (lf 8043555121041219354652) (lf 16040468655) (lf 16040468655)) (node (lf 131405666967751) (lf 17248321572) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107185) (lf 127554355527716) (lf 132507192107185) (lf 132507192107185)) (lf 3277139))) (node (node (node (lf 110512261177481) (lf 774698305241579536) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416524441) (lf 8043618180232095678508) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 9126903816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243499579) (lf 8560235113882099269700) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1252047979033067543) (lf 963865983540813870) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1056825) (lf 9372081006510169096264) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 11945787404) (lf 8523604055) (lf 8523604055)) (lf 3260675)) (node (node (lf 1351717) (lf 6346391609265000529936) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 141302814277644) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 130851950936086) (lf 1941613) (lf 1941613)) (lf 3359023)) (node (node (lf 11879653521) (lf 7896044218846057807900) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 14094180434) (lf 14027448521) (lf 14027448521)) (node (lf 2056371) (lf 107764085456946) (lf 2056371) (lf 2056371)) (lf 3473761))) (node (node (node (lf 42334217805837) (lf 783709902542848024) (lf 42334217805837) (lf 42334217805837)) (node (lf 137451705688242) (lf 8043618184630142189620) (lf 137451705688242) (lf 137451705688242)) (node (lf 14564368585) (lf 7231862342004387381256) (lf 14564368585) (lf 14564368585)) (node (lf 68727329366109) (lf 9076870049835984470086) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893321) (lf 963872580610506787) (lf 10268893321) (lf 10268893321)) (node (lf 2105521) (lf 9298239994716249522262) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 1044950569250865164) (lf 778321) (lf 778321)) (lf 3178765)) (node (node (lf 26940786647049) (lf 5829873772398985314328) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698537165) (lf 129753177489422) (lf 14698537165) (lf 14698537165)) (node (lf 1135039063399170220) (lf 8781541974282720559126) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3506491)) (node (node (lf 64325524299813) (lf 9372026939125384740892) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430150867) (lf 16510099574) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 137452107808836) (lf 16443416757) (lf 16443416757)) (lf 3211631))) (node (node (node (lf 26939175854093) (lf 810734798842003486) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685058205) (lf 9150485882748046737466) (lf 12685058205) (lf 12685058205)) (node (lf 16846135515) (lf 8560090965708674318344) (lf 16846135515) (lf 16846135515)) (lf 2089087)) (node (node (lf 51129237069837) (lf 1135019264605519939) (lf 51129237069837) (lf 51129237069837)) (node (lf 116561924391109) (lf 141296371073032) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105565) (lf 15972810766) (lf 2105565) (lf 2105565)) (lf 3293463)) (node (node (lf 8560118009301034107016) (lf 6641539521041959993372) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14832738501) (lf 1157554856673509398) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735727) (lf 891810587452260378) (lf 140203907735727) (lf 140203907735727)) (lf 3211591)) (node (node (lf 9002857885867424759972) (lf 9371765731446508404766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416787) (lf 1157540566243360838) (lf 16443416787) (lf 16443416787)) (node (lf 16712130775) (lf 134155988795496) (lf 16712130775) (lf 16712130775)) (lf 3277175)))) (node (node (node (node (lf 40133852209157) (lf 3539325) (lf 40133852209157) (lf 40133852209157)) (node (lf 3825639449) (lf 9372026940224896368670) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 1157559260491448428) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360888) (lf 9076689894855773044786) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14228357272) (lf 783720897659125804) (lf 14228357272) (lf 14228357272)) (node (lf 12819292319) (lf 7896134315027861192776) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 129749619949580) (lf 14832804045) (lf 14832804045)) (lf 1056889)) (node (node (lf 999903581619609750) (lf 1144050653250650147) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 48933166964745) (lf 1125988426656464904) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803273) (lf 1126029657402867726) (lf 136905372803273) (lf 136905372803273)) (lf 3178789)) (node (node (lf 3288702993) (lf 8043564128240474112028) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 1098968479837356068) (lf 131406606491847) (lf 131406606491847)) (node (lf 9445818464107210014896) (lf 135250937036836) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3424597))) (node (node (node (lf 109962438246537) (lf 837748700024881168) (lf 109962438246537) (lf 109962438246537)) (node (lf 67624059232283) (lf 9298140892434703007788) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901719) (lf 945830694041518088) (lf 8120901719) (lf 8120901719)) (node (lf 13946297033705294348346) (lf 9076743947946906239044) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 118209782161559) (lf 1144009971319988270) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564857) (lf 9372081008709192351820) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 15570108428) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 10773132748219717271556) (lf 7895918111459421437968) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595147913) (lf 135250735710220) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 7305712376390724501526) (lf 62129722466349) (lf 62129722466349)) (lf 3195187)) (node (node (lf 11289668611578937106466) (lf 9297996768450533867548) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 16174948557) (lf 17248878696) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 129754318340146) (lf 68727597867093) (lf 68727597867093)) (lf 3162467))) (node (node (node (lf 9887797121271134789636) (lf 1116976278524944408) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8389107771) (lf 8043618185729653817398) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 97865662087176) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 9076843034835289964626) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14563877001) (lf 1116994970222805027) (lf 14563877001) (lf 14563877001)) (node (lf 581699) (lf 9372026973210245202010) (lf 581699) (lf 581699)) (node (lf 1056857) (lf 1126015363751493644) (lf 1056857) (lf 1056857)) (lf 3162383)) (node (node (lf 11879653541) (lf 8043483061248158040088) (lf 11879653541) (lf 11879653541)) (node (lf 14631420108) (lf 135250735710222) (lf 14631420108) (lf 14631420108)) (node (lf 62129856929871) (lf 11006148634) (lf 62129856929871) (lf 62129856929871)) (lf 3440961)) (node (node (lf 11363716797751741530148) (lf 8043537107742221467678) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1744981) (lf 17249026170) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 130855172161606) (lf 139104664330421) (lf 139104664330421)) (lf 3375473))) (node (node (node (lf 26939175837705) (lf 954849988058832926) (lf 26939175837705) (lf 26939175837705)) (node (lf 16980091037) (lf 8855355991966666555450) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967399051474) (lf 9002893888271801679880) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 69826975227999)) (node (node (lf 120958896832669) (lf 1117005965339246659) (lf 120958896832669) (lf 120958896832669)) (node (lf 1630279) (lf 141296371187720) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 891810587452260366) (lf 1777825) (lf 1777825)) (lf 3424537)) (node (node (lf 11068532865974057410572) (lf 7526983236581629083676) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306960629957) (lf 1157560354231730198) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654084812974) (lf 1044942872669356058) (lf 139654084812974) (lf 139654084812974)) (lf 3342663)) (node (node (lf 11437260579666835947542) (lf 7822257243650597011486) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14832804037) (lf 1157555959406379078) (lf 14832804037) (lf 14832804037)) (node (lf 136905775308983) (lf 134156257230956) (lf 136905775308983) (lf 136905775308983)) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 16577405111) (lf 9297996769550045495326) (lf 16577405111) (lf 16577405111)) (node (lf 65427317907539) (lf 1157555960211685458) (lf 65427317907539) (lf 65427317907539)) (node (lf 1144050661371592886) (lf 137454926381166) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 82209907429036952849055752) (lf 1134993975838007326) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341883) (lf 9371909862027747311674) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 9224263824355973709832) (lf 6241869853) (lf 6241869853)) (lf 115457138711701987074490430)) (node (node (lf 34636696870927) (lf 1117009263874179107) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 1157532865501102088) (lf 118211393167559) (lf 118211393167559)) (node (lf 876579) (lf 1107993268392067086) (lf 876579) (lf 876579)) (lf 3244315)) (node (node (lf 129754184655012) (lf 8855148809891132719132) (lf 129754184655012) (lf 129754184655012)) (node (lf 61028197523471) (lf 141300398063642) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 1071965570347876378) (lf 62129856946281) (lf 62129856946281)) (lf 3457357))) (node (node (node (lf 9740061028098951421956) (lf 3473791) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12416639157) (lf 7822320299542938452008) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 1157560360137310318) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979499) (lf 9003056040948131495986) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 30238650343447) (lf 1116987273641484332) (lf 30238650343447) (lf 30238650343447)) (node (lf 516157) (lf 9150539933640156676168) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 213004) (lf 16980353181) (lf 16980353181)) (lf 2105585)) (node (node (lf 270353) (lf 5829855753602429288464) (lf 270353) (lf 270353)) (node (lf 99135164195684672269221896) (lf 141298250317836) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136355549880488) (lf 8781388851895389683734) (lf 136355549880488) (lf 136355549880488)) (lf 3424553)) (node (node (lf 11879702701) (lf 7896026204447548293148) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 13153894433) (lf 5436448841) (lf 5436448841)) (node (lf 2056437) (lf 9224263839749136498724) (lf 2056437) (lf 2056437)) (lf 3539287))) (node (node (node (lf 24740152582149) (lf 963849490866397200) (lf 24740152582149) (lf 24740152582149)) (node (lf 11584834534455804051482) (lf 9297996778346138517550) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120901705) (lf 1125974681820692488) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663316666) (lf 9224480030123436720196) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 963870386419859607) (lf 1116992771199516707) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548465) (lf 9150666041026793046100) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 16778215436) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 12081004709) (lf 8043618164838932889616) (lf 12081004709) (lf 12081004709)) (node (lf 128106595131529) (lf 1318926) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091597) (lf 7305793441184017317910) (lf 139104396091597) (lf 139104396091597)) (lf 3391797)) (node (node (lf 12282405043) (lf 8043708243428550230044) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 15972966510) (lf 1728595) (lf 1728595)) (node (lf 1675407239156768820) (lf 108864805060676) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3342691))) (node (node (node (lf 1215997190170869775) (lf 783712101566103580) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8389107757) (lf 9150539923744552026166) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195859) (lf 129751499767816) (lf 67626341195859) (lf 67626341195859)) (node (lf 139104664527069) (lf 9224435001823744327762) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 50031738740763) (lf 927851479636181027) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953868503918762827842) (lf 10805583884) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1827037) (lf 945846087204503566) (lf 1827037) (lf 1827037)) (lf 3440913)) (node (node (lf 15637815465) (lf 9371765728147973521432) (lf 15637815465) (lf 15637815465)) (node (lf 59929625468941) (lf 17248206870) (lf 59929625468941) (lf 59929625468941)) (node (lf 69826438324303) (lf 15570108442) (lf 69826438324303) (lf 69826438324303)) (lf 3178821)) (node (node (lf 12148170917) (lf 6862972508620426952734) (lf 12148170917) (lf 12148170917)) (node (lf 12544200349672429731908) (lf 1157533969039278148) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528440148023) (lf 129756465823826) (lf 66528440148023) (lf 66528440148023)) (lf 3506545)))) (node (node (node (node (lf 4630585349) (lf 3277179) (lf 4630585349) (lf 4630585349)) (node (lf 12819292311) (lf 8043708244528061857822) (lf 12819292311) (lf 12819292311)) (node (lf 65426780905495) (lf 1126015366369067090) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393785) (lf 7305793456577180106802) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 936845490254913672) (lf 783718698635870248) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8523341871) (lf 9371927876426256826426) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 9076743914961557405704) (lf 8389369933) (lf 8389369933)) (lf 9445881521099734106334)) (node (node (lf 52228882882575) (lf 1080983764853276739) (lf 52228882882575) (lf 52228882882575)) (node (lf 14362984647) (lf 1044923633363648520) (lf 14362984647) (lf 14362984647)) (node (lf 66528037642281) (lf 1098987168514752526) (lf 66528037642281) (lf 66528037642281)) (lf 3391773)) (node (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 141303619682330) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279994892218925104) (lf 107763145932836) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3162451))) (node (node (node (lf 9740205152083657228297) (lf 711647910458277904) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 12416622761) (lf 9372026945722454507560) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 675614712372756488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732002875) (lf 8560181070686570725444) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1252030385236410391) (lf 900815587818102830) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 499769) (lf 9372026963314640552008) (lf 499769) (lf 499769)) (node (lf 8523604059) (lf 1044925280483049484) (lf 8523604059) (lf 8523604059)) (lf 3219847)) (node (node (lf 1319057) (lf 6862891436130552741904) (lf 1319057) (lf 1319057)) (node (lf 119310502125765) (lf 141299189956620) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 108861718052886) (lf 7449976939) (lf 7449976939)) (lf 3391789)) (node (node (lf 11879686313) (lf 7527109337371195686940) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 13288128545) (lf 5436416017) (lf 5436416017)) (node (lf 2023635) (lf 9224416962136467374116) (lf 2023635) (lf 2023635)) (lf 3375457))) (node (node (node (lf 42334217707533) (lf 1134986279256350736) (lf 42334217707533) (lf 42334217707533)) (node (lf 1126004373065261234) (lf 9371846805035894243374) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384969) (lf 7231799291609604079624) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084797) (lf 8781713137456840015942) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10330573028833030774806) (lf 918836583665786938) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1515681) (lf 9298140915524447191126) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 1044942872669356044) (lf 17114587295) (lf 17114587295)) (lf 3227913)) (node (node (lf 1491112) (lf 9372026932528314974224) (lf 1491112) (lf 1491112)) (node (lf 8560262138234951729288) (lf 108862456250382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 138554573168844) (lf 9002893895968383074326) (lf 138554573168844) (lf 138554573168844)) (lf 3424567)) (node (node (lf 31339638579237) (lf 9150566931048665137180) (lf 31339638579237) (lf 31339638579237)) (node (lf 1522266157712302146) (lf 16375619700) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16712114357) (lf 130855037943876) (lf 16712114357) (lf 16712114357)) (lf 3178861))) (node (node (node (lf 1216014783430770703) (lf 1144000075715076124) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685107357) (lf 9372062982216054931510) (lf 12685107357) (lf 12685107357)) (node (lf 12765696389844770185298) (lf 137448081276936) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445872513900345000124) (lf 9224444021117626990696) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1270064576834289691) (lf 1144024264971190339) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 11953868503918561476612) (lf 134151224172660) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1826977) (lf 14093533198) (lf 1826977) (lf 1826977)) (lf 3211543)) (node (node (lf 128104984289445) (lf 6198817663272125448220) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114897932) (lf 1044923634303172630) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503521126143666798638) (lf 16509747226) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3293509)) (node (node (lf 12685058213) (lf 6863008537417445982238) (lf 12685058213) (lf 12685058213)) (node (lf 121510330785989) (lf 1126007669787672644) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684412239320891446) (lf 137453047332946) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3162487)))) (node (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 9150566932148176764958) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 1126027460996972648) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 8560181060790966075442) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14295670937) (lf 1080956277062393896) (lf 14295670937) (lf 14295670937)) (node (lf 12819325087) (lf 8855355999663247949896) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 9224479997138087886856) (lf 14832853197) (lf 14832853197)) (lf 2105473)) (node (node (lf 122056529404054) (lf 1144046255204073539) (lf 122056529404054) (lf 122056529404054)) (node (lf 40136939708425) (lf 1098966828892192776) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361844068098088) (lf 1071972167417741326) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359007)) (node (node (lf 16040583343) (lf 9297933718055750565916) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 1157522971775352868) (lf 14966972615) (lf 14966972615)) (node (lf 132507191877809) (lf 129753378816036) (lf 132507191877809) (lf 132507191877809)) (lf 3293523))) (node (node (node (lf 110512261243017) (lf 783705504496336912) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622825) (lf 9297996777246626889772) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 801715503818178568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 67627146502203) (lf 8707809066472044118084) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1252047979033116695) (lf 981880382318731310) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1056817) (lf 9371900864724097204300) (lf 1056817) (lf 1056817)) (node (lf 6376054815) (lf 13153894412) (lf 6376054815) (lf 6376054815)) (lf 3293443)) (node (node (lf 29140078370853) (lf 6862900443329807499280) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 141303082745868) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930667) (lf 134150485868566) (lf 68727060930667) (lf 68727060930667)) (lf 3457327)) (node (node (lf 16174686377) (lf 8043618171436002656284) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 17248698450) (lf 16174948559) (lf 16174948559)) (node (lf 1728691) (lf 108863597101106) (lf 1728691) (lf 1728691)) (lf 3490145))) (node (node (node (lf 9887652997286160605188) (lf 819738698689306648) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4094124085) (lf 9371864822732938641460) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 9002749773083725561864) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366077) (lf 9224444002425929318470) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416393367) (lf 963872580610580538) (lf 12416393367) (lf 12416393367)) (node (lf 2105505) (lf 9372026971011221946454) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 1062964968028782604) (lf 761945) (lf 761945)) (lf 3195149)) (node (node (lf 57727112224777) (lf 6715317487938654404632) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695949) (lf 141303216979982) (lf 1695949) (lf 1695949)) (node (lf 138554371571884) (lf 9002902903167637831702) (lf 138554371571884) (lf 138554371571884)) (lf 3350935)) (node (node (lf 11363464596172608782372) (lf 9372062967922403770396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14698586323) (lf 17248993398) (lf 14698586323) (lf 14698586323)) (node (lf 139104933028053) (lf 115462009143366) (lf 139104933028053) (lf 139104933028053)) (lf 3244399))) (node (node (node (lf 44531361898509) (lf 819741997224189982) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091061) (lf 9298059835337991585850) (lf 16980091061) (lf 16980091061)) (node (lf 14967070931) (lf 9002812823478508863496) (lf 14967070931) (lf 14967070931)) (lf 69827243729007)) (node (node (lf 10478164998020239958042) (lf 1144026463994478659) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 13691846853) (lf 88519812956168) (lf 13691846853) (lf 13691846853)) (node (lf 1810593) (lf 16375513102) (lf 1810593) (lf 1810593)) (lf 3326231)) (node (node (lf 1417261) (lf 6715326497336932417564) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 1071945232067444758) (lf 15906480325) (lf 15906480325)) (node (lf 132507191861423) (lf 1071954575231434778) (lf 132507191861423) (lf 132507191861423)) (lf 3227975)) (node (node (lf 1499191) (lf 7379535385880762466334) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 1157552660871446598) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130743) (lf 135255500439656) (lf 16712130743) (lf 16712130743)) (lf 3309943)))) (node (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639541) (lf 9372062969021915398174) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 1108015261510713452) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812229816) (lf 9224263847445717893170) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116560313417880) (lf 837764093187670060) (lf 116560313417880) (lf 116560313417880)) (node (lf 17114325175) (lf 8855365006862502707272) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 134148203331596) (lf 16980353237) (lf 16980353237)) (lf 1056881)) (node (node (lf 1318945) (lf 1144050653250650179) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 10804641804) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 10066542614) (lf 136905372803241) (lf 136905372803241)) (lf 3195173)) (node (node (lf 7583703085) (lf 6862999529118679597084) (lf 7583703085) (lf 7583703085)) (node (lf 1071978771065200838) (lf 11945787425) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9445818464107209818288) (lf 137449960325156) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3473749))) (node (node (node (lf 109962438312073) (lf 900799095143424016) (lf 109962438312073) (lf 109962438312073)) (node (lf 34638576115739) (lf 9371927868729675431980) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401625) (lf 1044909887320064008) (lf 5973401625) (lf 5973401625)) (node (lf 13946306040904549089338) (lf 9224317900536851087428) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 118209782210711) (lf 981883680853491747) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564849) (lf 9372026966613175435342) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 15838576652) (lf 14967070935) (lf 14967070935)) (lf 3416479)) (node (node (lf 10773132750418740527108) (lf 8043492064049366286352) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107132035269) (lf 141304022384652) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 8560090973405255712790) (lf 68726792233005) (lf 68726792233005)) (lf 3277107)) (node (node (lf 1378131176279400482) (lf 9371783744745506291740) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027432081) (lf 15838576673) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 130853829984306) (lf 68727597867061) (lf 68727597867061)) (lf 3195235))) (node (node (node (lf 25840603766799) (lf 1116976278525206552) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074925) (lf 7822320307239519846454) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 107761266884616) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672121417788) (lf 9224416987425234813010) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7969822190145161576584) (lf 1116994970222878778) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 680003) (lf 9372063002007264231514) (lf 680003) (lf 680003)) (node (lf 729121) (lf 10066509838) (lf 729121) (lf 729121)) (lf 3211535)) (node (node (lf 12416524453) (lf 6862900447727854010392) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 141303753916430) (lf 1679437) (lf 1679437)) (node (lf 62129856929839) (lf 11945787418) (lf 62129856929839) (lf 62129856929839)) (lf 3473729)) (node (node (lf 11363716799950966136868) (lf 6862963501421172195358) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48933972369477) (lf 1157532868319674418) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982617780) (lf 134153707094086) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3408241))) (node (node (node (lf 44531361882121) (lf 981871586225709086) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564735) (lf 8043708259921224646714) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 9076680864566774104072) (lf 1810525) (lf 1810525)) (lf 115457138711704186634747998)) (node (node (lf 1302559) (lf 1135020364117164099) (lf 1302559) (lf 1302559)) (node (lf 12027664488512367419458) (lf 738678858701897736) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105553) (lf 891820483057057806) (lf 2105553) (lf 2105553)) (lf 3473689)) (node (node (lf 130304007577765) (lf 7600770212876601507868) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472298815684) (lf 1125988427595989014) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 131957436039342) (lf 1071964470836232218) (lf 131957436039342) (lf 131957436039342)) (lf 3424585)) (node (node (lf 93696104730989123407855638) (lf 7896044219945569435678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416773) (lf 1157560357452955718) (lf 16443416773) (lf 16443416773)) (node (lf 17114783959) (lf 135255768875116) (lf 17114783959) (lf 17114783959)) (lf 3424633))))) (node (node (node (node (node (lf 141841429446660) (lf 3187075) (lf 141841429446660) (lf 141841429446660)) (node (lf 12819292339) (lf 9371783745845017919518) (lf 12819292339) (lf 12819292339)) (node (lf 65426781003847) (lf 1157559258746617938) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 135256305746036) (lf 2039929) (lf 2039929))) (node (node (lf 96767761850504) (lf 1144001175226703902) (lf 96767761850504) (lf 96767761850504)) (node (lf 4228309023) (lf 8855419042361449857082) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 8560235080896750436360) (lf 6241820749) (lf 6241820749)) (lf 140204578889967)) (node (node (lf 52228882915343) (lf 1117010363385823267) (lf 52228882915343) (lf 52228882915343)) (node (lf 117661570236615) (lf 1157533965012746248) (lf 117661570236615) (lf 117661570236615)) (node (lf 194620672196642) (lf 1126007667169984526) (lf 194620672196642) (lf 194620672196642)) (lf 3277083)) (node (node (lf 129754989985965) (lf 9150296715071022415900) (lf 129754989985965) (lf 129754989985965)) (node (lf 61029271330831) (lf 141300532297754) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129856913457) (lf 1098987168514752538) (lf 62129856913457) (lf 62129856913457)) (lf 3490125))) (node (node (node (lf 9740205143287027277828) (lf 3506559) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416639145) (lf 9371846801737359360040) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 1126030759531855982) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979483) (lf 9076843017243103920178) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47830836387863) (lf 1135001672419401772) (lf 47830836387863) (lf 47830836387863)) (node (lf 516153) (lf 9371900862525073948744) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 11006148620) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 1319071) (lf 6715299469142098378768) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485877768) (lf 270348) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131957033337000) (lf 9224110709665224228886) (lf 131957033337000) (lf 131957033337000)) (lf 3457321)) (node (node (lf 11879702697) (lf 8043600157037493141532) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 13154656324) (lf 7583965261) (lf 7583965261)) (node (lf 2007251) (lf 8781596025174830497828) (lf 2007251) (lf 2007251)) (lf 3359067))) (node (node (node (lf 42332338626565) (lf 1080943082922598416) (lf 42332338626565) (lf 42332338626565)) (node (lf 11585104751533025091610) (lf 9371783754641110941742) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 9126920200) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 8560235114981610897478) (lf 2072701) (lf 2072701))) (node (node (lf 117659959279767) (lf 1144014369366392867) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548449) (lf 9372026969911710318676) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 882803388063301644) (lf 14967038111) (lf 14967038111)) (lf 3383707)) (node (node (lf 12282355881) (lf 8043681215233716191248) (lf 12282355881) (lf 12282355881)) (node (lf 8560262142083443769540) (lf 1056782) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104396091565) (lf 7748515298953851863062) (lf 139104396091565) (lf 139104396091565)) (lf 3424565)) (node (node (lf 12550840499) (lf 8043735265026314502172) (lf 12550840499) (lf 12550840499)) (node (lf 50033618231379) (lf 17248927854) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675405039931916340) (lf 115461874925636) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3178857))) (node (node (node (lf 1216014782356914191) (lf 837755297094647836) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8389107741) (lf 9371900852629469298742) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905947) (lf 130851011411976) (lf 52232909905947) (lf 52232909905947)) (node (lf 139104664527037) (lf 9003083080138081812562) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1270046982769180699) (lf 1080973869248479299) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 97926090784102505085681668) (lf 10805583886) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827033) (lf 11945787406) (lf 1827033) (lf 1827033)) (lf 3457297)) (node (node (lf 12416524425) (lf 8043618169236979400728) (lf 12416524425) (lf 12416524425)) (node (lf 12249124504285802504260) (lf 882787998994300950) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 69826438094895) (lf 15838576666) (lf 69826438094895) (lf 69826438094895)) (lf 3195205)) (node (node (lf 16443154611) (lf 8043564129339985739806) (lf 16443154611) (lf 16443154611)) (node (lf 12544308438262711230546) (lf 945863684692525124) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826975031351) (lf 130855977467986) (lf 69826975031351) (lf 69826975031351)) (lf 3539313)))) (node (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 16577454263) (lf 8043735266125826129950) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038939215151126) (lf 1157554862176436328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 8560172053591711318066) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 936845490254913672) (lf 837761894164414504) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8523341855) (lf 9298239979323086733370) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 9224317867551502254088) (lf 6241755165) (lf 6241755165)) (lf 9445881521099733975230)) (node (node (lf 52231030431767) (lf 1144034160575987779) (lf 52231030431767) (lf 52231030431767)) (node (lf 1646665) (lf 1157552656710696968) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 1126008766681628686) (lf 62129453998121) (lf 62129453998121)) (lf 3440925)) (node (node (lf 11142328850567662002190) (lf 8043537106642709839900) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027448519) (lf 11006148641) (lf 14027448519) (lf 14027448519)) (node (lf 132507192107241) (lf 108862657576996) (lf 132507192107241) (lf 132507192107241)) (lf 3195219))) (node (node (node (lf 79791760605869320014209028) (lf 756683904920084496) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12416622745) (lf 9372080988917983051816) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 74768535617544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727731871803) (lf 9002902928456405270596) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1252047977422454807) (lf 918829986596020270) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 499761) (lf 9298276015816687157320) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 1098968476816801804) (lf 6376087583) (lf 6376087583)) (lf 3227907)) (node (node (lf 303139) (lf 7895909104260166680592) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 115459526115340) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255283307) (lf 115458787917846) (lf 8255283307) (lf 8255283307)) (lf 3506477)) (node (node (lf 11879686289) (lf 7600896313666168111132) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 17248600134) (lf 7583965201) (lf 7583965201)) (node (lf 2023603) (lf 9076897052742051069988) (lf 2023603) (lf 2023603)) (lf 3408225))) (node (node (node (lf 24740957888517) (lf 1134986279256612880) (lf 24740957888517) (lf 24740957888517)) (node (lf 137451705696443) (lf 9372080992216517935150) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 9127018504) (lf 16711885015) (lf 16711885015)) (node (lf 68727732019293) (lf 9224434995226674561094) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84628054252200188107210760) (lf 927843783054745658) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105529) (lf 9371927891819419615318) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 1098986069003108364) (lf 778333) (lf 778333)) (lf 3260681)) (node (node (lf 1491118) (lf 9372062961325334003728) (lf 1491118) (lf 1491118)) (node (lf 8560262142083443769480) (lf 115459526115342) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 138554573168812) (lf 9076680872263355498518) (lf 138554573168812) (lf 138554573168812)) (lf 3506487)) (node (node (lf 33538661834789) (lf 9298140883638609985564) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157846519874) (lf 17248977012) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16980549845) (lf 134153572876356) (lf 16980549845) (lf 16980549845)) (lf 3244397))) (node (node (node (lf 1187857) (lf 774706001822973982) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 9372080996614564446262) (lf 16980091067) (lf 16980091067)) (node (lf 12765696389844770185242) (lf 7231925392399170682888) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 9445872513899808129212) (lf 9076897093423981297774) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 1080976068271767619) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 137449759055994) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 15570108430) (lf 1810649) (lf 1810649)) (lf 3227927)) (node (node (lf 128105521160357) (lf 6346391615862070296604) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027432133) (lf 1157552657650221078) (lf 14027432133) (lf 14027432133)) (node (lf 13503584176538449985582) (lf 16778215450) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342661)) (node (node (lf 16443220149) (lf 7896026205547059920926) (lf 16443220149) (lf 16443220149)) (node (lf 14832804051) (lf 1157562556342026308) (lf 14832804051) (lf 14832804051)) (node (lf 1684415537855774774) (lf 129757942218856) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3211639)))) (node (node (node (node (lf 13745036271621) (lf 3473789) (lf 13745036271621) (lf 13745036271621)) (node (lf 3825655833) (lf 9298140884738121613342) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 1157562558757945448) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554793) (lf 8707755013380910923826) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14295670941) (lf 1116985074618228776) (lf 14295670941) (lf 14295670941)) (node (lf 17114325179) (lf 9298077857433082495048) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 82464848592908) (lf 16980353243) (lf 16980353243)) (lf 1056895)) (node (node (lf 999903581619609750) (lf 1135043453861691427) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 57729796874311) (lf 1157559253780561928) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621357445551554600) (lf 1108000964973576206) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3408159)) (node (node (lf 130854635831471) (lf 6715398554930970476572) (lf 130854635831471) (lf 130854635831471)) (node (lf 16040714439) (lf 1157552658589745188) (lf 16040714439) (lf 16040714439)) (node (lf 132507057856689) (lf 130852890460196) (lf 132507057856689) (lf 132507057856689)) (lf 3342675))) (node (node (node (lf 92369178460297) (lf 810727101253836816) (lf 92369178460297) (lf 92369178460297)) (node (lf 16711622809) (lf 9371783753541599313964) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 882780298318807048) (lf 1777753) (lf 1777753)) (node (lf 13946306041455445885018) (lf 8781596042767016542276) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 100615985504407) (lf 1080959575597277230) (lf 100615985504407) (lf 100615985504407)) (node (lf 96718788214909369626001440) (lf 9372026965513663807564) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 13288128524) (lf 8523604047) (lf 8523604047)) (lf 3318163)) (node (node (lf 10773132750418941878306) (lf 7379409277394614468624) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 128107668906183) (lf 134151224066060) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930637) (lf 135249997512726) (lf 68727060930637) (lf 68727060930637)) (lf 3506479)) (node (node (lf 16174686353) (lf 8855274910680699322396) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 15570108449) (lf 14027448465) (lf 14027448465)) (node (lf 1126035163149123762) (lf 115460666966066) (lf 1126035163149123762) (lf 1126035163149123762)) (lf 3514795))) (node (node (node (lf 9887797112474236461060) (lf 837753098071392280) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4094124077) (lf 9372026952319524274228) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 9076536749378697986056) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658419804) (lf 8781695129655400267858) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 119307280507017) (lf 981886979388497978) (lf 119307280507017) (lf 119307280507017)) (node (lf 9445588753034933305504) (lf 9298276023513268551766) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 1071972167417741324) (lf 761937) (lf 761937)) (lf 3244301)) (node (node (lf 10920940896786848227336) (lf 6862891440528599253016) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1794253) (lf 134151224066062) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 8707809041183276679190) (lf 1957999) (lf 1957999)) (lf 3375425)) (node (node (lf 93091568025198314593337380) (lf 9372080982320913285148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 16778215457) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028021) (lf 127556637229126) (lf 139104933028021) (lf 139104933028021)) (lf 3285391))) (node (node (node (lf 26939175854089) (lf 837756396606275614) (lf 26939175854089) (lf 26939175854089)) (node (lf 12684992669) (lf 9371846811632964010042) (lf 12684992669) (lf 12684992669)) (node (lf 16846151899) (lf 7748515291257270468616) (lf 16846151899) (lf 16846151899)) (lf 69827243728959)) (node (node (lf 10478164998020239958028) (lf 981897974504865859) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14228717765) (lf 725162012505718792) (lf 14228717765) (lf 14228717765)) (node (lf 1777873) (lf 16509747214) (lf 1777873) (lf 1777873)) (lf 3375385)) (node (node (lf 26941055082509) (lf 6862900449926877265948) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906611405) (lf 1098966829831716886) (lf 15906611405) (lf 15906611405)) (node (lf 140203773255855) (lf 891820483057057818) (lf 140203773255855) (lf 140203773255855)) (lf 3260743)) (node (node (lf 31339772796951) (lf 7527109338470707314718) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564368581) (lf 1062958374515998790) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672215) (lf 137454523727976) (lf 140204444672215) (lf 140204444672215)) (lf 3342711)))) (node (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825541145) (lf 9372080983420424912926) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068499) (lf 1157560360003092588) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302006923448) (lf 8560235103986494619698) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14228553880) (lf 918828887084392492) (lf 14228553880) (lf 14228553880)) (node (lf 12819226783) (lf 9371873840927309676616) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 10066509836) (lf 14832803997) (lf 14832803997)) (lf 2105599)) (node (node (lf 270367) (lf 1144052852273938467) (lf 270367) (lf 270367)) (node (lf 57729796874309) (lf 141297310679052) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 882787994900316182) (lf 132506789159081) (lf 132506789159081)) (lf 3260709)) (node (node (lf 3288670225) (lf 7896017197248293535772) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 11946696754) (lf 5436465225) (lf 5436465225)) (node (lf 9445818464106941382832) (lf 7305793448880598712356) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3539285))) (node (node (node (lf 900812294652559497) (lf 918813493921603600) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 67624193450035) (lf 9372026947921477763116) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973385289) (lf 1062924286097981448) (lf 5973385289) (lf 5973385289)) (node (lf 17114833147) (lf 9003083072441500418116) (lf 17114833147) (lf 17114833147))) (node (node (lf 100066162573463) (lf 1116991671687872547) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564833) (lf 9372062995410194464846) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 15972810764) (lf 14967070927) (lf 14967070927)) (lf 3449251)) (node (node (lf 99517413531813) (lf 7896026197850478526480) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455598217) (lf 141297310679054) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788193594314407980) (lf 8707664925995200561174) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3309875)) (node (node (lf 1378133375302656034) (lf 8043681221830785957916) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948553) (lf 15839010924) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 134152364916786) (lf 66528305913909) (lf 66528305913909)) (lf 3228003))) (node (node (node (lf 43432789811215) (lf 1143997876691820568) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074909) (lf 9150485880549023481910) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 108860778528776) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 8781713144053909782610) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 32437673631771) (lf 1135009369000796218) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 9372063014101892137072) (lf 1613893) (lf 1613893)) (node (lf 1056849) (lf 213006) (lf 1056849) (lf 1056849)) (lf 3244303)) (node (node (lf 11342749833) (lf 7379409281792660979736) (lf 11342749833) (lf 11342749833)) (node (lf 44535388872717) (lf 137449758998542) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 13153894426) (lf 69826572574799) (lf 69826572574799)) (lf 3506497)) (node (node (lf 12416622771) (lf 7527046288075924013086) (lf 12416622771) (lf 12416622771)) (node (lf 51132995625029) (lf 1157540564901183538) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 135253218738246) (lf 2023543) (lf 2023543)) (lf 3441009))) (node (node (node (lf 44533509398537) (lf 1080950779504255006) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228341815) (lf 8043735281518988918842) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 7748524298456525225992) (lf 6241869909) (lf 6241869909)) (lf 115457138711704186634747966)) (node (node (lf 17044242358287) (lf 1144027563506122819) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468216364308684866) (lf 9127075848) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1712289) (lf 945863679390810126) (lf 1712289) (lf 1712289)) (lf 3490073)) (node (node (lf 130304812884133) (lf 7822131141761518780444) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 270362) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 1098986069003108378) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3457353)) (node (node (lf 11437512784544570728470) (lf 8043618172535514284062) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9003002018649834406084) (lf 1157562556476244038) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 137454792163436) (lf 17114783927) (lf 17114783927)) (lf 3449251))))) (node (node (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 12282388631) (lf 8043681222930297585694) (lf 12282388631) (lf 12282388631)) (node (lf 47834326425623) (lf 1108000967859552338) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 137455329034356) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 114359947894920) (lf 1144001175226966046) (lf 114359947894920) (lf 114359947894920)) (node (lf 8523341879) (lf 9150566947541339553850) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 8707809033486695284744) (lf 8389369941) (lf 8389369941)) (lf 140204578824415)) (node (node (lf 52231030431771) (lf 1135024762163740707) (lf 52231030431771) (lf 52231030431771)) (node (lf 13826064583) (lf 945844441561317384) (lf 13826064583) (lf 13826064583)) (node (lf 1908841) (lf 1044943972181000206) (lf 1908841) (lf 1908841)) (lf 3293467)) (node (node (lf 129754989961380) (lf 9297870667660967264284) (lf 129754989961380) (lf 129754989961380)) (node (lf 12322920488879407095878) (lf 141302814277658) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 111225898279995991998988336) (lf 1071972167417741338) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3359055))) (node (node (node (lf 9740205152083120300036) (lf 3539327) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12416639129) (lf 9371864816135868874792) (lf 12416639129) (lf 12416639129)) (node (lf 122609976533143) (lf 1126035157578367094) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979451) (lf 9076870038840868192306) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832447000599) (lf 1144008871808360492) (lf 47832447000599) (lf 47832447000599)) (node (lf 516145) (lf 9150548940839411433544) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 882795691481792524) (lf 6376087639) (lf 6376087639)) (lf 3187075)) (node (node (lf 1319069) (lf 7895891089861657165840) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485861384) (lf 1318924) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355079848104) (lf 97866601611286) (lf 136355079848104) (lf 136355079848104)) (lf 3506473)) (node (node (lf 11879702673) (lf 9371765730346996776988) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 13154394180) (lf 5436448785) (lf 5436448785)) (node (lf 2007219) (lf 9076743930354720194596) (lf 2007219) (lf 2007219)) (lf 3490139))) (node (node (node (lf 24740957921293) (lf 1080943082922860560) (lf 24740957921293) (lf 24740957921293)) (node (lf 104466222637234) (lf 7600959373956556062766) (lf 104466222637234) (lf 104466222637234)) (node (lf 8120901657) (lf 82472499068936) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084845) (lf 8781695123058330501190) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1253401) (lf 1144014369366499382) (lf 1253401) (lf 1253401)) (node (lf 2105533) (lf 9372062998708729348180) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 891820483057057804) (lf 17114587343) (lf 17114587343)) (lf 3178761)) (node (node (lf 12215238824) (lf 9371864802941729341456) (lf 12215238824) (lf 12215238824)) (node (lf 7969930299079227113608) (lf 2105358) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057627309) (lf 8707745990788493377558) (lf 132507057627309) (lf 132507057627309)) (lf 3359031)) (node (node (lf 102266796671155) (lf 8043744272225569259548) (lf 102266796671155) (lf 102266796671155)) (node (lf 12470404365078758056002) (lf 16375513121) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1675407238955171892) (lf 127556503011396) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3211625))) (node (node (node (lf 1216014783430656015) (lf 981870486714081308) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12685107381) (lf 9371909859828724056118) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195803) (lf 134149546344456) (lf 67626341195803) (lf 67626341195803)) (node (lf 139104664395965) (lf 9076870056433054236754) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1270064574955225115) (lf 1117002666804314147) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 11953832472922519257092) (lf 141302814277665) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1827025) (lf 13153894414) (lf 1827025) (lf 1827025)) (lf 3490065)) (node (node (lf 15637881001) (lf 9372026936926361485336) (lf 15637881001) (lf 15637881001)) (node (lf 12249052440094493409292) (lf 1157533965952270358) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 13503584177088541573198) (lf 15972810778) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3227973)) (node (node (lf 12416622757) (lf 6862999530218191224862) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230532) (lf 1157552660737228868) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1684415537923154006) (lf 134154512400466) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3178869)))) (node (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 16577388695) (lf 8043744273325080887326) (lf 16577388695) (lf 16577388695)) (node (lf 103367511432038939215052822) (lf 1157559260223012968) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 8781532982476628590642) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147990681) (lf 900812289283219496) (lf 12147990681) (lf 12147990681)) (node (lf 12819325111) (lf 9372026955618059157562) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 9224416946743304585224) (lf 8389369885) (lf 8389369885)) (lf 9445881521099197104318)) (node (node (lf 86441664369572614550765582) (lf 1117024657037197379) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 48933166964805) (lf 1157554855733985288) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 1044950569250865166) (lf 66527500509225) (lf 66527500509225)) (lf 3473693)) (node (node (lf 11142328850567662002190) (lf 6862963500321660567580) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16040730831) (lf 11007172644) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107217) (lf 115459727441956) (lf 132507192107217) (lf 132507192107217)) (lf 3227987))) (node (node (node (lf 110511187435657) (lf 756683906732064784) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711622837) (lf 9371765739143089799212) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 738665108095467528) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243630651) (lf 9076689904751377694788) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10256777044239291973655) (lf 927837185984978990) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 466993) (lf 9372062992111659581512) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 1107975676205760524) (lf 6376054863) (lf 6376054863)) (lf 3252619)) (node (node (lf 417827) (lf 8043483056850111528976) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 141301337702412) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 129752439291926) (lf 8255299691) (lf 8255299691)) (lf 3522861)) (node (node (lf 16174686381) (lf 7822257242551085383708) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 14093533217) (lf 14027448525) (lf 14027448525)) (node (lf 2056403) (lf 9224480012531250675748) (lf 2056403) (lf 2056403)) (lf 3440993))) (node (node (node (lf 42333143932933) (lf 1143993478645571600) (lf 42333143932933) (lf 42333143932933)) (node (lf 137451571470514) (lf 9371765743541136310324) (lf 137451571470514) (lf 137451571470514)) (node (lf 14564384921) (lf 90169080578056) (lf 14564384921) (lf 14564384921)) (node (lf 68727732019261) (lf 9003083073541012045894) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330573028833030774792) (lf 954865381221621818) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1450145) (lf 9150666042126304673878) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 1107993268392067084) (lf 778329) (lf 778329)) (lf 3293449)) (node (node (lf 1384489) (lf 9372080975723843518480) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 141302814277646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957301805228) (lf 9224254824853300346902) (lf 131957301805228) (lf 131957301805228)) (lf 3391803)) (node (node (lf 64324987412517) (lf 9371927859933582409756) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 16509747233) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549813) (lf 135253084520516) (lf 16980549813) (lf 16980549813)) (lf 3309933))) (node (node (node (lf 9346855575561) (lf 783713201077731358) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 8043681238323460374586) (lf 12685058221) (lf 12685058221)) (node (lf 14832853203) (lf 7305712368694143107080) (lf 14832853203) (lf 14832853203)) (lf 9445872510601273245884)) (node (node (lf 33537051025421) (lf 1117004865827602499) (lf 33537051025421) (lf 33537051025421)) (node (lf 116561924391109) (lf 88519812939784) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810641) (lf 15838576654) (lf 1810641) (lf 1810641)) (lf 3277079)) (node (node (lf 128104447385737) (lf 6420178592157042720796) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906513101) (lf 1062938032812687382) (lf 15906513101) (lf 15906513101)) (node (lf 140203907735759) (lf 882803388063301658) (lf 140203907735759) (lf 140203907735759)) (lf 3162439)) (node (node (lf 16443154597) (lf 8043600158137004769310) (lf 16443154597) (lf 16443154597)) (node (lf 14295916741) (lf 945864784204152902) (lf 14295916741) (lf 14295916741)) (node (lf 17114800375) (lf 130857453863016) (lf 17114800375) (lf 17114800375)) (lf 3252619)))) (node (node (node (node (lf 40133315338245) (lf 3506557) (lf 40133315338245) (lf 40133315338245)) (node (lf 8120639543) (lf 9371927861033094037534) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 1157555961956515948) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 9002902918560800620594) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12080873624) (lf 1144006672785104936) (lf 12080873624) (lf 12080873624)) (node (lf 12819292335) (lf 9371864833728054919240) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 114700) (lf 14832853149) (lf 14832853149)) (lf 1056893)) (node (node (lf 122058542678175) (lf 1135043453861691459) (lf 122058542678175) (lf 122058542678175)) (node (lf 57730333745223) (lf 1107974028146950152) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621361843598065704) (lf 1126015363751493646) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3490079)) (node (node (lf 3288719377) (lf 6862972507520915324956) (lf 3288719377) (lf 3288719377)) (node (lf 16040845519) (lf 1157554857613033508) (lf 16040845519) (lf 16040845519)) (node (lf 9445818464107210014928) (lf 134151425392676) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3391829))) (node (node (node (lf 109961364504713) (lf 810727102260609040) (lf 109961364504713) (lf 109961364504713)) (node (lf 1531963) (lf 9371864818334892130348) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 891787497707765768) (lf 5973401685) (lf 5973401685)) (node (lf 13946306041455445884986) (lf 9002956971651933814852) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 118208171548823) (lf 1135002771931029550) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 9372062994310682837068) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 14093533196) (lf 6375989279) (lf 6375989279)) (lf 3326211)) (node (node (lf 10773096719422698307588) (lf 7526983229984559317008) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119310502125705) (lf 141303619682316) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930605) (lf 137449020801046) (lf 68727060930605) (lf 68727060930605)) (lf 3162419)) (node (node (lf 1466419) (lf 9150422815860589019164) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 15570575464) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 127555295051826) (lf 2007157) (lf 2007157)) (lf 3539297))) (node (node (node (lf 9887797121270329483268) (lf 1080947480969371672) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4094124061) (lf 9372080995515052818484) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 9224110701968642834440) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419772) (lf 9003056058540317540434) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416393353) (lf 1080966172667043898) (lf 12416393353) (lf 12416393353)) (node (lf 565315) (lf 9372081014206750490710) (lf 565315) (lf 565315)) (node (lf 729169) (lf 1108000964973576204) (lf 729169) (lf 729169)) (lf 3293453)) (node (node (lf 89464347826477860678565896) (lf 7895909108658213191704) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1794255) (lf 141303619682318) (lf 1794255) (lf 1794255)) (node (lf 69826572574827) (lf 8781596017478249103382) (lf 69826572574827) (lf 69826572574827)) (lf 3408193)) (node (node (lf 11363716799950966136882) (lf 6862945487022662680606) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119861130461395) (lf 16778535034) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641074869) (lf 129755660517446) (lf 136905641074869) (lf 136905641074869)) (lf 3309935))) (node (node (node (lf 44531361898505) (lf 927828389891956766) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091053) (lf 8043699252721969889338) (lf 16980091053) (lf 16980091053)) (node (lf 16846119123) (lf 8560172030501967134728) (lf 16846119123) (lf 16846119123)) (lf 69827243663423)) (node (node (lf 14832607389) (lf 1080977167783411779) (lf 14832607389) (lf 14832607389)) (node (lf 14228750533) (lf 1157507576733286408) (lf 14228750533) (lf 14228750533)) (node (lf 2105561) (lf 16778215438) (lf 2105561) (lf 2105561)) (lf 3408153)) (node (node (lf 59926403915789) (lf 7379409283991684235292) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 1157559254720086038) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654084813006) (lf 945863679390810138) (lf 139654084813006) (lf 139654084813006)) (lf 3293511)) (node (node (lf 65424633258007) (lf 7600896314765679738910) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 1157554859894734918) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672183) (lf 130857722298476) (lf 140204444672183) (lf 140204444672183)) (lf 3375481)))) (node (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639529) (lf 9371765736944066543656) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631447) (lf 1126029660020228204) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854496202495295672) (lf 8781596032871411892274) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14228553884) (lf 927836086473351212) (lf 14228553884) (lf 14228553884)) (node (lf 17114325167) (lf 7896161336625625464904) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 882787994900283404) (lf 16980353229) (lf 16980353229)) (lf 2105597)) (node (node (lf 270365) (lf 1144052852273938499) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 17247191052) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 1071939182068449302) (lf 136904835670185) (lf 136904835670185)) (lf 3309861)) (node (node (lf 7583703081) (lf 8043591149838238384156) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 11946434610) (lf 7583965263) (lf 7583965263)) (node (lf 9445818463007429755056) (lf 8560172045895129923620) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3359063))) (node (node (node (lf 900812294652559497) (lf 927820693310300176) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 67624193450011) (lf 9372080991117006307372) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901717) (lf 1098953083653816328) (lf 8120901717) (lf 8120901717)) (node (lf 16980599003) (lf 9076870048736472842308) (lf 16980599003) (lf 16980599003))) (node (node (lf 117658348617879) (lf 837769590745808950) (lf 117658348617879) (lf 117658348617879)) (node (lf 2105535) (lf 9372081009808703979598) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 16375513100) (lf 14967070879) (lf 14967070879)) (lf 3482023)) (node (node (lf 11544101029) (lf 9371765723749927010320) (lf 11544101029) (lf 11544101029)) (node (lf 128107668906181) (lf 17247191054) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429734148749316948012) (lf 9002812831175090257942) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3326259)) (node (node (lf 1378133375436873762) (lf 8043699236229295472668) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027399313) (lf 17248911468) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 135251876560946) (lf 68727329169461) (lf 68727329169461)) (lf 3260771))) (node (node (node (lf 43433863553039) (lf 1143997876692082712) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107765) (lf 9371846809433940754486) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278171) (lf 115457848393736) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245805) (lf 9003074072938827055186) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 50029859676187) (lf 1144016568389681187) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734412161093) (lf 9372081028500401651824) (lf 46734412161093) (lf 46734412161093)) (node (lf 663585) (lf 11006148622) (lf 663585) (lf 663585)) (lf 3375377)) (node (node (lf 15637749925) (lf 7895918115857467949080) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 10066599958) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826572574767) (lf 13288128538) (lf 69826572574767) (lf 69826572574767)) (lf 3522881)) (node (node (lf 103915996995749) (lf 7895981169550786134046) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327672045651) (lf 1157552659529269298) (lf 64327672045651) (lf 64327672045651)) (node (lf 69827109511255) (lf 137452242026566) (lf 69827109511255) (lf 69827109511255)) (lf 3457393))) (node (node (node (lf 82209907429036952849072140) (lf 1116979577059827742) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341807) (lf 8043744288718243676218) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 8781541966586139164680) (lf 6241869901) (lf 6241869901)) (lf 115457138711704186634616894)) (node (node (lf 34636696870935) (lf 963886874261880867) (lf 34636696870935) (lf 34636696870935)) (node (lf 1468220762355195970) (lf 17248092168) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9445732885817342951584) (lf 1071964470836232206) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522841)) (node (node (lf 103365905588388) (lf 7895918118056491204636) (lf 103365905588388) (lf 103365905588388)) (node (lf 44535523106831) (lf 1318938) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654017433774) (lf 1107993268392067098) (lf 139654017433774) (lf 139654017433774)) (lf 3490121)) (node (node (lf 12416639155) (lf 8855274911780210950174) (lf 12416639155) (lf 12416639155)) (node (lf 1761367) (lf 1157552661676752978) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 134156391448686) (lf 16577650871) (lf 16577650871)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p31638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29b434984f709e213a42a583e51e62134c26b8439087e110c2238a6714ca297c4b182ed07fa16dc04889a704ca168432e842d101e034435d8f3f0fb624fc0d0858a9e630f94351869f0a961a743508a6b14da13dc2788f310b6e16e4532837307f93cc60ea85310d3a1a8453586a314d21a7c536869309f60b4c1688f31134e123c13284df0cba0abc10f8221101e287c4b186bb0fb6162c1d483ad14be24fc019808c9e631a8c0ea85310d3a1a845358a690d263cc430987f90ff6200435d86bd0d82203c3ee86fd1e76258c09080cf00263cfc49f8f3d83420eb42c54f3b8d3e1a7453686930122023c5328a4f090e3ce612f865c9e63088410d8963011e293a26fc265091e184c32e87f90807204440743e58d3a1a845358403143e087c1e1869f03aa29b434983e514ca3cc479c8f3b0c2616ec52784df1e7a3cfc49f801b1e83024c4b14f3f89f60b4c168808c9e7b1a8c35085231619137e34e86a314d2067c3508a6b043e075429886930026055c39187250d7a1afc3ee86fb0b16137c1d483ad019e297c49f802f12c53cee349869f0d3a29b43508a6b03aa0f0c2018a1f043e0f94532843907a2299a79cc69d0d4629a40cf86a114d6087c0ea85310d2613ec16982d10ff61ffc35e86bf0fba1c942c58157075a004c046893e87cb16e421f84870c260f946d387f89e63100c351869f0a960d6c2a6817303aa1a7446286a114d629b44638a651e6a0fc41f78c0f17ce16ec0088f3105d53cd635086a30a453cc63b686b902753cbe38f87458f521daa201c6a30d3e153434e86a114d629b416685a50b661d120eac1d50b4a100a3a2cee90e89100e201869d0d4229ac34f86a314d2142c50f82cd0a9a3ba434e86a114d61a7c53687459e62293a201c5b303ab1a743518a690d4229ac2848a5f0a16287c28385310d3e29b434982d1059a100c79a81b70a9a152c79782ed14ca16e42438f3702e204c409e8a4f04be086c0ea865d0e8a1ff44094f378d3a1a8453586a314d2142452f850b143e00cc776809c9e5f1a743508a6b0d3e29b427b84f107fa3cba37fc6c30dfd3cd6201869d0d4629a43508a6b0a12297c2858a1f0a621a7c5368693059a15342a58ee9149e16ec12f8f3505ba0bb4532843f090e197440986bd0f320f9a79ac69d0d4229ac3518a690a12297c2858a1f0a0e13ec27b84f107fa0d3c019809c88071a8c298869f0a960d6c751869d0d4229ac3518a690a12297c2858a1f09f6141c27b834f0066258c2238221006224fc09180130b6e1a7c536869309e20b4c16384030ba2293c12f80cf0dee1aec407865d091e3cce07c89a688071a743508a6b088e08843518a69075a068409185b70a121a7c53688c70d26299424380cf0dee1be437e86bb0d7a1b043cb86e30f5e20041f383e501061384307800f05ce100c2f68763100a1faa798c5bb17993cbe53285b917993cb61e68791800a1e443ea86b08d8f20143634f2b88460c2a794c69d098e13fa793c49701f13c9614981169327146c30f426384c6096412a899284c7263c13189b89e2f0edc78b4f059e0a03d2784c4e90d3a3c22791c2bf09d2045a77fc4e11dfe0f9a790c4e10cfe206c3d54f1f8e86076a78ec12704d60a3c16a4f1b87f6027278cc1a303093c5e17683469e2b114417b459f8d460ef42cf4f138d46167a788c49109260bda787c75705693c362c1856a9dfb3bf415a4f0b827a05c2784c57907353a4636187b68dd73a443754f078d7a1fea782c4e10e1620443d64f038eae1cae408872a9e03049c25080f89dff1eb46d3c8110f2d1ece36087b309c136866d084071b4d1e163da87849dfb1d5440dc81d10351c063808efb900e1baa77cc8110e853bde15a874310221d5a77ac0eb0f1f1e3c381c7ef0e053bce1208db09de310fc1f34eef8a3e187a776c1ab04de04f40bf4eeb81ea076c38687fd0e893ba609e826f03e1044609281109dcf0bb41a74ee597422e7416a4ee383ce056c0a04ee1812e027c22a8eda9dbf078c04b4edd8252116406d4edb8252036a76cced50ee53b5e1328ed09dab1fbc36e4ed387de374a341c6950d053b4634b848f056a03d43ab8ecf90221c2a766c69b0b123b2e15a87df0fc21d6a29ec6970d3614f2764c78f1d8f1fbc4044ec5903a1e7a3c3c81d0f0d1f2e40287ca9d8707bc0a14ec18f761412377c7d50ddd3afe2348eae9d7b13ec16982d101111dde3d487768d5b1ab40024ebb9d021c0a75cc0050d671ad43594eb78d560b643b883009d6b0b6c75646db900e1b6a759c42301893abe16d8eae9d631a8c34e85769d5f1014756c301079a3aae3b888070f193aa61758ea78ec61a9c352c6a500091c8629585048d731ae43904ea5979a0f845d44ea38d461a7c74b4ea185b60f2a74fce7d0f1539ee0028e7b02751e4e3d487928f7f1efc2824e9d8a0a0f2c3dfc7bf1d371f543c84e99865a148274bc3730a953a5616d83cd037e3a4e3c987a90e793a4640387389d07141474181be9d1f1efc2824e8d8e6e3a2e40287189d133a1c74185049d0f073c0de46d1900a1b42742c3ef013d3a0e3df873b8faa1cea740c7ef0d5939fe1f782f69cfb20143b14e7b8e3220143524e798f7639de40387708d5f1abc3dec7bd0a0939d63f787bc9ce714ac5df41b9825e06e2738c12f03750f1e16d83c69cdf13ec27b83030689) (ReplayFast.packedGroup 6 0x2dc45f082cd057e084460e81f702192ba606880c0956705740a04a6b83aa0c7c53546b589ae1a8c3508ae90a461484186896316561ad452f8be9152f1f74533c6a30d3e1a745338ab315bd1ad626b86b503de2a5c5df46b58b4a168c16b814f0d421a7c2ed83d90d6a2c3c6008c2100160ba43b186a70f160f2c2348b888d6b0b5c09784d70d461a7c34e8361160a0044174876b0d6a1c7c6068136960b0b441638b0516452cae2d384d717c22cac5ed4c0d8a7214ec56f4b2b86c22caa59bc08d12952ba626b8963166e2ba460c81ef152f303429a8a9698331a7c34e8141181a14d429c87dd147d3036351869f0d3a2b7c3ee8a6695d313ec27b834f0d461a8434e8ae9181a2b745558bf78a1e28aa59bc2d1058e0b340b881ef160b06140a14ae989f613dc1a786a10d3a30345f48b0f063e2abc512c50b14492ade00f8b0c956b1a8434f869d15c2178c56b4ab38a7228fa54bc69f0d3a1a8c56f84fb05a60b44163808d0312253c51f804b0a722cca533c6a30d3a299a535c31317e529a635186a10a521a7456e896714562aac28780211619299e29a853b1479299635186a109f613dc1a3852094a70fec17b4a4f841e180a51bc34305e51ba635186a102d2148a361c6c30dd1289e00d8b0c89af135c51389630fb9289e4b1869d0d3e2ae43518ab5146e14dc5df42fb85f639e428249c1823e3baa26bc96305a20b1c0c284d6928f111c06744d789ae1a743518ab512c61a7c55c8a370a6e3b0c60c44d78d3a1a8455b86a3156a293c2848a970a16289c530894712c61a7c55c85bb0b72294c559813d146e135c4e04a6189f60b4c16880310119293e5278a5f8d421a8c0af8522949f0b1c4b182d10d3a1a8c55a869f1572303429b8185146d28be3dc8504938302544e04a1f8e16204437b49a78d7e1f7a4b1c69f0d46152a3eec2d1058e060226bc537008e2cca0eacb0516060c4458641bb8fc21df2086c69d0d4629a40dd8a5f07521a8453585090d3e29b45748a2f0a6e1a4c0cd858b0fbe1afc3d8875b0fba1af437c8a1f03aa30642dd8a4f14c2258c110812109ae110c04a80cb021a269a530c4d70d3a1a8c53486a114d606ec52f85090886075434f8a6d0d260b441638a6514c2024c527825f0436184c3fc81890d7604c478f4a6189ae1a743508a6b0d3e29845364a65943e135c34e86a314d21a8453581d50d3e29b45178537183229862dd8a64943f1a8c35081bb0a421a743518a690d4229ac0dd8a5f0a12075434f8a6d09f613c4606853514c2287c1bd4a658126293a50fc3fb09af06ec17a869d14ca13c427d81d50d3a1a7c53686a314d206ec52f84d71e7d24fe35186a10a41135e29a82df17d106ee34e81bb14c2135c00984fb05a60b440468b37127d06ee0ea84fb09e23cec34e86a314d21a8453581bb143e142c10f81d50d3e29b434984fb09e229942dc843f090e184c3fc86bb0f2e0f9c16e837a8377135c00981d50d421a7c27d84f705a20b3479b8f43183206ec283834f02e20bb40f785da83773cdc0ea8f4318320d6c27d84f1181a3cec26b830d03aa1a7446288c70d421a7c27b84e90bb607242d085a50b4e30746008be103761cdc35387631e8a2fa41968bf7085610145334f4580160b9a7a1c1d50d3a1a84535869f14da13ec27885b914ca3cee176837a9e6f1a7c34e8a6d0d4629a429b8a2f15d3075416882c70309135e0ea869d0d4229ac3518a690d3e29b427d84f705a20b3426b85070a16287c5748b0f069e05c429b8535145e298409e82ed149e176c2dd8b1495d31a743518a690d4229ac26b850b143e00c449f8ae9166e2982799c6bb0f020da259bc69d0d4629a434f8a6d0a6a075416882c71666012c0c28a2e95d31a743518a690d4229ac26b850b143e00c449f81d509f613c416982c706f60bb45748f37145e011c7994ae98d3e1a7453686a114d629942dc81d50d4629a416882c716662cdc29b85db1e6228ba4f8c0830ff71b8c35e86f9019d0436050869f0d3a29b434984e905a60afc247826509c20ad4086811513e1135e0ea869d0d4629a434f8a6d09f613c43fd853514c23cec57484d706f53cee34e86a314d21a7c5368537145e07543508a6b05a20b1c10f821b143e293c798c13d03112ba634e86a114d6299434f8a6d0b721a8c53487fb0a6e28bc0ea82d1058e2ba45868b150bb6062409e852295d31a743508a6b14ca10fc34f8a6d0b721a4c30987ff0d7e1c943518a690ff614d45308537145e075427d84f105a20b1c79d837b03120d0c0988c0f02ae176c09e8a1e8ff7075434e86a114d61a8c534869f14da1a4c5878c0d06863cec7a187dd0d7a1fec7988ae914ca16e421f861295d31a743508a6b03aa2c3c7988c0d06720d0c3518a691e763d0c3ee86bd0e462fa45fb830d118e0f645748439088e258c0198a1f02ae004417f82e91e8339f43b74f31843e088450f803312c52ba60ea8b0f181a0d0c34e86a314d23cec7a187dd0d7a1fec37c8ae90d4229ac34f8a6d0d26184c30885bb1e62293c0668f409e87075434e86a314d21a4c27d84f10b160e9479fc37b14c13cee0cf81a1143e00c449f4f31814217740ea869d09ee13a4606833917ee10c42058a6689af075434e86a314d21a7c53682ed14c214d4587834318190f96310824c83ab0754298869d0d4229ac3518a690d3e)) (q (ReplayFast.packedGroup 6 0x1a7c533407184ca123c34984f109d216dc2d28af8807f1a7435182d1058e00fc038817f147901c634f869d0d462b7c247811f00e21aec3858a2509f60b4c168804703b500fe34f86a3007e2b6c2a5403f807e01c435d87970d3e1a743518adf091e1a8456e84fb09e201dc1bd82dd05da2b142dc8ef080ef1a74351869f15be01c435d84d70e16123c08f82d1058e28940288185147900fe03886bb101e1e5c34f869d0d462b7c132848f0d422b7434984fb09e22aac221803f158a16e432e853105ea0dec26b82df07cd00fe03b813100e21aec3a1870b0d3e1a743518adf04ca123c08f86a115ba13ec16982d1144a02d452a803f03b702244a5403f8d461a740368047007e28f205ac5bb0436076a01fc13d012600fa03bc0710d761c2c34f869d0d462b7c247811f0d422b7427d82d305a202344a580b5158a0d9c2dd8a55144a011c51e813d00ee024c53440778d3a1a8c27d82d105a602344a5869f15be123c08f80710d761c2c512804909ae02d456284f700ee3b9a1b3c6a30d3a01c435d80b5158a203c385869f15be099424786930cb2197429886210d3a1a8c27d82d105a602344a5869f15be0994247811f09e213a451280f30092135c1bd83fb07de11e4602846915b102d634e86a309f60b44169808d1296203c3cb870b0d3e2b7c132848f023e1a8456e869309e216e421f865d0a6228941f3804905ba0dec26b40778d3a1a8c27d82d105a602344a580710d761e0434f8adf091e01dc16e82ed09ae01241d3836680ef1a7435184fb05a20b4c046894b00e21aec407870b0d3e2b7c132848f0d422b7434984f10a4601cc0238049147a135c09e837b14aa14c43744073823e03d2038c69d0d46047c3508add0dee01c44b384470442032a038c071160a2e22038c69d0d4613ec16982d100e2252c068808c80e31a7435086a315ba289c56984390f5a1c5434f8adf091e047c3498071054a085c08680b501a2286425984e1021e01dc0398af080e31fe434e86a300e229543508add144e2b4c21c89c10eae1a7c56f8265023e1a4c16382bf056a2c1430785e3021a02d450c8281151e070412349c18d461a74157819d033228ac51e869d0d421a8c56e8693160a03444e08612944f1a74351807114aa1fe43ab869f15be099408f86a115ba1a4c27d82d305a202dc05c8a19021a085c14282b5160a0344049808d158a252c21f819d0332184c5158a3d1383141c51340718eae1c5437b869f0d3a1a8c56f8265023e1a8456e869309f60b4c16885bb04362e0c4b389c1099e10e42218ad315562e2405b80b91432043414282b50112252c58e86a30d3a13dc16682a7033a01c4515810f0066286405b8eda963b1a7435186a115ba27042218aab08722b4c26786f71706259c10d87570e2a1a7c56f8265023e1a4c58e80b7017228640868285056a043c0ce8075145600cc57849c18d3a1a843518add04361a7c56f85bb0d261fe430986f71706259c4e0869f0d3a1a8c56f86a115ba16ec5c28b8996ee2b6c1e54b858d3a1a8c27d82d305a20344046894b00922b6c26b49c18a0e1a7435086a315ba086c34f8adf0b76099424782d1059a2c744e080d102622bc40b8815314552e0e10d811f088e032a5b8c6fb0e4b1f8439246b582421ad23acc2b5019a1d6437cc7fd0df12cfe3ac82b494cf135c2a88a67177d2cce78182b496571a8c34e84fb1e1215f24f8c12113e12c8e37c87fd0dc52c1634f869d0d462b7c3508add0b7216ec562809314a91d1e40e874695f311e4310865895b71a8c34e84fb09e20b4c16882c706aa0d4c56c808901f23c8c55d894b13a2286402e80df167d2ade110860f019e2004554c7b50df92a5e5d48bad06222ee2535c50d156d299605c8eda944b099407a46e98b763ce20eaca6b03aa2f8c18d8be68dcb1a8434f869d09f613dc27483d91d461b942dc86e9068e2f342ed8a65152e16842d28a27085628945f98be7161a30445ff8313080a2aa2374c6e50b723a8c1ec84fb09ee1ba41a28bcd0d421a7c2ed8a971dda3af401c4abd8d82048437e80ce952f1a8c34f854c944b1a8c34e8a250a122fda512c6a30d3a28945554a2785a20b347854a1b8a16289a372c6e514351c4e38987aa94370f644e9c4f105a60b1c07c8098929b13843f6c6f90ffa1eba3ddc3d901311b96350869d1d46258c3b189d30dca286c3f684e905a60afc06881148dcb1a8434e84fb05a60b443dd8353167e2af4044805d12991afe35f86e48fdb1a8434e84f709f60d1c55787bb17062e141898af88f771a8434e82d306aa2b6c79180df14351d8e27882d3058e03e2389c81d0e251ad60678a1f01e91aae39c86a7900e1fb2314c2d31e4602f21e5c3cb0d3e1a842ed81e503de18a40e48a530d6a1a8c34e85a10b46152c3b18be9183a2c146108b9705ae1ba40688011161e1f747378577182e14bc28287b90f761a9c35587190fda04e40a7814b07fe07cc2f647dd85a63c8c05f47638d461a7c1e586a10a96176c0f78a9709ad0f2e4b183ca8c6709047414629825a04bc5c943cb89ae294c35a85a70796299c2e88ab30fb90f2e1f883d917d230045f082d7025e168460e8b0501a2168c6108b0f061a2c8c17487630d4e1cdc3c587b907920f2c28283ff0c6618a455a81be9647003c5994b0f89f60b4c1688089006d1ac63588004960b) (ReplayFast.packedGroup 6 0x1a7c34e86a115c22ac4284893f161a00bc57380b5181e2e541d4844300ee0be4192877d0fc21bec3bf87b50eba1a4c16984fb09d20b4415f821b03a2033c4b480d102322db450e810901120ad40d0894e843f1a7c34e8ab1005e1a8435182d309f60b4416680130116253c00f8a2d0a4205c2017c69f0d3a1a84570803f05a613ec168802f0116253c10f840f156224fc28486c1169d103e169807709d20afc2948303022e297c34f869d081e087c27d82d105a600bc045894f016a1a84570803f143a0314107862900de016c5268145145a142c598452994be01dc294840f0d3a1a7c27d82d105a600bc045894f016a1a845708abf061602dc2148a1d00ba18a65ab8b4f0c0e2d6a294c69f0d3a103c10f84fb05a20b4c017808b129e01dc4b4801d00362ac451687dd060615f40a28628881f087c34e869f09f60b44169802f0116253c091807705f213dc27482cd057e036c08c8969143a007400d8ab1145a103c1818abf0afa017459e80a3028a29b2207c69f0d3a1a845708447044202d456b80a509662ddc06586f5103a1e7c207860714be2db221ccb03016a2c5434f869d09ee13c458483fd07c22b2210fcaff005f04c434f869d0d422b8401f80130872067c2948031005e28b44b4850b043e1aec090844716e2033a294c69f0d3a1a84570803f0a52142c0ae8a2c8e531a7c34e84fb09e214c43b1837b13aa012455c45298d3a1a7c4a7812308721c2c0cf801302621a84570803f0d2614a42aa85890fbe1f943f087610df61ca435d8a2d006625a411089468d77087c0ab452985a20afc0ae8195029110e675e83e382ba00e203bc69d0d3e13ec16882d30a52022c4a786a30d421d0c21c83e300ee14821f1c2d1057e1a7434f84fb05a614a4045894f09d20e6c0ca857c80ef1a8c34e869f09f60b4416985290116253c3a184390d761a84291850705ba00fc1d681a102462b8434984f709d215545958589028a1f7c53687e1042e01dc3ff86fb0f363c5c564843f0c22184c2ee8ab50b7a10c42158a5701420f0c06583e312d2122404789d48e8713ec29484f70e86297c1a647438d3a1a7c27d82d105a614a4045894f0d422b8401f8ab10a1224fc5a78b0d0d8301bc59846bb8d3a1a7c27d85290d461a8427b8347156214840ea45298d3e1a743508ae1007e004c29485090a162ac4516819f006600c44b4894f0442111c1d689f10d3a1a7c01f86a115c214a42858a2d02ba00fc34e869f0d422b8429485091562142c5168031129e00cc27d84f70a0e0d144e9869f0d3a0b4416382ed1572012c0bf8a3e8a531a7c34e86a115c214a436085290d761a7434f8ebd129e048c00987430f6a1bf43508ae10eae28b4019894712d11d5e0a78f348e871a7434f85290d76067c00986a115c21c9c0b48a2d043e0552385c69f0d3a00fc16984fb05a21c2a35dc529033e00fc34f869d0d260b4c27d82d1169e2fcc3c086bb0b121c2e1d68089129d1aee009869f0d3a1f7c3f086bb12d203443a146bb8df61ffc5738bf30d3e1a743508ae10d2613dc2748221088e184406685dd08160284385419f807e1a7c34e819f034228b4018894e8a531a7c34e85290eae1aea3c0c69f0d3a13ec274855507060e6c55f4757818e2c3a294c6a30d421d0c0b485288e871a7c34e84e9057e0b4c08c8a1d169e2db438ac0fd170d15f634f869d157e00fc52685610d3e1a7455f86a3149a15f402f8b528dcf1ed4373471183420eb403f470b88622b5a362c94f143628b2360c21f044228b435ec03312d11aee068896889af0fec17a43cb94da180c0ed40b58b4e0f2c34f869d05a613c427482c7057e0d54123811701f22a4405a89d4887300fc34f869d09f613dc16882cd02e20d345168a6b15610e762478a25073a19721f2c32f05e5076e34f869d156a076c56b439d902e0d9e3da871083b7029c5bc407180e2273c4dd80e3131101c60388a0501be2a2a086cb8117b209045d040b58d3a01c45c0408d9d96162a03dc32f007101c607080dd142d00fe16384f105a61a74351803f01f2274201fc03f01421a8c34e84e905a60afc08a8a1900e22b6406f84ad163e02344b3869d0d421a8c56e8221088e1a7c56f8265091e047c34984fb05a60b44079870b0d761bdc3d680cf09c2004c03d8b36811b1a7435182bf09d200fc05082d3022a286425680df0d3e2b7c132848f023e0b1c58280f317161c2436287a508da18843168a8f0b4e092a038c69f0d3a1a8c56f8265091e047c04680b512ce2c140798b8b0e221b0440b8070816b023434e86a3057e13a401f80a105a6045450c869f15be1a8456e84f7014a028c569810d016a076c56240b58442111c132848f023e1a8434f8693059a0afc1ec85b9171603cc2ed81e50e1602d4108408d8d3a1a8c15f84e9007e0284169811514320b1c08080dd151e0d9c56283e501190d9e34e86a3057e13a401f80a105a6045450c836712ce03f4582835507962d5a1b3c69d0d460afc274803f01420b4c08a8a1909ee02940518ad3021a076e1e785ff085902d635d85dd0ff2183a046c69f0d3a1a8c56f8265091e047c3508add0d2613ec16982d10b7210fc32c880f1026205c35d86bd0d821bdc3d687990e2213841f38a2506ba135c1a88abb07420e744a58aab011a298401780131456259c10f80ce80ef0b1c168817f0d46))) (q (q (ReplayFast.packedGroup 6 0x1d863508eee85c70b5c17142eb85ae0baa309c6990c25184634c861081e7047c079467f8d2a19fa340c6950d0119ee34a867a8cfb1a5433e42e585ae0b92174c2d705d10b9e16b82e68c1f1a6430746578d2e195a09bc12d026d0bfe16c82fe827704b409d4139825a04e209ac12d0269020e091808280ff048c03f458b8d36162a067c121019d032e09080ca8193048406440cd8242033232cc6970cb1197634b865c8cab1a5c32a465b8d2e196a2c3c69b0b0d1cbe3b0872e8eff1ed43d347538f6a1dfa38bc7b50e2d00163a980048e7f1d4c39f46f38ea61bca383c7a90e0d1bc63d486f08daf1ea436b46cf8f521b3a3c4c7e10f111e0e3f087828e671f8439947a18ffa1e823bdc7fd0ef51d2e3fe874a8e9f20443a747a5903a1e92382c7d50e091f063f787cc8dab1fbc36a47b7900e1f1a364c8070d911ec640287e68f5f20143e245058f821412270c7b709c11eb63d884e08f571ebc270475d8f5a13823adc7ab09c10ad63ae82b48d6f1d6c15a40058d6e0012354c6a900090f2616d83c8879b0b6c1e64081824602024b4c12f1d0d06f609781bc86030b64180410f823a043a405c52f101514a634f85288c5304ac31443cb82560f2a388c1230e21259e34d8f3c929f114478b494b824e3c9a4a3c1251e4924fe1158ee8810f04ac043408582560212045c12b01150226095808881f3049c07c4115824a04522cec6a30b39166e351859a8b331a8c2cc45978d46165a337c69f0cdd187e350861e8d231a74348461d8d42187230dc6a10c35186635086188c2f1a8430b4113824a044a08bc125022d1a3e34e868e8d1b1a74346468b8d3a1a2a336c69f0cd919ae34f866a8cd31a7c334434b82560d2a48ec2751e011c8e3fe87228ebf0ad42708e910ebd1d563aa82b4901f0ad43b0875e901714ac6fe47d38a0a39d43e947298a5e1ca2398c81d0e6115662b18559007d20260978e948ff70e0c75747818a5e19cc3c047f18a5a14bc60b47ed88160c023efc6070bd51f763ea87f08fa31f54405479f8f3e308a3dfc7bf17a51f0e5f98c11080a2ffa3dfcbb3080a2eb23dcc647005d1e7e5fc8405180506fe09781be85fb0b6417e479b85b20b5c5f147998ce601c2362c6a30d3a1b1238cc69f0d3a1c643898a830c4a2a023cbc7ef0fa51c6634f869d0e3229fa3c0c63b0d5f1abc404477d825e3a0a319c12f0c651ace28280050d661f023b5c76b0f022fea3b5c77d0ed51e065f8840916cd1df6202840b16d11dc610380c48ed730242038b788ec70b641808757800a1dc440386a88c5718ac317802e8e871efc1e647298ce615b2390c8070fa11c66565862715991c563e185048e2718c4316802e8e17189451946fd9462189c51c45658aca158401f46dd80ba017c4f246c5948e2a742af8a9a8d8303f403580051d021b7235ec11f043a033a349c01d0332011c4f84629835a02222c4c5690a1617a22bec0d701390d2e1e081b501150d261a484f5069514a613c866c88730edc24984fe881f1a6c2c443cb877e02221d4c69f045e175430d4323835a0612169c2650cb5087e22584c1076213fa0edc4e10e26043a0cfc43d05be0c8a08cc54905ed03d60918049091a03d2085c11f04c2011c07a4109800a3aec07240db8442111c05ac4e10fda032a03bc1230442111c3fd8080805f2d1c16984e9057e045c34f869d143a042403b84fb05a20b4c08583390116253c02e8abf06060b3427b802f01b6031402d8a4d028a3cd2017c69d0d3e13ec16882d300ee042408583390116253c196802f016a13dc27884e9059a0b1c15f8969033e10e41fe801b013a28b40f885ad043e04642168a1d03b6016c53681451499087e01782cd00ee042408582d3065a067c05a82c709e213dc1fe809d03e213a415f8207022e02f20cfc69f0d3a25a403b82d309d20afc0cf8423022e02fa0cfc69d0d3e13ec16882d300ee042408583390116253c27482bf0232287402d805d149a2afc1818ad70b5602940ed8af714da006c0a28a2c8217042401780770d3e1a743508ae1007e0b4c27482d1059a0afc085850b145a05c40188033129e25a40cf8119143a016c02e8a4d157e051418183ca833f00fc01782d1059a05c403b832f0d3a1a7c018894f033e1c2c00986a115c200cc4b48447044227c439486930246033c37e87b50fc6161c2aa82bf03a205142be83030fb907460ca814c8217042434f869d05a613dc166810b12d2074410f80da82171a7c34e86a115c2111c085421f805e087c05a8c0f0d3e1a743508ae105a20b342d682071822052c304817102161af210fc0b5181e2e5434f869d059a0b1c0f88bdf039e295a0e8c69f0d3a0b4c27482bf01a204645b687151439042e0e880130e16042a0e8c02f0d3e1a743508ae1007e0b4c27d82d1059a022c0b886c482171a7c34e86a115c208840178b9515ce0c3403b891d123e00fc3498b0d019e067c19786fd17ce1ed400887270fc6162c2c487210f821ee40aa87a9100a1dac38c82e70a7204da084c07705f21a7c34e86a115c200fc55883a90a12110c10f83250efa1f8437d893f15ce04244b48221019d042634e869f0212295c01f86a115c22ac4284821f127e2b9c58683a9088601dc17c83250ef61ff43d7869305a613a415f80d10126023c08c8b6d1592275450e810b09121382084c21f007e) (ReplayFast.packedGroup 6 0x57409f460d984206f22b2c2fd175913c67418bc483fb1a8434f869d09f613dc75187191dae39bc1a2862b03fa1e6c54b8bb917a6181c5568623155d07f63158ba909ee13ec7518ed71cde0d1438c85b709e213a436281fd182a16bc1fe842b0f86303c54f41fd83fa16bc5ec455997da161a0fec6c50f3618ac2b28ed709ee13ec7518e6f068a1c642db86a30d421a7427884e907fa10ac2ac8a9f154a2a8c550876b0962181c30685570a16028433d8a23104205143a58a5b050e07f22acc4e90c5613dc76b842b09e23a8c38c85b707fa39bc5d486c50f3e1e6c2ac837d09f60d1435083e118121b943038aa70ed6179452e820705fa2f743ba873b1dd51e7e27b84fb068a16dc35084f117fa2fcc5fd85af0c0e0ff47768bf08d8b18ac2b28ed7175239bc38c85b71d461a8c350869d09ee13c427486c50b5e0ff4215879f17e62fc45fd83e10c0e2b0c5638ac10a1a1794514814514c51e7e75187191dae39bc5d4862b0f36156436285af0b6e0df418887c317fe303c54183008ab313dc27d8345152e3ac42db84f709e213a45ec85af07fa10ac2ac8c030f3e239a2acc4e909ee10ac2ac87bf153118ae76b8e6f1d462a5c3158eb11ddd18ae76b85ad058e0afc2d482490f3613dc27d8ea31cde0d1434f869d12c618ac53a862314e5258e1be8ed70b522ea45fe82fd0ede39f44b1835b05ce003c59d4eef8f363bbc2978bc49ddf16a45ec4eed87c22a8a775c4e909ee10ac350869f0d3a2fc41888c090c0e2ab45538aa3155e16fc2f28e7091cf0f8454f479b8e3213dc27d8ea31dae39bc1a286a30d421a7c16882cd058e0afc2a5835b16522a5c5dc879b025e239c77285ad0c0e2f4a774c14f00713b9e30385e69daf159476582d1057e0652768c2e71e5e04ea4eac3c9039e2752765c6a30d3a0e542bb4ebb8eee0bf238ccebb179a159416882bf0e323ac40ca4ebd8422052a38cc56505a20afc38c839503291c6634f86a30a960d4431082c7057e169c12485a10b4a13dc274842b0f7e1c6275dcbcd0b462f62757c3ff102118ee3e8863a9d4f0f841e34e9588061d72748c12f0a093a363ee8e8e8acb15945d4cea31751303e5ff83e1181d3a061a9830a8acb159434f86a30a96052416e854d09f613dc16882c702fe057452f8e809d0f004409b4e8397b219cc5e94e81869e39e61a983069ceb155c2824c2394be2ee2610ce931d4130763db851697db269c4114abd82ba0522525c6f9019d292655e82b48d8b2ff45f68311182915967378c1d09ee13ec751834518422f1454b86a30d3a1b142b28a490aba292a3cdc79b0a0a1d145d48a97184539be75186a30d421a7c27d84f705a20b1c290854d0a460d1c0b7817e983b3a8c60e837d175a2a5c7378ba9001e2ca2737c2fd0ede39f41738ba89847003c1734c218d461a742bc4c1d8d461a7c1ad854a8cef06841d68265091e047c40b87e30cb619742c3858b0c1a19dc15a4c198aea1a4260bc2290c39304609187ad0f561afc37c8081055e033a606c089010e06c401d4bf981f209c404e4bf784ea06125f4c1a90b352f9e0ca81a502952f8e14e811697c31144224830497bf160c3e5853e97b7181c2894a278316289a5d0c4e708592e5e2028300972b088c1084b6d852e08425b5cb6d16d60b525c9c6591717100c787477f83e6052a3a8c77f0ea12e260d1813e970f132408b4b8583ee06fa597c26f03460b52596cb2f165a0b525c1c6070a2d2e0630385c287730ee47894b79835e166a5bbc1c902812dc632984810ebd2da6068803696cf101417f4b5b87660c1a5abc15f02912d4e77e8680969f0ffc1854b478b3e06cc0d7813e967b13142164b37877618a2598c3c9061a2cae1ff8308963f0c3417a4b1d852e065258ac47d05d52c3e139866e961b08a430d439187220cc41834b0987de0bd20ddc1bb0f591f2e3e58a2e960b3a9c1734b038eee0c0257fc1670402052a57cc00b0d592bde1d9859a95e30aec164819102c608440a34ae78eee0bfa570c5830a292b7e0fb8aba95bb0cbc17a4adb84421d7a56cc329060d2b5e196830695a7002475c4acd8e2e0ad23fec7fd0fe52b2e196830895930f6417b4ac584662afe226861a9577073c7384ab9861a2ade1ec82f4956b0c4417f4ab18d2a0a1c402868095570c6c17f4a9d83de2aca54dc1f31523053c0a545c58c0e1712547c7fd0a092a2e17982f7061a0f6417f8a839d560f22540c6ef0d6129b60058eb894d71cf47384a6987b20f22533c2250421298622d809c94af07ac0a14a558d0e15da526c7f908061962523c19102b2052251fc5c50f621cda171c3e105c528f6037805694730c3417f4a3386260bfa516c3b303663c4a515c153001204da513c1f3029928960a78134943b0ffc1be830a943709dc3374a19879227567498e7093a701bc00386ad0daa015a4e8c1cf1ce2273e746813a9383081c0a649bb831605224c9c00d026d262676086a70bd52076134818490230f841e4480781a20262402c7b310491ff63c983c88fdf39dc17f47e787923a7c17546eb9ce21bac05847e18ce2179a3eac5870f9b269c3d647c7823e3c12349c3ab0d25036e09080da873b047c1ce44df8d2e137a3e2c699156d1ed608f8ed08dcb1b9401747a9823e3b5a35ec4410d79067e1d1819e85a71a5c16946e98d321ba23d3c6a11325)) (q (ReplayFast.packedGroup 6 0x57c17a81410126085a600cbfd17ff089c0a54bfd806a0f2c3724bfb869e0c22416c14500ae0712150c2a10996045a414c3d90139125624a866c842f01bc414883b004220b2109c213042e22f25f9c15f0452052a5f8c1a701112fb618882e697bb115c22982f497b310e43214bd3898e2f3614d868c978b15dc2bf81a91e252efe25d81d51773112c22482f49767087c26082f5089207525b1c3070616093e25d824e95a313145f14a759d2a1962425c6c90eca0ba23f4c143045604fa2e2c7e90b891d8618f82e680af29d41be82c3151a04bc5c98c5919ca1d846dc8b6302e609dc658808500de212c568814b107600040a7815f00ae167c29a884495a304bc5468b9318b20c341838db3063636dc0af8b288ec32b4453a812f19ca2a340be8a931b6e2e4c62c837d0a9a154c2c0834b176636cc18d837319620d243b04bb3825e36dc62c8001060e052c186814f0a2a1f243678cb1175b01bc0134ba9877a16725c9c15d16512e4670983131c1929d60a5812f16760534658812f151a057462c814f031633940378a7496c7295c5464b3b825e2a340af8db702ba31643dc830d06360c7c6d98db1060e0c2417982f5075e11242608b2f89320752594c13f04de0502568ca8d02fa09cc0a14a9382be052a546c12d025e362253cc4c70d1d29d60008067004e297e36386d8949f0c4c1734a43898e306251dc23101791b1630386c50a2d28d618882e8945b05a40a4424f8896093a512c5f3182d287e1b8832b03a927b61128269835609a40e248e782be149a3f8c15f027d1efe09581290f7d1f4e092812914e91efe0ae80348f7304b45c7812f173a1e6e09381291dbd1cae39582ea8ec301bc41d472b9d3e3a8238cc12702520262389c12b025200d2385c49f0cd51b4e1d9857303521672362c7770f9114062818501000e1aa2351c4c502251a862bc857f145a052202bc057004e1b24369469f8be62c3234ec5f916191796226861c89b7134c26c84db0c4e0a0c5c9456584661d8227fc72b02f113ee10d85bb0c1d13de261829b0c021a32278c44b08b20302274c66d0873168c337435188520c2a16aca1f01950b462628946859b116c30f42c781b20d0401b42bf8b1a15ea128c58d0a9d00be0178b2e849f00bc21c421f805e087a0fec02f1e39075601784fe838b00bc16a4181849e0adc128410d81fa07dc4f6403f8bca0f32017c10d005e1a7c34e82c7057e00fc22e82470c8500fe0fe8bbf005e16bc5d9810d167600fc16d81810f7e2eb41e68e9b1d1e14ac5e28eb106fa3ad20c0c1fd005e168c2d78bb3021a2cec16d8ecb178a39cc2828793079a3a841ff83d91d4a3a0417b410d8b6200ba01fc5a9005f2f640c08ecb1d620df40178713175a00fc5e985ab17663ad401f8bd30b562ecc0c08ecb175a0ffc2038a4f16c500fe0c08eb11d962eb416c8bd9005e1c4c1be85dd007e2ecc3df8eac807f00bc2d9810c805f075401786c5058e0afc01f824909d213dc0c08ecb0b5a10ac0db8bd90d461a7c16687bf0c8e2b4201fcbd90d8a00bc01f86a303023ac434f8a8d0c4a2a141a88a790a7607120eac6c5005e2f64351869f058e0afc2d285b30492239c546402f83fa2efc01787d303aa060476582d9175907565ec852d0d461a840ea8521061a3b0473b81811d620df4765856483ab00bc0c08eb106fa3b2c5ec81fd0d8a14b45dc8b91175a04b416c8ec1145e39dc74582fd0a1a1c644c98b28805f07f45df818114be3b2c27d84f7005e05cc29c84f1068a0b443cd862b03a913c60c08a5f1d623b2c27d84f70c560d341a982f285a306041a98eb0805f00bc0e2c1811d622f641ab870a805f1a740fe82d1058e0afc0178537030a28d40a181c504910b3616882cd058e0afc77285a7179906065e28a430b4e2cec3dc82db17b207f43f887150a0a1ae43c986c5148613c4017803f0d421a7c2c1853703020f642ed81c90d461a846118bb917222894291418189e200fc01785370b060b1c15f8a430b4e09243dc8bd903fa1a741688c2303023a8451a845d1475290e5e68bd909e200bc0fe8a9289e307f45df8a4309e216844738bd896770b4416682c7057e04bc7724a4389e216b40868bc5058e0afc27885ad04921a8c34f82d1151a157c0ca8a428f731ee45d985ab09e11ee65ec81fd005e1ee42d085ab180a191c60047b9976607f45df85a50f712b1e54a8a149587037c4dc4a45948629143128a4094771a74389862714751fa63c987e8958300441748f2f02712abe1be82fc955b05740a54aa789720a347904aa5851a1a02551c97f0146255a4a9c973014a254a550c9bf1412037453b49e192da278407089da81e70d9c0794a9f829e145a54cc7b70d4e145c54d85ea949f1a8434e8a4e952f181c2c1890e952b2a2406e89cc9527191c5df4a75840e02f2539c01105cd298e78387aa8fa704b45c847298fa61ca252ec3e105d1179e74685e694b73a3c514c73b1ce1288e3e0853e8e1718840fe869f05a20b1c15f824d030a1bf4389870a9313160c45047018e0202ca4b1c4090e85239e3238bcc8f9727ec4f580a712b51f0e3128a048f732f6427887b917991e7e329875e8f371a8c34f8a930a6e2a5217dc5df05f51dae0fb89888e97177433f4719977e2e440bb8b288dcb057401d45e78ce6179a362c1fd177d15063e585408c57) (ReplayFast.packedGroup 6 0x24ec3268a10932b04ac08d8127025226cc4e689cb125e25644e48239047e193634b8221088e06841d6880f086f200c3f2860f0c8e161a0fdc62109d60af417d868d0bba1a3c27982c50cda04940938507086e090411c823f0c9a07ec3ffc9cb01ba284a0fdc6830bba04ac08d81270d32088422386110fee1ffc4018747134e203c522862314c6037425b84b3020224bc4e189c703f6065c2ba86011329298e2aa812b024a24ec5918197142215c44f24a458aaa04ac092896101ba24ec59183a1142215bc50549618aaa04ac093892f16460e844e4856f1385193627982c50c4219b409281270dfa27343268bbc8dfb03742478a148d070494093812912c203744ac46238d3208842238a630c2110de2aa812b024a046c093812913fa250c54489b312ca2a1c34b848f0442111c30887ff1002269c5918a850ade29ec25b83a10f650bee27982c50c4219b40958125024e13f4167812900e21a547828f0313fa250c54489b312ca12e42478f0d05f606640d0819d032e1bf45428a21148a2de4789851b0a3a15cc5438a6f14f6111c00e83ab00ba304217dc127136613cc16286210cda2a242478265024a27f425c828d0252259409589430d2a046c27e82cf086e0ad4407882710061a0c2ee8f1d150a3c4c28382fb150e146453783ab088a1d7a17dc127136613cc16286210cda2a242478623024a27f425c812912ca04ac4a188d50d2a1ee408d85df088e29fc3d9861307560e843238a6f05f629ec1818bf49e3b046c40787e502522594095894309f20b2c1d68b230ebe141c223861d150d10de09289fd09720a3409489650256250c34a84f90596046c10e8215044208645108a59150e294478b8a85075a3c7430e83f70bba17e453e868314fe10dc4024f1d8a0e147c2078a6f0fc611143d94f1789fa0b3c28d8f129e1b13cc16286210cda049409380711e0a3c0c27e82cf0aaa166c542855f148a3c2e16782bd03293c2604086bf0d6d2b360518215159a043a782c125024e18c43138ac69e070494093862515872b0c5014f01908a07525fdcef117f53bf6090811d080e02b2073c70301cd3bde2d1868c87ef08bc2eb861e87e70fcc1fb81d49de30c241d8830a9ddf03f40554eed84ee068c0bf4eeb984611a477a471b8f6e1c6a772c3b30b393b7e1978308949f002c5274ed787b2027a265c4cb0d192efe24982f5076e2efa4f6c28f028627b40a04ed187d20bd2764cea11d9218e2765c49b093e0bda75bc49f0cd13ad63de87971e193a7616d8e9c9d630cb42924ead9d6e1e324c9c17713253a9e34285769d4b04ac094803697bf14ac5ef406787c2019c75345418c8e1502751c0111da13a7e06586f9167d0b5615182a505aa01ca746c2650cb13a0e1ec809a9ce70ed45f84c0f8456303a139c26f04e6154a737c31f0c0e0ba410d8516984711a41e6492786720c1a314c03500760efc31441879272028c493418383060b0c0c34c15844605025cfc03b006a112c1df81d497130e0c18882fc964706841d6840e8867088422380cd16460202217c43309ca10ba59dc44b08552b861d384850f552a362348ea0908b11442248308906b106c185463f82fa05ec0e2405780ae05245468b89182907661e480679d3e0ba202bc7b9151a019c61181d900ae16161b982f305ee152c2a7832b0652126c2e6817d03aa19ac1c9863f06b1015e5468b3b025e015c6dd815d18b2057c6db814f000236e45708e6f0f91086e3a287c883b304bc6d88b3b151a057462c814f184600047398db903b2153c1ad82e719621d943648bad19c907660978e731b722a340ad815902e605f409e8ee504f604bc6588b3b00ae36ec546815d18b2057c6db8159029e308c5cf8b9b025a0004672808500de211401388350b0a1b2c36486cf0daa1d943e4805305d2145c12e821b0b7a3bdc0ec4e73967604bc02b8dbb151a057c6db814f00022b843e4874505ce0d8465840579846019c02b83950af52ece1818bb305e6126417a40578326015a5adcba916b616722cfc59f16b63c4a611c12f151a308c0ae8c59167616040a7815f1b6e14543e480011cdf1b3c0138cb100de3392706c3070616112c1a74c23829206a460ac14902960a5c546812f165230540a04c2183521b4c5d48306983303441084c0f8446052a02bcc0f028a015a08cc1190bb530561118ee4981f2a34097815902b63b92604c68f0b521a4259bc44d0c2d20b63638026842f101c1e4406780ce2a3410b8b29105a291c09780671dca064c0a4482d9dc62a3210bc12f1b6633946588a8d00ce1ee41a588e3042e0c3462c806f0002053c0ac815b02be009c6db86cf0d8e1f243b7851505fa16041be857b032620b2471ca4701090d2e0ae862b157a291c0a08193180200ba033c12f19ca36cc5468dbb0706019c1a588e30c5218ac04348e3877e0ed4471434b951a1ee4097830d166e36dc0af883b0696149259bc30d151a04bc18d831118b236c43158b3705e530160a780269807082c0a6483f8766165a033c12f19ca36cc6dd8383151a32c410b830d05fa1dcc76a8c0318b201bc41f806707620e6c0c584e516ae0d32601ca8d02ba00d40a0862b045a05243dc8a8d02ba00bc14b814a907705745ab81410c560f8e0a58297044600ba10bca8d025e085c1f18c58842f2a34097806f10760c6c1898db71b62)))) (q (q (q (ReplayFast.packedGroup 6 0x49409382c5059e011c4f080cf03121bec09887250d751cc610e873095cb04ac092893b023613f4167859b0ade1e7450589e507421b7413f8ae51e112586341821d0256049406e893b04ae046c34a82830e610b96092818d01ba04ac49d868303f6046c09382c509e6258417282a5042a088410c89ef142627a478b8a11075a17dc03886790bba17e450784b10cfe20943d986fd14ff17543374679824a049c06e85f700e204ac49d83ad04ae13e4165811b0752187458686fd142a190c28385b7184e196440a8817134e1ecc33c8b228bef13e427582bd0bee3bdc58642e5831a037409282e504fe09f44f2814513dd201617d866e8f3b13f416785710b350b960c680dd12c204ac092893b03f6046c09382c509fa13cc16782e5032e06844f28a110b3629242aa85730ae2281c505807117b20eac25a866d0d021bf440242e5831a03744b0812b024a24ec12b868303f613e408d880f167e206437c89cd140e0b944f4879d142615942db85d50dfa21ee32c8a148f3b063406e812505ca27a4341812b1276046c4b08257167e1be415a89cd140e29245088367101e1e7440c887b0f720b142798a7f0cde16dc2ec8a0d09122b0a172c11b031a03744b08257167e1be434182e5019d2b0e06780f507ce00545824a7f831a095c06e81fb024a049c16282cf0dfa285416986590b7614dc4f48f3113c1292627e82cf0a3a3c4a4e6c01d019d2586092869b0d32284478b8a1285cb04940c680dd058a13cc172869709d22852172c18d024a037443d87b90d0604ac49d8015000a1db400e8a070392095c0fd84f90236049c27982b506ce03d45508961141a0b941768beb0b46272e2d783fc92c3049c0948e828fef17542e9809a8e63006c0ce8a48831b049c0c68611139919f6009834c8ca32f045db85831779184627982c509d10bee27582bd0b423bda0c6c125024e2604140812b125e1a0c27e864504b20bec4e58221088e1944321867d0a0e06340cc8197034226444cc89c90ae22de20c6c6450c86111c1108697024e04ac4978125130213ac08d82bd101e1d5440187e50e6218442ee86910aaa258476689c90ade15c44e1899900ba063233ec6450442111c32886430d2e049c095892f09d6046c27e82cf057a3c4c4e481a1075a203c15a8803155219f43088ecd0bba1554348467d903207ec33e86570c0e16a460d467d824e0b3c27e8f13139214244de812b125e0eb422382210d2e04944c0811b0a6a2a8433e84e10f430404065467d824e13f427984871e762712328c697024e04ac4978125130207ec275811b09fa0b3c15e8c1f0cfa1a3403884b90ca2141c78989c90342160c5a94651824a049c4c084b90d2e04ac497811b0f4227240d083ad101e1d7c40186510c251e860928127130212e434b812b125e046c27e82cf0b3615543408821104a209c783880f0c26065c32889990f6615cc1d089c28cfb1a5c093812b125e07ec092811b09fa17743d085070c221fdc401881b101e06640cb81a1132226644e48b790ae2155433e80708f4317740fd8c1f0d2e049c095892f023613f41678f13182627240d0850b0a6e203c4c689911006183c27d85b7133e16b449f42fb84b21a5c3228125024e2604140812b125e1a0c0fd84f90596046c27e82cf05f6190c0388c1f0f423c4c30e861f182627242ee85b70b06068433e881f104e100c40786590432121c4cf87a38bae27123d0c1fb024e04ac497864f1632007400d89bd0a3e2632327c12b02523a9428f80348c9700f400d8b1885f713e427582cb057a0bec259c68d0b46186a17dc125024e260434181290bee17d44d280c301462d820fdc4eb024a049c15e81290c420bec34681fb0bee17d4061864b09661a0c32780dd138e26940548b608c9f049409480c313de283c0538b608967049409480c309e60b14310866d0256046c09384fd059e27f44a18a891366259453f8a590d2e123c13280a9087612cc10a828516de191c5ba86151e262a140d083ad0ebd192e31084eb057a1a342ee868f09e60b143368125023604a4230846908ce0aa421b8a450d2e192c06f864d0f9627ec21d840d8f561e84206464b8d2e049409480c30256046c0938975125626844d880a3042a0a1421d840d16de1e8c762864f0dfe1d543ad807d01990aa609281270c9507ee17d84f3058a18843368125024e07ec154864b81c6038431689868553188427582bd0d1a1774347812b024e298c154864b0c9a037c49583ad074226d42b789ac8c9710dc223822109e60b14310866d148a1a5c23384610256046c09384fd059e188c3d9850710023c4c307864b0ebe255406f892b034226d24aac12b024a24cc0d089fe855313cc16286210cda291421b84eb057a1a3c2aa868d0bba25541544a63824a049c50080df136d291609281271585255609581270c9a037c144892b132e0eb42b889b48c9b04ac0928933075a0e844ff856f13ed10de09281270252255406f895a85530a9c15282a908ce1184092811b024e13f416784470c461ecc28388010fc63c4c30786470b0e27fc06f89b483f7188427582bd05f61a3c2aa868d0bba13cc162866d0256049408d84fd059e04a40fd8f13132a19344fe8943151225945438a850d2e0994110844703420eb421b86ff101e03fc065464d8256049408d8239047e1a0c06e8a13142a) (ReplayFast.packedGroup 6 0x76c4aa812505ca04ac49985070a3e275c00d821d01061b8c3918154887304940958933024e25d427e84f300923cec4fa41db89fa0b3c0ed42e5824a04ac49984fd059e0eb41d589ff13e6076e28c8f1282af06340928127020625d4241812b126610dc08d84fd059e1ecc3ae84e1102e1c9c7678da70dfe055c4ff8f131e2e14644eb89f3043a27320abc18d024a049c0818975090604ac499843703f613e416582c509fa13cc2c081a103b616dc337861f148a141c16985350a6e27d44f0815713f206244f38219139a3cec4f94189858a13f427982cf03120dec09e82ed0a49055e092812b12660b1416785bf13ce0624098813d13ae006c10e815683b704940958933024e25d443a87b9058a13cc7468a030cde174c2ea89f913ce086412e89cd1585040e27982c509d210e40958127031a037c49582e5136a0eb40d0812503b601c434a8103095a10dc0fd811b148a190c2408c1f184a160c609861514c60884223875f0f66194c40086128c2b04ac093892b0c9e2c6400e801b1352147c4c544398256049c0c680df12560b944da83ad034204940ed80710d2a040c256843703f613e4165811b058a13cc2aa8681104620944d3840f0a0e12cc3368a4509021ecc2238a630872187a259c2c509e62f6221cc5b7103e100c412811b024e120432c87b304be11044cd85d7135d0b96092812703b601c434a81030256063406f892b095a10dc0fd84fd059e04a42cd8f130aaa141c3088681148a190c4108825104e120460f8f0705ca298c78b85190c96262a172c12b024e24ac08d8221088e184c3d986530742203c4d681970ae6265a0edc1030256049c0c680df125612b40fd84f90596046c27e82cf03b626d42cd879d0ade18444cb89ad087229140cb805b07422d445ae86970d0a168c5ac861b16aa298c304860b0f3d076e0818127031a037c21b81fb09f213ac1658125057a04a40ed82e50c2a298c2fb85f51342030c0518b7b0d0a12ca30ac5550256049c06f892b132e016c1d681a10d3612b421b811b088e10e43d98735031d0b960c680df020613ac15e82e483b7040c0c680df09d60af40ed82e58d2217741728a630872063421b8447044204ac09380df12560eb40d0869b020612b408d82c509e60b3c311875f0f66142c400898b0c1e16dc3378a4504c6097c798899a85cb13ac15e86910256049c06f892b075a068434d84ad086e0b2c092811b058a13cc16781290bee17d44d080c31362028c10a8b6f08762dcc2c18b6b0c2a19bc5ba8b711489076e095812701be24ac1d6869b095a10dc08d85550aea26b402e843905ca298c2fb85f5134226c4051843b03b50b9622382e48873049c16284f3090211f44dc89af05f7173433742e58256049c49583ad03421a6c27c811b09fa1ecc3ad84e10fc61e1c361840f07160204283850905f2004c1a689a8820704ac093818d01be24ac21b8125054e0a3408180ff05120a14038899713421e742fb89b514c60eb4219801b028a262a0c6c125024e06344fe82fb150a0b94146828900e21e7452042e5824e06344d9812513fa13f416782fb150a166c3088a9504ca123c2aa812912ca0b945438447044210e4095894303f6046c509807109721a0441288270f66203c1d0819714f615cc5204a1389fa0b3c2cd812b128604944fe811b0f3a15bc5208a7b032e12dc1d0875e8f4312e45524711949a184a17dc129031a25941728a87088e088421c8127136604ac4a1812513fa046c16284f3059e06841d686bd152a19bc17d810704ba09840778a51146227c400d8f3114410bee09289fd024e0a3417d8070820f041c1d681a10ebe0ad407886e715521c4407e80ca820f068408346bd8342111c11082650d7a041e08381011d3d1af6132848f075a068422382210ebe03fc06d42e5887206340948965024e26cc0958943024a27f40fd84f90596046c16284f314fe0b9410e82150432288452c8a511e2e17dc5428071075a12e435e866f0c36159454a85dd14de123c2228aa68d7b04a44b28127136604944fe811b0b6e175c2ea8a7d152a12242208a748873063409289fd03f6049c16284f30d2e2bb421c8a9485cb06345db8a7f05ca04a44b28127136604ac4a1812513fa07ec27c82cb02360b1427982cf056a3c3c59f8aa915ca100c3918a6f0f42288400d86bd14fa284c337861f152a141c28c848f05a6055c54281310a6e062451847a1831a2edc53f82e50256250c0fd8f170f420eb45424bb7824a27f4093828d050a01c42fb8a5894ff049c0c689b3024a27f416284f304ba09945288a7f15291e860948965024e26cc0958943024a27f427c811b056a3c3c554840315ca29bc2b28a1314fa122422087a10ebd2b9655484451399284e2db85d3152a123c32c42e58256250c0ce81a114423c5c542418d83f604ac092811b024e1a0c0c680dd04ae24ec17284cf09b2134c220843b088a111c5068a0f140e284c39285f500e221ec4b0880f033a06844ec8a491421258627c8125043a08644ec89e90bae159243dc4f90596049441388190cfe177430d85b70ba621ea2fac4f909d60b2c15e85f509651c96092812704fa0a0c4f786bb8bee01c2172c125031a0374095893b04ae1a0c08d812705ca276400d819d043a25840388ae514221a6c1d6873104fa27bc2fb8a130a1627c410e819d0036)) (q (ReplayFast.packedGroup 6 0x2dfc2ec8a868c232dfc0928127158d183e141867e8bb3049409387fe8a832dfc092812714b227ac06f89a089f7181c54c44db880a2a2a259c6430b52290a207c58d0af10bee0d0858683f706841d687d483b7111c56d418d8ce617b2081c10316fd0626296854082af055c3168627142d055e3e189fc81e703cc15a410389f20b2c09581250236049c16284f3025207ec0c6810301c603844a8892902ae260c34d81a1075a06240ed855505f601c425982830cda1a044c3881f1046206c24082590806269c3ad8659081e111c2db85070c3e261217dc1db0aaa0624093818d0206038c095812501c224a40ab8983075a1a6c08d82c509e60a1c26d8b230fc60bec3d944db831a040c07180e1050e076c0c4812702560494494815713060eb40d0869b025225440fd84f90596046c16284f30a0e136c2ee86850cda307c4c3848104b214dc3ae87ab0f6627842018f070cb216dc30f89850442142c27d82b512d625c413e893f041225ca26dc507050e049c092812912a213e427582cb058a13cc15e868d0c3a261411084db0bb20bee240847d130e0bec4be45d9850e049c095812512520eb434d812912a2046c274ca4b0f55136e093812b024a24a41d6869b0252254443087b902360b1427980151d72168c337898709020964282875d0a66100c32d41db8312049c0c6810301c604ac09280e11252055c4c183ad03421a6c094895103f613e416582c509e6076c33789870902096426d8071050613a421d844712fe26142f8861a89d30494094812712a213e408d875b0ebe206c10a82210cfe25cc4c285dd1619136e27582bd181110e62d4868e850f049c092812912a210ec223897f0bea26120edc189024e063408180e302560494070892902ae260c1d681a10d3604a44a881fb023616dc0ed89870902096432c88170f66110421d844712fa25fc4c285d70bea25c4038821909b5076e2db8189024e063408180e302560494070892902ae260c1d6869b0252254408d81db0baa17644c2897d0442111c23e87ab1e0e184c283865083b7049c09485cd013506260c6810301c6049c09280e109d60af425384ab12fe01c41728127031a040c07080e3024a0b14279818904b2094c4c389710b9e19ba0c4c103031a038c0708125024e12ac03884a912f615d44b7827f0aaa04a44a884a712fe17d44c28221099e04ac494815713060eb40d0869b09f2046c27e8ecd056a141c2848aa912ee0c0c1a68013019d055e0c6810301c2038c092812709fa0b3c2cd8157095612a4038856f12f5055e0c6810301c603840c48157024a049c27e82cf0b3618444c3825909021a5c0958929025225440fd84f90596046c3d984e1102e1bfc32c85b703b625dc00e8287130a3c5c30d803d16321a143214287824a04a409389510442033a0edc189024a049c0958929025225440ed8a49130a25ac110801b019d06260928129024e2544222844712ee076c4c24157820604940c680e301c2049c27e82cf0b3618444c382590d2e15540958929025225440fd811b09a20e841d5897b12ee0a1c2b981db00e225bc4c28283032e08845a94103831a07ec09581250236049c16284fd09e60b3c21b810312ea24cc30a815714c608840c484d1075a0e844ff89f70b360a1c2b984e90aaa01c44f18a450516065c1328b528313063421b815714c6111c1108615024a049c0818975090604ac499811b031201c425584e10dfe10e44e6864b13e6006c52489d68873063421b815714c6111c08d8125024e040c4ba84830c2a062403884ab0f661f8c40b882509c20884095893310ea07ec3dc82c509e627fc32580151d72183c21c855509661a0433d866d0546181c32c8a448c1f39d45914439824a04ac0818933031a10dc093897502ae298c22386150906046c0c48071095627fc3d981fb058a13cc2748125024e01c452286430cee160c6124189831a10dc0ab8a63088e088430a8125024e040c4ba8483025624cc43a81fb0f7213ac08d82c509fa13cc16782bd0c461ecc2708801102e06242cd869113fe1774325860f002a16dc3378a4505a614cc35941898c2a063421b815714c6111c0928127020625d4241811b0c46138437f86c30f662004110812b126613f4167864f13ee0624789879d0a0e18444f18613148a065c02f85b9139a01fc4fc843913e5062609281030c9e27dc2aa8615031a10dc0ab8a63088e049c4ba84830236188c27086ff0eb61e1c110812b126613e427e8189139a192c4f98013069a0be41c3464f8c2a063421b815714c6111c0928127020625d4241811b0c46138437f8221025624cc27c84fd050e06244e689f30c96004c1ca834c8c971bfc0674623831a049408184eb057a129c25489fb13ee188c1ca864b0bf61a32325c68509f213ac2d7842a8c4713ac15e82e58bf61a420c4c507020604944ff818d086e055c53184470442049c4ba8483025624cc0fd85550c222c8c52287db04ca100c38882d30b7216ec29a853713f2279c4fa818913c10a1e27e82cf0ade166a0abc615024a040c0c6812705ca0a1c0ab84a7095627ec2fa80708c2b04940818127058a13cc34a869700e220145014287824a040c0938975031a10dc27c82cb088210ec22289f913f627cc2fa807103b6255421c86150c3a187c1fb85f90ba6279c4f58a4504be086414387b48c2b) (ReplayFast.packedGroup 6 0x1ecc1d6867f0cde177431140f189f20b1427983a90baa16a4335407f825604945bf80ef01ba24ec12b8683020614c427c811b024e13f435b880f1e1e0ad44d388191d9e2aa45728a07020e1cc403f80f10ebe1bf424684891542033c506854300260bb4337834f0a0e0232078cb7f01de037409289d9140e04ac49d8257020614c427e82cf099a03c42c3866f0a3a167408586110cb6055c2b785710dba282a085c12b024a2dfc07780dd1276040c093854502162782078c12516fe03bc06e84eb024e13f415e8555070a282c1cd8303141e12c4604807080ff046c07782571e1e041c40788190d6e269c35f812b024a2dfc06e893b020614c42758127057a03c403f84cd008e01244f08aa10a92151c308866f0cb60bec31081570aaa1a3a083c12b024a2dfc07780dd1276095c0818531024e0e9c1d68aa10cde151c4f0804709fd03be5bf81030256049408d812709fa0b3c09489fd12ca250c07782d505620e742ec8699088e04d42d1861500e20a340838a8509b2141c2ce8555091e29ec3698a41032e016c35b8733031d123e08d8b7f024a27f40958943025225941ce85d90d32111c15880ef024e040c09a85a30c2a01c41468107150a12e416a853107420174078819914621514308848f0f66205c32e40f18d6e1d7c35f80f100fd04d60948965073a17642238699056203bc0958943024a27f45bf811b024e0b142798135150a1af40838a89051a19ac26fc63d00e104d609289fd16fe13ac09382bd026a0a34144807114820fde2b88c08826b04a44b2839d0bb2111c15882d501de04ac4a18103023613f416784d90a0e16741fb81351462011c59a43f7825225941ce85d9088e1a6416a80ef0256250c09289fd16fe040c298811b024e06640cb8a3114820fdc2a385710c2229dc038848f0cba0e9c25c8e9489b31a6429884df0c262a244018545101e0664518439d85620b54077812b128604a44b28b7f020614c427c82cb02362edc1ce8aeb0c3e141c0468a850f4e1464510803d00362c4a1cecb7f176e0ac416a80ef0256250c0948965024a27f408185310236049c2d1861500e21a541ce8a850342041c40784d30882206453e865d0ba62a221cec125024e2dfc2d186150ca201c2158c2d501de04ac4a1812912ca04944fe8b7f020614c408d81270562085411082190a82176452885f700e212e426c85d50bae184453e848f088219741ce8817008e01243d98a3115420eb42a38a8489b304a44b282210bb208542a084f90d3d0b56094896509f216dc16a82150442150434f85d885ab04ac4a1865314620664077812912ca2dfc08d82d509b2134c223810b0bb20d9c5db82b485ab0b1427985b705aa2a24335812b1286194c518812912ca2dfc27c8125024e1a4c53785cf091a12245508a7d05da272a2e7c12b128604a44b2865314621a4c5378047033216dc077812513fa2dfc27c811b02161ad4386836700361be451080cb0aca03fc2ec869905690b5609589430ca628c402381990252259409289fd16fe123c2e785d9088e08843d480ff05a9173e2db812b1286194c51881990b9e2a1434b80ef025225945bf84f90596046c30f8bb70f4e14645108a6f043a2b9415a46538b6e03bc09589430252259409289fd16fe040c27c82cb07ee184434b848f026a0abc0ce81a114422a143d385470bb229dc22383a7009201cc3e3870d02021be4065413587ee1844247812b1286040c29885cf150a151c53b83a7009204d4095894302060fdc30885cf150a151c53b80ef0e1e03d22e7c48f0d2e03bc09589430252259409289fd16fe040c29884f90596046c09386bd075a176430f8bb70a0e259c3f187e5134e1b9c4078653042a28842a085650bee29bc038844509721eb21fbc0ef0256250c08185450a922a1453b8049091a0fdc387807287ef04ac4a183ad020614c409ac78306d103be5bf812b128604a44b28103058a13cc15582ad04c203bc12e8265146229445448545150a0fdc00d8135144216dc49f85b10cd50fde0958943075a04a44b281030a6213e404189f10dce110422387e314fa17642c5850707ed04d65188a510256250c094896511aa1ee400d801514423ae409e871f026a173c5cc47358cba0e9c74a408d83420eb40464723824e04ac49789b316fe040c0cc81a11322151433747118a863c0a348c3ad0f9a259a32ac3a700923ccc3ae464f96fe19ec08185a30b6e14c409281270252185403887f7024a049c4ba828d095a04ac495843709f20b2c0948a451e06120432a880d102a206c4d3867f0d0217742aa861d0a0e259c4da851b0a32193c4c5467b8206168c2db8b7f0a6213e4165812b024a049c09480e101c624a44a8861500e218c425582830cee261c12c8657101a205440d89a70cfe1a042ee85550c3a141c4b389830a361464327896a8cef04a409387f683af04940938b7f0b461854038898105021a0c2db811b04723c1412085d5133e08647878ef903ad19be0928127139203745084623824a049c5bf84eb057a1a3403884f9059618743418103025604a42c6851b0a3200f432c8623003600844a24659824a049c4c680dd13b119462d086508ca7006c10e808301de203a328c4f905961874095894302522594081858d0a361464510864f807a006c311cb19162e19cc588461589d60af42d0868c8bb3))) (q (q (ReplayFast.packedGroup 6 0x32c081812700fe042c0808125130204ac497805b133201744e181c3136604d4129899f01e217645bf825513221514337807103ae041408382810a621bd437d881b134e08642c5850b0cb104d6092812716fe01fc0858101130204ac497805b133201744e181c300e21a540eb810501fa26cc140812912b213e4165811b026a08e42ec818f0eaa2cfc40d86f90cfe03342ee84410c36174c4e24239888e08843ac41c3859e0af42ba8194826b075c093807f024a2604095892f0202016c4cc8b7f020a042c4d982810252256443387b90236006c00e8015131a26f475c81350bb21a641108755167e206c78381c309be0866093867f0bc2076e0a289a483af049c095807f125e04944c0810116fe03f408589b3050204a44ac88670f72046c16284f30c4208e4335861500e21a5431781d70bb2111c1108b3f0df2043c06641018216041c093807f13662dfc0928981050204a44ac812b125e219c3dc811b058a13cc0808621047219ac30a80710d2a18bc0eb85d904421adc35f8081021f00543594101824e01fc4d9812912b204ac49788670f72040400d8015131a3ae438f810f04aa094c4c88137133e04f45c7410f8252049c03f8959021604ac49781010036263400e89bd026a17641108699136604944c087b910ce005475c828102360ad43aa8b3f0e2e206c78381c30c7a049c03f89b3024a2604140812912b22dfc165811b057a01c42d484b90b62043c56680a1042226920e1c129024e01fc4ac898d137a04d42ec8221088e1f244d9812513020a044338b7f0f720b14279866b0b6e1854309807109721a0473a8514826b04a409384f90fee1592080c10b020e049c03f89b3024a2604140812b125e13e4165811b01021b9c08081350bb2186c0c783a90b46267c5768253056904d6093812b00fe24bc08380810dce26cc0928981050204a44ac82cb02360af434c822108660ad405080a304a626944cf81c304210406093812b00fe24bc08380810dbe206c37389b3024a2604140812912b22dfc2ee81350bb210cc05180a5020226944e3867f0c0201c209ac10b024e01fc4d9812513020a0408d818f03b60ad4129813483b7049c5bf81250d2a137c576418f8252049c03f8959043204d6078899e8217041c093807f13662dfc0928981050204ac49786110216133424584871542271409a818f00e2190c0ed82d501021b7c11f881b0e950b56094812712b204ac49788670f72007400a89bd160a0ac61768bea847f042c09a812700fe26cc30882590d2e04944c0828102522564081853109f20b2c08d86e10dce100c15a8657044216dc30d85d883b70494093807f130204ac49782cf057a016c4cc819500fe049c0928981025624bc02e89c300b626645bf818f00e2042c09a81071366040c29885550ae61e842ac866e831f049c092807f130204ac49784eb057a063c4e181db00b626642ba84391485076e03f8127031e270c308810b090e27140928b7f09162a8426689b304b21a5c0838981050204a44ac812b125e046c56689a50bee176411086b7056a1afc38b8081021e004c00e80a5137a271c181894e831f049c03f86110216121c4e2812516fe122c55084cd1366096434b810713020a040948959025624bc08d805d159a26942fb85d904421adc35f87890102004c00e89bd129e0be41c441358c220494093807f13662dfc27582bd0c42189c32480710d1a16845e4410b824e01fc4d9861104b21a5c083812513020a040948959025624bc5bf811b0216189c03880f51386017425b8acd03b626942fb85d881eb188427582bd024a049c5bf861100fe26cc31380710d1a1774347855501ea17bc4ca410b824e01fc4d982590d2e041c0928981050204a44ac8b7f020614c427c82cb0236196c40688171032206c4078215044208644d285d9133e17dc03884b90cfe1ecc2ee84410f46186a083c12700fe26cc0928981050204a44ac812b125e2dfc081853109f2046c26e84d5074e0eb41d08aa10cde270c2a385430c22098c07a865b1032203c10e8215044226344d285d90a36289207acb7f09d6049409382bd0c42189c077c0710ade1a3a03fcb7f020614c409280ef0d06037407a810700fe0a9411f87250bb2111c08586110dfa0b4c40986f9019e2dfc07780dd024a04ac49d868301ea041c03f827f13ca09f40c789ee82172dfc077868301ba03d4083807f0e4a1764092812704fe279413e89ef025624ec12b81030a62042c33783ad056227842a48a090092123409a87e30f0a0da209ac12b024a24ec1d6858b0a1604d2158c3ad008e05e439686e70106063e00d8135828a2762085c125025624ec2a18a0900922c9a083c12b024a2dfc07780dd1276040c34d86970cde28542a18a0900922b8a07ac12b024a2dfc07780dd127613ac15e81970342279433783f7025604945bf80ef01ba24ec0d0866f0206049c0cc89e10a8e28242a286fd0c22095c298815705a6205c1b380f480ff04945bf80ef01ba095c341811b024e0b14279807f099e134c21d8441088e11145078a0d0bb2281c2fa896100e2203c43d86211e0a174c335407f824a2dfc07780dd0d06040c298812700fe0854110821913de17644f485f700e203c430886fd0c863c141698817101a206c08384b1141e17e431186790cdd041e095812516fe03bc06e893b0236) (ReplayFast.packedGroup 6 0x1a64275812502360af409a83a7074226ac4d68543148a03fc310862501dd03fe06f8127025624ac08d8437095a055409a83a71356150c522854704c6006c0ce85310192196c07f88130df203320aac127090211fc5228543135504d600d819d01b701e427086c3010103260958127125614c408d84d5074e26ac2a3854304c6291440788190cb5030e03f8b7f00ea10dc1108447020604ac0928127126625d424180c913ae006c06180db074e0eb44fa89ff0217151c4f08261008e1ad2061c1250192275c03f807516fe040c27582bd0186193460440c3886e049409589330036049c4ba84830442111c34c853102360b14279864b1032138423380c28203142c4b340c9824a04ac4998b7f0206049c27e82cf019225540cc819713c2278c2a389f5074e036c08085710b39032603a8125024e25d4241812b126601fc5bf84370442111c34c81030a62046c0648071095603d44f98105020e036c1d383ad074227d44ff89f70a8e150c36989e1148a278c130865b05162e2a06dcb7f00ea04940938071020e12ac4ba848300fe10dc2238699020614c427c84eb0596046c16284f3057a04a43d9881705a6291433585a90b6216bc06d80a1042210b43e54107858a13cc310866b1e050416092812b1266046c283851d020903d600e83ab09d1032603a8125024e25d4241812b126601fc5bf84370442111c34c81030a62046c06480f50a0e0404082c69113fd040627582bd0b1a302207ac125025624cc27c811b09fa0b3c07a89ff0b3a032c2aa864d0ae227dc3ad84e113c61e1c37f864b00be0e2c4e6801305f20d344f940f58a6213ac08d82bd03f6155460440c9824a2dfc03a843700fe040c29884eb057a134425484a713ee27ec06480cb13fe0b94092812b1266088422384f909fa15541ca82fb0fc61f94572864b0cfa27ca065c4fd059e15bc2ce40c9824a129c4fd84d10a6213ac15e85070192162c4ff858d05c903260928467024e25d42418531058a13cc3ed840301870b4c522863d0cd501fe03a8b7f020614c427c82cb0256049408d8127025201fc06f848301c224cc4ad8a010186032c2b2861f0f4e27cc28380c913fe111434d89670fc62b943d9821509561aec2a040cb818601d45bf807f01be04940708a010906040c298812709fa0b3c2db85a30c2a19dc0388a4509563c0c132865d101a206c06582a712aa1a0428d85550b39032e2db807f16fe01d407080df024a280433b8a4504ca120c08185310cba20544d3880d1036049c2d1861500e23c0c25580c3025624cc27c82cb01960a9433f85dd0c3a141c28d80c90b1627fa065c5b700fe2dfc03a80e101be04945008677148a099424181030a62197440b80c3024a04a44ad812b126613e41658ae513e6147c07840c380ea2dfc03f80df024a0384500812912b604ac499812713ae006c06185a30c2a19dc0388f030e262c62061cb7f00ea01fc0708129024a037c4ad812b1266006c0ce8a01020614c427c82cb024e186c30f80c90196020c023804913c227d42a48a450bde17cc2f885a902ae1f2c0618b7a819704940958933059613e430f80c90a0e04a44ad801b033a087437186e70df21f8c2c589ff0a3204144f940c9875a0eac4ff851913e501fe03a8b7f020614c427c82cb0256049c07a864f0196187c03f8101086e24ac0648107075a0eac4da85191351041e09581271256262c00d819d020e0202064c12b024e24ac4c5801b043a04944ba82cb09f2187c283853101fa01744d6810b136a259c3f18aa90191042e275812b09fa04a428c858d007a0e6c57a84290611041e09581271256262c00d819d043a0b2c27c861f0a0e1b8c37386f90fc6162c4da85191352041622280ce82030b2c27c80750c9e187c28380cb0bba2dfc081812b024a049c09480e312522544080896b043a067400d8105130614642c6803d12ee2c44083872702a9041e093812b024a24a41d5812912a2111427584fd0dce1d4c040832505f20e0c1cd897a820b0494094812716fe01d40718951025624a400d81030a62259c3ec87e31036041414380710c62183a082caa9043a033a03fcb7f00ea03d416584f90c9e187c28381030a6201fc2b281050f7204ac092811b024e10dc495886512ea26d44d484ad0d3606841d68967088a00743f186e70ea61ecc041832708fe11f40078ea8820b0b2c27c80750c9e187c2838b7f020614c43dc812b024a046c093812901c624a44308951130625dc34d81a1075a259c222801d0fc6269c373875301060c9c00780050eda04043d6847f1629040603a8b7f024a049c25584a700e217d44bf40f5824a049c53180e31309032e03a84f90596193c30d407f80ea13e4165812700fe26dc32787a680ff01d45bf84f90596049409380e3130a19ec3d3407596fe13e4165812b024e01fc4d9892f019606740d0898d0cde01d42ec87a70a3603c62d0861c80eb01fc0658127025624bc03a819d131a065c4cc82af024a26040948959088e03c406680a303b503c603f80cb0e461844093812b125e06644c8810316fe26cc0d0866f0a8e26fc24583a7055a0acc09289810a62046c37b86f908061eac32d84b701ea270a03cc0fd020a25340664075824e04ac497807900ea2c6a065c125024e01fc4c0812912b226cc5bf810b020203f409a82ab04a6267c07885d9088e)) (q (ReplayFast.packedGroup 6 0x2344f082550332032426a848108fe261c4bc85431306030c2c340c9903214c4092811b024e138432d807d130d0236093812b024a24a408d808d09c20e9c1d689790a8e260a046c125024e0322041c07f16fe01d403b80e1024a04a409380e312a2088409589290d32040c08d808d13c2020c064c48108fe261c2a4897881072dfc093812500ea01dc071811b00fe1a64070812b125204a44a88221011a278403c8071088e040c29884eb057a020c4c38545130607ec061c5550c7a1a3a046c2550332203a041c07f16fe01d403b80e1024a04a409380e312a20884223812b12521a6408185310236096432d880f102e06840cc87b3130627841d3854712f101e603f8b7f00ea01dc07081250252049c07189510442111c09589290d32040c298811b0c6212ac1418079130e120412c865b102e20643d9880f074e0eb40cc89791306151c4f0407980ee0a0c03a84ab0c6201fc5bf80e1024a04a409380e312a2088409589290d32040c29884f9023613f403c847f08fa25e44be85430a92260c4f081a104aa023440785070a12209c4bb86810cfe0bb42ae85df068a25ec181897e80f3040c5bf807500ee0384071807d050612ac318807f024a04a409389510442111c34c811b00f225dc3ad84e110361e9437f86810cfe17742ef897f01060f0c2354083824a04a4093895110c204ac49487b909f213ac215842d060602844bd80cd0ac6043a03ec1270256049449483a7075a25e42a1898280f301dc1418075095618c403f8b7f01c20494094812701c625441108447025624a434c84f909d60b2c08d82bd003a0eac3ad84e110361bfc33f80cd0bba17842ef80a112e625fc21685b3042101de03f869900ea2dfc09581250236049c21b8447044201dc2d1807901be120c499861500e212ac07a8075024a049c5bf810300ee168c03c80df0c2a01c4255812b1266120c03f8437088e1a64298811b0caa01d45bf807901be0494093810300ee168c30a8071095604ac49984830b6e01fc21b8221088e1a6429889f500fa042c092812b1266046c4ff83ad09d1020606783e71b4e1bda03ec12513ea27cc43a812b1266111c34c87b909f213f4009801b002a275c75c8b05020a02041a787f905da369c1f389f880f301dc2d18b7f00ea10dc3dc812b024e24ac4328079003a00544d4807d08fe11f423089ab160a0ac44d7407d80ea2dfc092812712ea1ee4095892b086e01e400a88651d72007400d810300ee168c30a8071051a12b42db807f0442111c34c8531023601f4040880110061ecc40783a7075a26ac4da85470a86098a040c7c90442111c34c87b90236184c28a8e7503f501f6093812b12562dfc03a843700f2006c4c5812512ea040c03b85a30c2a01c414684ad00fe111c34c8531023606840cc819700fa26d44c789970eb61ecc2a28747102e291437480fe80f304940938b7f020601dc2d1861500e201d44ba84ad025624ac2db807f086e088422386990a62046c03c8081136a020c1568199131e151c2a289ab0e6a2912041c127023610dc095892b024a25d42568081136a0a3406d83a701921c444d5408183420eb406d407996fe01dc2d1807508c2117c2d28c0a80ef01fc5bf8075086e08842238699020604ac08d8127018612b406f892b019626d40d083ad00ee263c03c80db090211fc5228549135501e6093807516fe030c06f8077131e04ac49580cb136a0eb4256807f086e111c34c81030a6213e408d84fd002600744d48079148a15244d5847f0d221eb42838783069e0b741b2407980ea2dfc06180df024e10dc095892b0036262c0098077131e032c4da83ad034212b403f8221088e1a6408185310596046c16784810d2213840778507101e05c412f813d133501de093807516fe030c06f8437058a13cc03c848108fe11f422f8a45135e19ac040810316fe01d406180df024e04ac49580cb136a0eb40d0886500fe10dc11084470a621ee4092807701fa016c02e80cd132e26b437d81c30d7e269c03880830b0e155c02186b28103049c4d58865025624ac3dc801d002a26a458282ed0b5e2f9203bc12b024e24ac1d681a100ed01e6095812700ea2dfc06180df1256032c4da83ad03422194256807f086e08842238699020614c43dc811b026a07ec3ad84e10f66262c3a386c301de0ad412d8079002a03fc4cb855b0d6501e603c808081ff049c03a8b7f01be2194095892b00fe10dc11087b9002a051475c85410e7a028c0de81f881df01fc5bf8075086e111c09581270186037c49580cb136a0eb434c84ad0236088409a898b05120a144cb81450a81032e095812700ea2dfc06180df125612b403f84370442111c34c81030a6213ac092811b057a0554077898b019613843d687b30d861bfc3c1881702ae263c0cc81071356150c07f8a4504c61884312875f00e20a243478571132d055e0aa812b024e24ac21b8221088e14c416582cf0a8a2914374899b027a033c009801d02e214744d441078256049c49584f909fa0664025808306d6004c00e82dd135214741a740ff82aa14c409385470a86098c32d8a44819701d45bf80c301be049c077898b025624ac03f843704421a640818125074e0e841d589ab135a26a42a3851d131e032c0cc8071051a041c06440ef82062dfc03a80df02aa04ac093892b095a01fc21b8221088e) (q (ReplayFast.packedGroup 6 0x38c05940cf891e085c3c686a71df6101c21c81f7047617b42f580b10ac612d406786808d571aac2f5472787c2376a38bc69716321c5a392c2d70a0a1ddc20282ff05c20862391c11d024202aa168c4c305a11c76293859b8366166a38bc3e30d2e323a389c40507911c463bb8793090e0b8410b470f85ae003c00244458a5a1112386c52d1bad1bfe6ef852f1bb11bf62028c228c6b19cc31a46fb8362022a37bc4c30d151bd62c685248d770b5c35d46e9881207dc09786b103861bbc39d80b301c62e12332c6650bb51abe29786ae8cf300441f086790c951b9e351811307260c2a110c3e11c09033e11080ce8dc7003c0058c308dc314bc63546df9bd614bc6f2465585ae29b209ec12f05ae04f435881c30e061cec32a463387c218ca36ec3e105050a1e1f08e9c84970af427982c504960a1a361c52f1a6d179611485e48d1f130c34746b5803630e2236c0fd0d6a1ac2122c46d0ea2091235fc4690482194e07e86530d611af635c82b0819f033c37f88268d77003c75c46b787ba0f6c3af46b58dde02ca357ce8f0fba063234fce9b18451a761f18f0b16ad10e6204843917091a5e3df869397262af40ae862b029605040d18297181e07121f1cb5702be05041f1813e8d23303c01746838482366a2bac29f0aea29e233fc2010695137e16b836102ee137a33ec00f195119ee1ec82e88caf004432b46798d721cfc15a467786b629ca32bc12d0cad19be076809a8cbb14bc394465985ae0d84754465785ae1aca32ac0eb015206fa329c70501d5194620481f70ffa1f7a19bc3370611193e07e864d9dea3a82325c7950eda18ca324c7450f2618ce59882e88c5f102410c46238482377a30ac1f70319184e20b83088c2305dc4e9460f8f061eb20dcca9b0371180605980e3037d17de18884868beb0b643ab84868be31b5c38f455b81fa156a2f3c3e1042d123609782d9091917662438eab042d175e652800f1b15175620383e11506121a046c1b10119174e0978469048214b435784448b9f00d41e5803a8b0f14ac6f7457187c228d22b7c6db00c9159639e81bc8ab7102c05945598a561aca086c40b0219152629686328a3712ac07e851a8a8b0b6475c44e189c237222a0c68d0d4114fe1208eea8a530b64002451b9db2019210ac0ad0166085406744ff83e602ca26cc40709b2121a27ecdb90a5636ea274c31306223182270c52b1b95137e28287bd145e1d143e08e8b14e614fc2868e8689bb083c0a544d99d560f3226ac3e11b151226515848914e5134e18983e10915134618982fc899f288c3b344cd8626321225bc52b1bc512ce6eb852b1bb112ae2038300891f101c7568216891b1e4410b448b85d23d0424344898a721452243c40705fd120e0688ae915a202f2240c423061111fe0f8827101311186116844f1db5111e07680e8888b191c31c44399d260f2221bc313158110ce16b874288071de417f43f7832605321f3c2bb0592058c75e43ab851e07121d4c39310690e760a68a6702910e2e0b4814a870b0ccc01b436b851e0d9a112c6070449034e06880d30172052c0a681a502e10da61008a3b02950d9e148814c869705940a543278a5614bc68c4325853a045217dc129024e025a172c1a701150b56208833506110b4e09c8a290e390b4614f868e859b1db435c873f05610ad60e782b085671c7c39e82b18272053c3bf8e70855f08cc30f42ad99e214bc67b42ab880a0862154c33508320c22153c39506150a96363876f05fd0a8e0638028819b0c44066428d9d161cdc4b4428b86720c22144c24108d22022143c47900e10a0e0e7827f848211a4306427d99ee14b4677426397c20ff2130cedb1dba097e227830484b71e545464255801639ba129c15d17f908fe0978a5a847314ac75a4225825e1daa10cc2db151d07ee29785e683b70b5c5824081888202020ebc12303f5070e0978f2c833304b474440db8332036a0d0c12f000906760ae8c00831f048c570417991c6055e3df834a82ab0ca450f413d85ae2be209ac12d15a5043e09087c48217089460a4107800e28f2082c2d90fd9040e19f8ed082031efc41d40ff88ae159207ac235059903be226869c81c3128c29440cd87c203265b380c3880a2a0a046c3b50111020e13b849b0cd901fe2c6852280fb0c44539407981a22ba416880bc80ef102c17f4075841e0532038c4eb024a049c15e81030a622dfc03a807701c2038c03c8071010601f426684d1095225ec03f898704b2196c40a89a71812049c0958125125215542b782fb130501fe092812716fe01e4038863d058a13cc03f4083858a13cc31082a900ff1854335407d824a049c5bf807900e201fc03a807701c204a40718951088e04ac4948699020614c4275811b057a020c151827f12de033403e89870cb6205c3d983ad0742260c4bd857109661a3a03ec10300fe1a645bf807500ee038407181250252049c4a8844701060a8c03c807104fa25cc13f896f019a032439782a7025624a4298811b00fa1eb44d380c312f2036c4f08545011a260a06dc04b02f1030e2988125024e150c0618982819b049409382c509e6120423e898712fa18f4065c5cd0cd5030e093812b024a24a4046c101028a25aa041c125024e2dfc03c807100fe01d403b80e10252038c4a88447025624a434c81030a6213ac15e80830fca) (ReplayFast.packedGroup 6 0x88e0d38194836b045c27180f882370f0430040af815e2d7c068872f0e0e0f64090811f024604740f9809d039207bc0f28b8d173639c439e86d70236248c592800d00aa014c1ad817302ee2eec17b8ba305be25741df86010a9d046e0f9872f0e0e0f6404e81e517360724738873d0e8a07bc5c681ed0446026408d8299035a07143a18ba300220b4c0a7803b006a0c340da82e7164a0d6c1b0854f17751d0e04c82f70e6f12845fc4707815e2d7c10380af16be07cc5cd874301a21d2c397809d07f62e8c383873d037e2df412085a317a91c1e5c68707175e1cdc5e78b25001a1d143c982e907920c341ff840506122eaa3a5c1f317361c1c5d78737179e1d0c5c68b25001a0724738873d0e8a1e4c1e483ff080a2eac1848edf061a0ba45d14743953a1cba39bc0af041e2d7a0d6c275038a06ac0d6473583562fda398c73103891cbe0578b5f0e0e2ebc0f982070402083c1058bcf17362f1c06887350e5e0ffc20280bf17562e1c185472f8e5e0f2239ac11b07b2027404c827103e207140ae862b035b06b401a472f82361e343ca86a70e7e1f7c7388bb5039e0f8c5c640af8e0e2ebc0f980af17461cbc399c00f16491cbe16d872f025a015c5c681e315651cbe5408722815f02bc5d58efd080e1bbc3ba8a391dfa3bec3c68217956e085a057c121023a0cbc59580af1df61e341e483d905e339e417847078b662e6c383872f171a073c2d28bc68e5f1cbc559473184ea050a383c1f30b662e6c738873d0e0e16bc5ea811f023a2df412080e48e5f16cc5cd8b7d0392047c08e81f31ce21cf438380e50df309042d78bd4844f089c37c472d84ea1c421d5c22307551c9e16d8eb88e4b064c60147178d9e1d1401480cf05d118a606886288e23025c04e849d01f11c3e103814a8df3113c53246e99e020e6a2b9c87310fe178444243b3876615cc5f4469b920e242431388d08d273c4423c4257885e10b422583068487037412b82428c23034405f4601836a02222eace710e7239dc03b45d3852e06a40e2451b88ae185a1ccc39914a913662c684ad8a9e152c13b83dd893619aa1edc491089212ec0ea43ad876a0c1a187c2f706890a2617a82f308922cba12fc4690ca509160f78140847702cc1e68281095a091210ac12d0c2107d616d85d283870b6c0e141d78d36075a0cec2c90339065e5df82f6821f116412f40cf818e20a2035c289080e04bc06783110bee17642ea84d90ede1dcc3ba877907ba0f6c11d84650f5e3b54377873b0e1e1c44300800b03ea065c1878efd080e03f403580ad042a0dfc08786f90a221a6c3d5430f98522a7464d41978512033c188812f0bee1de43878692819f033c0cb800f1971065e16b86e9019e37cc2d4830e80d7101c07e851b00d602b40cb810f13e20eb4288471185ae0012349c12f0bea004465242898512002c008800f194a2c9c3498c308c9f003c65a44d38366167a144c28909a60b5c38881a10c960f8432785a30dd23812327c6e90c9d1c4616b86e919e919de186867689a70a2416b86e91bb90a2614485a105ae134c0d0864b07c21afc2d48e0689a7168409782d719e60f84396448b863e054c5d6428985ae33a435f8288861f33b435f8df4851316a46ef42298a5633ba110c3390a4d04f61de8b78819f0a24110800b0022003c09e84070452313c0af8141188a03f40f7853f001604bc6348c6704761c94067830f0ba90a26110800f002208a42d48221001604f4203828901fa14fc63542898442002c622422982023292110c289027a122c2d1822905ae1ba4203812f038611a41108c9289170a2416b813d0dd208a470284d318d108a6144813d014206dc0b4814907160a5c1088c0f0452149c186848b07b215f2219c37d06b10a2609e85a9051216843888c670626381c23484d8851316a409e8407071607cc14484330e230f842464221862617d209ec0a1078604f4110800f0022002c38886dd185e2bbc1f147118442002c0088c5d02023632110c22105ae1ba236ec92705160ce40b484c10a4e11342164221844204f416b85a319ea193e35f8e088443193c09e82d70342088432546bf825e1afa327c2d7025e193c20481f708da33a2327c13d1bb917fe76d84ed01f104f62d4813c84ff072404f413d84fe04f42d08ddf072a249c2ff83e11c0d17fe09782d70c9e1e542ff8c6a8c9f0e545a783c88bff002c002427f827a168413f8395060e0c2c2ff85fb029614742bb427f848211a4327810102be09fc1f08717190109fe5bb827e8c9f1c9c3278ce10dba342a09ec13d1c0604f438883e10e5316846ff471184822a343ca873f037e07cc0a5815f1b2a168436e8dfe8d3b12ec23c464f848211a4327413d8e220f8409e84338b42381a09ec71107c210cc1ff87290516168409e801100161a74629413d848211a409e8c668e5316843934717801604f2219c52f08d204bc21947118e220ffc28387290e5e0044005873105161c5c62b47319b460404641472f825e0b5c6ef872d800a192a394c46904822a343ca873f037e02a43264711825e0b5c1e487930a0a14bc1e4879505ae1c440808c6b00160682388c3c90f2a04bc16b8d9b00220012340c65f0aa5158e2c68520896b10140ec4439862203220ecc01103b10b860b985528477101c16b81f70dd20b8438884d9090e1cf43ba8b850dde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d82383c12b024a04a449a801912451bc60958129068600da360c1cf05a51aee36382468d6711a435442fb8fa60bea354c2db0d511ac673b81e08d5f2bcc17f8a33061a0bd45a446ad802204e217dc2fb17391aa632a83cc8d4b0d6c07a469d858a0af423b80a288070b6420145f583ba29aa17dc69d05f6049409381290be91a760db82c5057a028a34dc7ef0e7119d6093812907de0262338c37305e517b62f68138886f0f8421b465392d20024329465d8b52092a17dcbb1024e04a404c82fb07b207240928129017a02fc0f983ff1431196600381dc8cab00143ca465383ba1cf2125c4eb0495100e00284028c9b101c2058c068c5f1f7c3ee82128c4f0bf400287788beb02fc1e780988bdb077438f400180021c9a155c001055516ee00086ae8ae7000435d4559800218ba143c001050d1516000896288db0004236452980021562282c0010cb1137e00084de8a07000473d44cb800214a222ac0010be9114e0008ea8852b00042a2418980020622149c0010d6508e600082388433000410c425f800219720fdc00103f509760008bde84b300043c0425580021aa2123c0010d49090e00086ac84770004358422f80021c52109c0011d1d08260008a2e83fb00043de41e5800214120f0c0011d8107760008eb8800b000400241db80021b020e9c0010ec5042600081088383000432a418d8002194a0b6c31301e904be00089d2825b000412f40f58002076a071c4f9024e13cc09482fb013207bc1fe40a3848e01c204dc3f507f20752047c15b0295015e260842c8003015c000808f0136078c38380a30c2e186c0b681408137000402b809b03fe08cc0a5409b8002015c2d3809b011e186c051c45314c1026e047812d1b3203d402b822f03ca365c55f861b08a6115c1848d8d080a23fc1f082f51b15023e2d680568003000402b81e31dc61ee40a08143011e071c1b58268811f05740ac805703c63b8c10387311dc100060968057013600042d38d96800304b402b808f0b5a366407a83c30f72140c3038d91014616c40e38d9b046e038c6908aff0e861c3c0a6829305220714134826d1ab211a40008d8b013e0f641fc864d1d9203ec2dd87710d3a22ea000c0f5025a000428183e10e563b241ad86470aa6364a071c057011e028c09685ad1b32181c6c8838b01421d0c0a5816705263b82051c12d00ae023c2d68d990c0e364409680570b5a366407a82071a42102410281ff03e61ee405181c50b62366c0718d8b025e1e346118d58825f03d420481f307863bec35380b10bda031c3388097013a07f413c83f50d3610bc21684c115ad038e09680570b62366c07a840900020f843f383c90f1a1e2c3538e7d031a0ba46ca830d0ac632941b08d92811f015c3dc812d03ba07840f28d97011e081410481c51b32181c6c880a382c605240d48522811f04b402b81e51b2e07840ee808f0b5a04b46cc86071b220e2c0968d2101ea102402b87b9019e1d0c0a681c5053e064c2d8874b0ae636546cd84610ce60a543aa408f825a015c0f28d9703c207743dc812f0142033c3a1814d017a071414f8193011e09ec2d882911b2a366c2d68d990c1615cc33988c511be21ac0fc82430e9e1d2204dc057013622f40ee81e303c2028c09680570f721d0c0a681c5053e064c2d889191b2a366c33985ad1b31033e3a1814d053a0712051c057117a078c09681e51b2e03d40f98207041207046908d9911b210242f587f30fd61bc43c987b101660f341e485c301c611f431682590475026e06781c900ae1ee404d8ee3013e025c22a80a3038e05040a1869704d2095476d40a38392015c1038ab31db5026e02b81c90b5a033c07a812d1b32026c0f982071a4210242f587f30de21e4c05883c9018e3a0a04dc057039216b40968d99019e21a412e812f0b62071c4618d9b042605340e982910e821d1c04d80a103f219d41428919099621fa04dc0570b5a052c461812d1b3203d41e18d2108122414217809b089e08c476d842d00661304183409b81ea0f0c42c809b0146112459e887e819f072402b812d0b5a1d5c6cc80cf0b62071c3a1826b0c4e0ae412640cf80ae07242d6812d0eae366407a81f3040e348420485eb0fe61bc43c980b1019e0f22313c29300ae1ee41028627038a09e448a429380ae1ee4149462781ea015c096820703fa348446c85b10812366c482862709ee24623abc1c91dc61d5c0ac81408eaf015c3dc87310527071c13582928e63015c10287b90e611cbe39781408eab214c42c85e110b903d602b85b301e91d4622b8b0c8e97241446085e112111d0e0a581a5029918060b0803a852b028c462429386d6071207ac057025a363c0f1812d1b1e0a540af8de102b603d402b87070b5a0a4c6f34295825a05046c742939bd2186430388bc81eb04b46c781c9028207240968d8f0f72056c0a180f50142180413482558522300a07ac1c9025a363c0a787071bce057462f80f50dae378402b85ad1bd209546e2814302b61864303890307ea05643dc8d2d1db6025c3a18275038a08140e388c305260a5405185728e8737846f38de90c32181c42c472f84d2050a383c5a700ad03d602b85a7025a363c0e486d707b2027404f8de7094603d42de85bf12291b5e0af81408947128c13c80f88c03015c2d98d2d040e071a14cc2990182044a1e0c1c11729) (ReplayFast.packedGroup 6 0x39c5af80af029602bc06880bd084e1064090811f02460eb419980310252248407b876b03690eb60688037075a0c1a073c73301cd1e8e3d18b8c8e471b34377872281cf0b6c08f8b4116fa01ac0738b9b08d216c45ea47a3815e2ab23d0c429054d02ce07e87df01661e7e37987f48d4303f4501429b83261a8414d814c8aaf0c442ab45d583ee17520ffc31116cd05ae0b5813e811f07fc047403982d200e22b7c06f0ade09523cec0fb07fe03123cdc52f03c90b3e13382ce8f2331346af831b1ac51e1622b861a851313041444655818e3bba1a1c655079100e60a48343146e00e41dd8bf0888b14b410987d108891e0e5658ad7065a0f8a3c0c0fd080e3baa3bfc361149d1a163038c1d03c1164e04982f4810b06c404243b98d0a3a9c5e2859307711dee1db834c8ee70dcc6a243af85e60bd41d7809a8edf128404c427384e6050a3b5cc030ecf082c3b1c29d01791d7e01d8035077e0d1223fc47f01391d762bd829f0aed0b2616182c903e11d6e1b081771d450cde20c83368eb339940e78da48eaf2fb4173831f18f91d565fc8098833f067c1ac474f865e16bc59d474b89ea1134184839a8e930adc16181948e8f3c640d182b7032909a61968ad715960aa4260838d04d204a41b882ee853f0a7c346473987d60bda397c54b1dda153a396c2bb0d19198e1ca8ad907d60fa4094841b054d13ce33184f28e330cbc76f842705111c5622581288e0f06cc28e8ba8897f0cfc17a419f897e045a0c7c18f0ef6067a378c4990dd30edc094463988b608d430d451f9b1a375c0bb8cb481ff37546eb85831bb103c628f80f101fd034e0a6829d017a03140f180d286cf099c1488126830f050c0a081c706ce061a2dfc73b1d361f440de8ea10b7e18e200ac1490296050409f829700291abe06780bc8d3b16342bb469185b21ac45b346758016003c617463b8c76084a32ec42506151946636831118dd19361208c6a8c7f2e442f8c31b063e382a2e9c4c50855161626280bd085d155e35882fc8a8f0cc409442998532045a27ccdb9039e37e2279c58d0a9513ae65181771ac912f625e830a88a70344396809687e716a42ba860282c305840b2812687c7130417983af051108ae160822b0e210f6e224842a875b13241da8117057602221c2c333075a0e1200ac0150d210a2600a82888137005404d43ab802a174a17dc01507b50b3e00a83aa8597005439742c5802a1ba2067c015019d06b600a81ac857b00541f14269802a0fca127c01516c5092e00a863e849300545cf421f802a093a0cbc015032d075600a89ec83a300545d941c5802a16120c3c01504d1055600a8154805f0054017417b802a087a095c0151e5104a600a81d4824f00540e241258fe61f2430381250aae2f6c288814f061a052c18481f307fe1f7a092c6070fe61f2477385e907fe07cc184814b061a2a7a054c01507260e540ea849b0151041e1b982f68153152c2a980a3835e2ea2023c13f05e6151c292404582f606cc09f40418be2041a00bc14f00450056023804516fe01045e880170b5e1c5400a80a317de0b6c20480050f2a29a438c40a3808213e417d84eb002e10c42d78715015203f40958015024a04a416c840b014611b44af8939061a07dc00e80370b622c02054c7150082005c00a8b4b16b20b6420582550476100c73b8e9b061a16bc5a683c907b21c54205812b025200dc35740a3802a1c543268402802f02a416282bd0146005c27582fb09f2010423b842d054e0bec02082bd059602a410882cf03a10116054804480830104054c5b1002f0b1415e80170491013e35884aa808b19d412540178cea011a00ac015008e005c022800d000e1bc457d4045802e011c59080090de22bba00bcb27002e1e6c0238675009e001c5838b010e2a0bec27c84eb05960af4108842d162e10240fb8044802f011c0958129068605bc01e401589e6005459380470e2a0bec27c84eb059604ac0928127057a04a433a879b009e08442168016809f1e6c020c0470cea197200bc017008a02944a980411249011609581271346010449e40178e2a04ac0928127025202a45518041030d00562798045002a011c17a83d90e2a1efc58586750f360fec5838b011626194432e8b16802b04940948707002a005c4ae4045808e13cc098871505960b1416782bd08a6011439c8675165a102432e8b38808b011c02282ed0e3101160958125024e013c494804512f1013e0958125009e010449b445389e62c9c3cd8453008e0bec27c84eb0cea197421644f3971e00345934453825604940938939008225fa024c00f01e9011e5d280470022003c0058b210f7e2bba023cba505ae011c1ad804881c714ac0f240718a5a0792023c715058a0b3c5938b4316fe03f4023817f01c601c43cd869c80a3101c0e94049824e04a43dd8452808f01240958125024e01444bc8047126d01460958125024e0144025892880e301c4593424d880e1aa2124c24d09e501c65bf8ba5001e0b5c1248715058a0af41268b4300e211740c6474188121aa2024c12b024a049c4ee896d009224c239cc79b1641092612482370b6613ca398c0fd0ce6221a073c0fd01ce090a279c07109d613cc23c4249964e0b1415e8249173a01c422e8715174a2f5c5bf82d7001e09040c68b428e57015436a82428e4f0034281471585f6)) (q (ReplayFast.packedGroup 6 0x1bee0bb87268adb1f5c2b641e78126079c76e82f48df31c7429046f188de04a2308c36101e90a6621483510c22034426482988dc3328c658824119851b6610780c48d9f054c00481388c4f0b6431342c789ea0b1a180c2d90601025616c80948d9b115c3a5465189c61d3a0b6c00b02d917c62f88650825b0b6c09646bf85b61afa365c2d90425196616c86588c6b14bc31a416f865e05ba071c2d901c519d6008867487830044174428f851e0f022e4c4510de100ae0158bae805b00b45d543bf8b92152a018c3bf00621bea030c89f10da0174030883117e22262358cc2102910d0e16d83428d5f0efc04346a1803202c20ddc2df090a06ec190457f8982130c2bf408982ee33ba01bc089006d1a0626084c30aed10f622583bf0251063e21e818e8493105c09441b186de04a2044c129089e022404381b10491197e0e784368c3b357c2028d608b170b6c0008e90873f0e7c2c54601835e1672249c493097604a22a2c2db0a890c061c1852f0d620c022e9c1cf02ee25a400689ce8adf2b9c138451b85ae189a23bc47706b114161b98f150ce113563a287930c6512f60f7809e891f0c6c75d827088b7139c22d40d3840e1d0c0698126875f0e4c1c6809b075e055417b40a38cbe0bcc34080a30a950bae16c8292858f0d0416380d90c02022202cc6d11cfa016417580ed1dad121e23c835888b70e5c5e243f580ee1ddc138423588b608d430e43e39b1e13546cb43c9889611342b143ad86da04a21c2c51b1da2185a192c2db04110c161ac82fb06150b961c1848e809f0b6c02742a587de0f5a138c2d903c9099e1c68ad884a71b8463242178622100a057c26706d61d0c057412188360fac09441098c8e1a82057cc0f024d02ae0078504812b038c1c18b0280af0c2402b830680d302540168bab00562ebc0558ef100d20f5c25e80af0252039e22c80bb853202fa057c02b175e0254034846f07ad01a6055830d00d22e8c0578afd0016048409183d9054902be04a80af15d200b45d580af012a0484091811d06120c2c0a5814d006200cc49184c9064902ae0168bab012a0c22034c095005a2eac76f8095005a2eac091811d15fa0c2418580e706fa1b2c76a80ab00d20532055c02d17562bf404a830901ce1b3c3e4830d01562d7c5658bb500562ebc2d28bc7041e2f3c30380bb0a2d02ae57e802d175600ac5d783ef0b6616ac5cd82f5179e07dc39180e6812b00b45d5802b175e108c5af8b7d07fe048408f811d015a1bb438180e50b661be45cd408b87b20f5a016c02d1649019606880bc805b00ac5d7802d0b662e6a016c02d1746003c16c802b175e16bc5ea8b7d023e04741208108805b00b45928065001a1e8a032c06505b22c9417b835b023e048c395406580560fbc5d7402d95fa00ac5d783ef164a0b640908123000e022a015c12100562d7c055811d00ca2eac0568efb0f1a1bbc3ba802d17460246243802f861a085a015c065005a2e8c1e1802b005e02545cd8091036b2ba406885ad0b0a2cec17a4095805e00ac0db809501222ba406881b5013202f413884c5022e0ae415d825303e10246017802b005a2e8c0328afd012200245c682bd05ea0bdc278877a812b00ac04e80d115fa02440038b24812300b45d182db0242048c045c2550d922c7c012402f805600b45d180ab00ca2eac0578afd164a001c58f8402805700b45d182db07f62f1c0158b8d005e07cc057820715fa2e6c00481cf0be900be017802b171a00b45d183fb178e0fd4055806507860b6c08f811d012a03440488afd0012022c4b881cf1736071c11b810916f9022e08f8123016e267449681cf17361c3c0e381b1128e139c0454095818202f42e98ad100e900be0168ba30156048408f8123023a024c04a895712422544262809b077e0eec179402b87b202ac0328bab057a3b8c5da818717360f243c687950d921cfc0158141027e07240498e7103e6051c3b1802e80570484091814f02ba2bf418d802a830f3b8c10381e3030d02ae0328bab080a2f3c2038b5f09ba053c03a818b041e0ffc0908123023a2ba457e8b4100c61b64363802b00460c6c0048bb5057a2e32032c02d1746048408e806516be0b941978afd01ce1b2c3668ed50dde02b405583ff03e6048c08e830b029a0df4034c18b00d22d020b7c16f1dbd0b960168ba303d30c240b7c3e3060d039e0908123061a0cb40158bb50177053c0a980151719019605d802d174601941c2871881770344032cafd00ca2c9457e82db000e02ea032c2db164a2d040038121024604742b7825506fa1b24182830d004900b60b78afd0016048409180e703d22eac184830b061a0df4172802d0d963b545a08123023a0192172c37d15fa0484091811d029e05240c58b41004a297c03441e982de2bf4005812102460c4c0f48405004a2f3c36487650b4229745e342a590960092073c0e716be05bc1ff81e917562bf400582db01771aec0908123023a008c012814f061a052c0a48307044e02ec49183b505c907a60b78afd001604840918313054a00920b7c0e716be02bc0b783d907c22f1c0dac0d1013a07b40f486ae82df039c5af80af15d203441ff81b517560f243c6878b1cee39f41d68b8d02de28e401d416f82de2ad45da43ad8022039c5af80d1036a2eac174830d062200ec0b48bb4836b02bc0738b5f15d2) (ReplayFast.packedGroup 6 0xee407b830b084e0ef41e383b70092106409483910a321e9c12b830d07861c940a58149022e081c13085b50cce176c0e48ca31ab21d6c6b242579aba249c18583ff1ba211a413c4237872a019c1858419084e0c1c3d08073077a04a419a837506b20c1424b8107070d0556007800b1855019e1ca80f70092055415383ff060e0c34033823706b20d6c07a800f1946330c0358c2319621e2c2d38e7d05c632fa11bc3ff0786117425d8479092e12443548011001e328c652806b013e078c6584067872a03dc02483c302aa0a9c183830d07fe346c64e8d3708d2308c00780670f1634cc73e82e706b60d6425d85a104ad055602483c301ee0e5411b826702aa0a9c25d82fb08f20bc424b832f021d08de6948d5d19ce012407b8dd101fa11a41538cb307fe0f343548eeb0f1a003411b83991df6362c0f184ff038d09e662d8cb3000e1aa20aac395054e0c1c1ac837302a906362fe8bcc821f027c07c8098809304241ca810f009232dc0078307061a1a941ac410f8212012416e80f7072a0c1c15384bb089611e42778497092209e419a834f021e03dc084804908ba1e842d682d7196e003c0c6427984f20e54183836907720eda1e3cbc50e5a167a1dcc51d09a50ede09f8b29035d0da61538395076d09e607b810900920a9c1ca8307061a0da413c8581076f15dc2fd807284f309fc1b38d8f1bc632dc14f836104f10da6084804906ce03dc15384bb08f2124424b84ef072a0c1c225845d05ba0b5c19a834f06d206340848049054e12ec07b8479092e124427782dd072a0c1c2258335070f201c1a74369854e0e5440385ad04ad06366f58d2d19d635846da824103190d9e008867c853f05dc65b427f9bc614b46f54279899e0b9a039c0f7072a15ec2bb87a9053d0126024839506160c1c20883c706f501261ca835906b60c1c18680730092328a039c0f7072a09e41b385b30b4a3cac1eb86a306b20d6c208841b03620c1c18683c70252127c250847b0b560be402481810dc2330c1dc80731932191c64d40738aaa03f44ba8a0313ee27f413280730c4a12a43848a050f0e0a7c1c3857b0742046c499427986ce0e5479580f706160c1c20d8411061a0f1c1bd812906b216cc250835b1a3609e4173876d0e7e349c69b824104fe06f213cc00f19390426084827906ce0da408383b686d30e541b48307078f139c07b8395077a15ec2bb830b08420a7a1b4c369072a3cac68e80f71a9e0f5c1ac85b30b4a106c20886a303020e640d88d4b0252351c32384a1093e0ee650189b901be2a221bdc4730de10da61ca847308de04a4208830a84f30e5413c835901ee0a9c25d848709220bdc6e24279854e09e41ca8369060d09e608483950a620dd413c830b08321ba2084c10906f60ee41b98dc4877304241bd80f7072a0d6415384bb090e12440838dc486f703dc1ca8307054e112c210841b03620d64237837b025106c61ba81b086cf0e5418382a708360f3c2e4835882130d9c08483b78cc60e5418382a702aa0bda084c0f7072a04241ac847308de0c1c153844b084209ac1bdc3bd0eb904261538395060e028435180f7076e0dec2d985a5093e04241cccdd11de63572084cdd11b92339c0c08dcd021235721b3c39506ce0c1c15383699b8a05563d381550986116a1b3cdc5072a0d6407b82a709761a4a13cc7731aa909ae094837b09760d62130c19106d2049a07bc39501ee0d6423a8471060e0a9c22583c680cf003c033424f801e18420b5c16b001a001c628416b994e002461a40f9845a098207bc16b01f203dc1ca82a70c7a11843b7875482d703e41ad80f7072a0c1c185842708321ba412783b70c7a05541ba84a1093e026405c816b015e190a0b5c099045a0c1c1858419069e0c34795868904d607ac0d7816b024d09ae1358dc505b637246c58cb319ce085462d426b8cea03d20e1ccad07c2329a044cc970112337a07cc0f7072a249c18382a7049e112c1db832f0c7a16bc07c812906ea12841dc810f8132034421640f989c60e642bf84c30eaa0dec2c885430c8608b41b340f7872a03e40e1809d013e043c135827901ee11dc183824f076e190c34381288dd30c1c18584270dd111de1ca810f06b211d418383c782520ef43208576838716c41ca83d9060e0a9c18683ff0c7a11dc1ac830508ba0ca419981c305ae1b8c174876d0ed23a6c0d083c71b6918f618382ed0f5503e607c8395060e18f413382ed060918f607c839517c20a9c3d5847706b2124431e41c39b8a32cc6d88c5b000e070a3d5c30717c2172424c841b0c7b168c1fe4391872a1e9c19a8391060a12641bd40f9872a027c07c894b09420d6219ac395057e1a742c687a90f560a7c31e854b06de0dd4183833502511eae1ca869d0bf60a9a3d4c681054d06be78c8185035e15ea3d3c39515ad1e8e0ac815b024d1dee30d8639089a03021a1c3e108120d0a25ac3e109691d960688abd02ba069a1e5c20f15d1069e01d8035034e0f2a3b1c40504e21e4c611474f89ee2f4c185451b8626146a3a5c0fb00c90eee1dd808680830d840bb804113251cce0b081488e570c7c5d6410587060412059c40901651c9e1cb81288d771aec014472380120034619471d8a5614b473546138656184a38cc23117fd1aae303840903ee1aac56f470f85b6374a2b5c7210ad51b3e36781350e3d))) (q (q (ReplayFast.packedGroup 6 0x211c33983659a2601bc644425785b601240468d1506ee335c1f28257191509ae16d8e5b0b060f94134c2db19b2345c6468257810a01bc42341f99cc219cc731405b85b6012404688f31226016c68883e5190e0214669806f109d02de2148e9904d22b12046c1b3016d016e29c8535114e247c13b8ecb0cd9000e16b82db1b8a000c153842305ae34a2001c2a705b60b5c0fc82d71b9e098c16b8dd10142007402d8257000610c427184e70119000e050805b04ae10bc0d9801d05ae0b6427a844b089a3c4c2d285b31c5a382c0fb800284af06cc00e82db009202de3838af7060d016e02d8260811b1304135405d8ac222e202dc33d054e104413186f700ba02341b285a504c61bdc050801d05ae1a8c05b867304ae221c42788b91b8e016c0af80890306229a05bc0a10d460b5c6bd80b719fd017605082630d460d9402e8031060d0d9616b81a5028a06541b585b30732238445f81f7078d017602e83650ce6244c2b088fc86cb0b5c6bd805f19fd017616b88af106622e4437867300ba33fa19ec067054d0cc61988878821f12840874335866a243c474850d11290cd619a888f0a12224a19ac50f0a162392199c3bd060d0cc644085b91105017e07e88771056017c43742f19142228c285888884c716bc1b2833d05b601242d1801d04c6099c19883330b2e09241cd82f10252129425d84c1098a0cd41c3842700ad0e1e34c82db05b20cbc35782ed070e0e8c4808847121623dc43e843f024611f41d0805d0f5a1e241c4438785b6395c6878cd1190a01bc1c343a386ee0e8c2c186071cbd0e8e73286071ca90e6e2d1833d06ca098c198801d05b6012413383330b2e243c17881290982130c262842711f2246c440855d1a26355c07e8d8685e30cf4131844b08920bc2124c42504910dde7308e670b063962199c32d0df10cc6133844d025213042128ad7166d098e16d82d704c616a471c426384c6177416d82d706ee35dc1b2801d19fa0cc46a286a301fa22042268ba104d50cc613185dd06ee0b6c19e82d706ca109c20c812919920c1c19e85a305ae0b6c21e8333066231d459b806f1091098e16d82d706ee35dc2d18e3706ca0cf43038e3104c633f41cd8d45084e10642a383068737007405080fd0d4621e42de85b910e22c3c441437785b6168c16b8e37067a012400e836509820e341818129089a105c71c86f906ed0e1e42085bd0b7220dc587884c86ef0b6c16b8e351c6620fc54b8e3086cb0cf416d82d70b5e371423884ef06e207441ac433d8b5e0da2190c447013d0a1619e8128846f34e467c80fd1ae106c646788dd0b72236a089c0671ba502c61b883ac803b00741bb82d705b616bc6e2401d822608dc058841b036200741ea835884af0b5c33983870772352a00ec113046e02c420d842303621a8c03384210dee007428383770a620b5c1c6830306ae04a423d85a50c2e095c1b282851c7e352467f83211c790d9616b8e431c82353c68283218c0e03f4440428585ae0a143398dce850b0b5c479888711d6243448d83a3023a119c34c844306c9095e16b8d7f1b0235ec1c88d7c83771174219401d803a02c616d837704ad00762d2823700ce06ec2ee80b10dee0a1419080c7046e044c20d81b106b20c0c1c68c0d08461a8c1bb82d705b216cc1e8839903020b8c46488cf11c2232c41c84b90d2a00740c7432187aa0a160dd80b1018e08dc03385dd076e16d44e082070ece2f9a0ddc23706ee0b5c16d81bb03f310846e241bb846e0ddc16b82db1c72340c2118d4d0d4635fc05bc0fd05c502c611b806706ee044c16b82db0bba1bdc05881bb1c6a38ec7188e37076e19cc213885f077606c405c80b70c12182c47985b5118e221c0db82851382052c54981f90e9a1d4c19088eb0a3a1cba190c2d705b20e8c19041bb816208dc03385dd0dee0ddc16b842316ca353c6a58d490ce60eec3518609037502c611b80670bba1bdc1bb82d707fe02841db86a307720e6c05881f7077616cc1e3ce110ce6383a1ddc85f0c72246a1cdc0a1076e1a64304839a87730b5c6be8e3d1c821cc468043b7846e019c2ee86f706ee044c16b82db1c6a38ec718842d0ce60e4c2628335110e249c47e83bb19fa0174427439b814208dc03385dd0dee1a8c0ddc113046e106c0d8837705ae0b642d983d107aa0d6418182e30732060408e88c9119e238446583a3097206ea1cac18111510d963078364872319cc1c3c5070c0e185c48d4377846e0dd6083837304ce0bec1ac83030ce108de11b836985b21c3a19ac4bb09820d62171c2d70b6616bc0c0839910e908de11b82a785b20b5c6e1423782260dcc11b837b06b2130413cc739025108de1b984ef09ce0bdc1e7823702f619c208bc377067a0bca058c0b10f3e17aa089c44b08920bd408b811284c30b6c12bc2d71b89044e27284ed05ae0b6c16c8e2902260f5411b411389ca044a001c2d705b2000c29388e7029e1b046ce411385b20b5c6ba82db1c5210546a184131c5e113427a8cfb0736044c07e83c9110238ac30385a51c5908de1ac81b10892113c3aa411785ae0b6c2088dc481ef086455c869080e7038c1c18eba80cf0e5407b804905b6019c18387a10616109c03983ff077a08dc1dc83c7124e0edc3d382570cea045c3598c6b1b36330c67b8dfd06c2085208bc39500ce08dc18387a100e6) (ReplayFast.packedGroup 6 0xb5c084801f06b20e341c982c508f613b424d849d00c21d2418480b70aa6068c0bf82bd015102de16b82db076606ac04d8e3280c3000c02482db115a22dc45888b310c6129c23582650f4a203432d85310a7606ac5bc8898803f16bc00f82db05ae018408480b7093604743a480ca823b0124030808d023902de0248061011a02dc08ec5b300060b5c1cc8394816f018405b801d061602dc00e801f05b60b5c030810900920e343a48309108a02a42a9854b0b2a0af40bf40b7816e0ecc08e806105b60b5c08481aa823b0b5c0248061011a372205bc04900c2023416d82d702120c2c02d814b052e1d1c0ca81a9016e372200fc049003e01842d7808d05b60b5c0848003023a0c2c00e8121031e06ac24a874904ee22b444c8539116906ae0018049016e1d1c0d5418f80c2007c2378473023a0c2c20883330251048616b8dc8823b012403085af011a0b5c2d98399009216bc00f847305b60b5c0308109071a0dec2d5868b011a10442d984350006012416d8181119e22a446588d311c212145f184b10d2a21d416a86cd0612047436988db08b204842ef8855074a0294206401f809216bc030808d00060b5c16c85b30732060446788a911960d641c985751ce62f8c47083d710720b8c34a84b900b60c0c44688c9003e063a11bc359043f0e3c393406185ae0b640308dc283f30ef433840b7809202dc0fc85370a7623b20fcc04911e214e448841ab915a22dc29a88b4800706ac001412b876204aa05bc049114a02dc44e400380060da20d8c2f305ee1a5c15e84510699000e0c581490006016c0d241ab800601860248e7e80bb19c42cc400385ae0b646e1806100ba15540c5814900061c1c184406180ba01842af82610b6616bc090c2d702410186153818b05ae01841308393029a16bc2d9818d07320604470406183160524001830a80bb017419e82d71b950176024806100ba0bda0d2c3af061501860308049011b02341f4832b05dd0236133808d072609e20cbc04b196d018616d82d702123792024c35300920c2c030417b83e60e2a030c061054d04861cc818111ad03e62c18e5a80c301241a9830b00c103866898d170ce6345206fc0e11b65020e137818480c301241b483550549017e22c875480930b5c024801d1b920b6c16b805f02120124131801d1ba2372c6e284210dee373c33985a51b9a191c75b891e80bf0a9c024c05b003a0b641b6808300920cb402f8173027e147a02fc36d0106087c22580b1098a017c2d98049065a098c0c082d91abe36cc311889b11aa21d448e80df10c9017e1b6808300920cb41b4404985b60b640248dd301060dc40bd844b01621314261804905da016c131801d05b216cc20e841f0b4a0e14334845b0b2e017c0c1851f05e20184683405f83020b64594813f1e320c8c02f8331036208dc070c6231abd017e16c8d531b0a017c685404981060bb42258add0606012420d8423021e04a2024c0830896012421280b080930b6c6f08121003a0b6c0248083089602c426284c306e2087c13180e101f20b6c6f28deb1bd20e446f340e185b60384336826d032d03e622580b1098a130c18183710dd20b6c024821f05da2b7413185db0b4e03e45fc8181032f37946f58de90f323582090c0830896016c60b814a81070bd41f7836905ea12640418249003a0b6c02485970892048416d805b1bc20cd426b8b3681070a2456b82f500bb0b6c16c8ed280b70174001805b06a61ce40bd83ef05dd01760018bb900b61694001805b032e02c40d585810d02007413183710cd2107c26284c3010a0b6402e891f11f6220c2ae8d511a1203f46c1405d803a098c001805b010a065c1b684930162107426183710cd206ac2c08681034a131416c808300ba23f42af826b115e393468687470a6e0182041c2691ca50176001805b010a007416c805d0e8e057c28f8082834b0b6415781f904ae09a413588fd121a017431681a5032a0a44470426b8c4a157447a42699c96191c727425785b2247c47d89170aba394472786071c8d07e67268e530b0639220d5c01d04c6000c0cb83710cd2016c05884c306da124c04281ab0d0206cc789851d07a20bd20d5c2d90b36242c48889130c4a377a0cbc003032e016a02ec55d00b9065e1ac83cf032d02de29a88a0810b021420d841101620e34181812105dd021656c841b082202c4042408d84ce02161bd835880b70b6c1b480490006098c00e805b1bc637946f5808504ce166c0468de10b06242c3188913098617ec345408d82be0b6c00e8de306d2000c0c18d8f053e0b6c0248de51bc602343c189891bc1016e16d82631bd60da4001805b071a074202dc2db06d201246f2801d1bc6016c0c18d8f053e227c041808d1141020e131855d0ac2229c168889880b70b6c1b480491bca000c131801d04ce166c02d81ab030a020c15b88d7119a1a3c2ae88e080b7000c1b48267010a0b6c02d80491bca098c0a1835906e2092437b8de90ce6238414780ae810b12ec0cb844905f602c419482f2810706ac40e405b86d200741318003083210a421380b105b6012404680b70dee016c0fc8cd505b6012400e82630006106421484270162023405b86f700b607e412b826907ca0b6c72e808506ca20f429c85351062213404182f683f3095c16d8049011a07e4339826a84d30b6c1f2808504d2)) (q (ReplayFast.packedGroup 6 0x174c14682c509360b846fb446d8b5e11b423b801108fb14bc0d0822e88ef0e6429781990b4a3732237c5af08de11dc2d58d5904820e1c1818d9888ef16bc23784771b96004417c85ab048e08ec745873b0562073c1e78241170a169473644778b5e11bc23b847b8022105223bc5af0b560e641c383031b9d11be6cd846d9ba2004411d873b048e3a2c15881cf0b4a381a181c303170911ae0d3814883b709ac51381da803b1d0c00e814a889303f438080e4888f112422344679afa08946bc4461999a0894665444d800e31da21ec43d088505560aa8c9f000e312a224c00b001e30ca223cc6d000e3312222c44518f6003c6204445800e002c66744439862003c62d443f801610f60038cb285730ae4174443b813e10d60a08735028510ce09381910e6510c60fb826a885b003c395442586e612b2115c23104551086007848a870f0e1c2eb441d86da0bda02ecba900b9106e1b9855288330dc439c44178cea05aa119c00b0ec10166007805881530ec405441b580161c5a078c23301e1047e10381b481e7047c079441583ba0a3a1f3c3e707162c7451642a38d8e091a113c0050eda098c11382a2851b073c1464413800a192a018c17706c200c2207c77715550b2616182c90e21089e0a78226881b07cc3ce40318062091a10bc00f042d0fa6416824684ef073c13b43cf9abe019c6b343cd83e61d2a1e4cd8d00ce36521e3cca5000e313a1e2c3730a9d0ef62d48d9886430f641e28320877714ac65e43b982ee098a1dbc5a3197d0ece2d78cb6875b077438f43a788ea08da0ddc1bb1d410e963ca87790243048438940318062098a1d1c5a31bfd0e862d18cf287371e3c07443958a5608ba146c28d02750e462d18dda871b003465a43898a56137a1c3c011001a32ca1c2cdd300ce37921bbc3eb046d0da60b9835b04b9032e03a820f06a2032c2648be286cb07dc1304341861a2c2219ec4050d510cd61ec85c50e250cce006825686630774159432d839e002409a82b28647073c17d430383ba1cf217dc213045e1cec35e40a586fa0c3405241b98e3e1cf40dc86ac844305a411042f19ae60bb468f42ef840e0e2a176c1f704ed0b8e3db81e085b71ae411742d983ba159216bc35b14a50b560e783e10c190b4674d823a857339f410442af800a1db2001c0030aad0a9e00186ba8547000c2f6429380061bea148c0030d9d08960018224851f000c3cd428980061112142c0030d0909e6001863a84ef000c2fa4071800601c2136c0030ca509ae001846c842b000c10a4269800614a2132c0030a91098e00185028343000c0d04239800608e212fc00304bd07ee00181fa84bb000c12e42598006096209ac003026909560018254848f000c12342438006090a11dc003047508be001822e8427000c1094209800608220fec00303f9079600181e483c3000c0f041dd80060772002c003000904be001812e83b7000c0ed426180061df212bc003052508fe1ff845d0549089e0b986f50cee09420ccc0030331086e1f089d48043103c01082be817b02f456880c0823307bc76183fb0231080e060814f054503de20280f68357000c0a4814b031607cc12f8a1d0b7506a62028a3283471bd43a8807e832f053c0a4814b031607cc2c4418980060624323835b1592171a0c7c0d107f6063617b8737100d048e3628b6682432ae45b3411d94ba086c5c14115862612d2084c313078103e6001823e81c32e0c38d86ac816f083c1c540a58ac61a7430287e0810f000c202862e80f70d04142406188460f5a02dc31b063e331a025c4bb0e2901263868dde8063072402c4021898e063200fc0030b7e084a00dc173027d000e00f82d905b6374c00d800300b60c2a001c003029500760b882b917cd006e05b83930092099c04d82f68007012405b83e500c20b6c00f801b191a345c133800319b2021c0378833028a012405b83e500c20b6c00f801b191a345c66c806f04ce021c16b8109004220bc00e8acb1cb6054c00a8da880430b6c6468d1719b201bc7318e690006021c4198be91d6203e4423401b806202dc03082db05ae042400f82670e9e021c00d8145002a01ec00e8be91d6200842f2804a80430b6c0108847109e20bc1bb86731caa054c6d2407b828a00543a782db06120c2c565832b0da6305c025802110862124423884f105e142c2ef8e5880970b6c03d8c85112e244c285891a80430b6c025806f1a1e03840108ce280970b6c66b8cd519a232a4339802182a6225a00dc04b0062018416d82d70212007c001805b09ee089c44588b910a201ec00d802110661abc455407b991219cc645404b834a02da018c2db05ae0424106804b0062088c0a4403180b600c4184404b816e184c101820f041a177403082db05ae042400f80030092012c03d805b028a0c2476f830b1de222b445888331dba0e4c53c8123074e214408a8129117210ec437847b0962029434a840c80f7012416d8149112220bc0ca81a3032e2222025c0b70c26080c107820d05b60b5c084801f029e052403d8749032a3b6c1d581a31d62047402585f90349012e090814f00920b6c178885b11de012c4244121829e012416d86050a160bc442388ed10ae012e02586b4823b0b6c6f040cb88520312030c06100920bdc05bc2db05ae007c6e2406184c601841ab830a80c30124131862105b6) (ReplayFast.packedGroup 6 0x168c6c5805f1b1e365c1f184d5024a0ae2164c6e300be363c0d087950eda18cc2d18d96855307646c6816f189e36341e487830b4632940038340815302a418241d983b20aa4164816f076e0cb461842c9996a0aa60ec800d05521e0c0b782c90742003403385a31bfe319c6f8806f02a609a41f48df9061a19c2164c32d0f06019c0d98c65045607cc12b89d10a5605cc1e28c6285530cbc1c8422b82961d0c115817083b316bc0ec82a9196e32cc33c83b6855332d40ecc5af059207641548c5b065a0e4a154c2a9066e168c0068c6719e60ff6037824304aa091c00281dd0daa1b24745864b0e7a0ac40e484a0866f0b4c154c679065a317a0ecc00d03b20aa41c941d9859216bc252867903b201ac2d18d6883b3168c699833701a20c1c33f830d08fe0f641fe81d909c60ffc05d44a5801a0aa4169c5a31bcd0b261648c5d0b460cb46ed42c98b5e374c6e18d5f00d634ac1c880d1001a16dc0e782c90b9e053c35682d30e3e07cc3c98eaf15d112861ec809f013a03b4063805505be0092210c2a30841127e1b082148063003401842db85b628aa24ec5a5197d12663618d30892f05946dd44959c0e14bc6ff441f9016107a1d6c3ad145512460088490892700340048c368923002463a448b829e1372242c41b0c023a5a1ddc3bb19751206631852b18c911f66b3852b1ac911de36f8256882310446b34451846637520b2c52f1b81058638c8c0f02ca00ec2be84510ebd00d60b0803488df101469a446d863615ba233c56b03c1107e20f8df6887711b4292441f8a5a380a208c52f1ad90f46125854e84b7001412d43a988d21512110c207003a2702077c2210516168c077838a806b00d438c812681470dcc05141b38d6206cc5ad434184ae07746cb8d91024a0ef2180c34100e50a9618982a6840707dc2ad401f841e120c03a40039b2a080c2d78cdf1b36007c6c584110706000c6c882030b56366433982a5145a32940c585730ad90a96371851b189d080e6ca8d8f0406348400f838700a2337a101c2031b1d088e068838b02d228b410582230069080e15285ad1b321014101801f194a362c103838b042e3642152c01f1b120e1c1528d990b1616a420842a5803e0e1c2028cdf03a70e0c0e942039b2a007c6c58c4f0626002c1da8cde831b083c10184dc823f081c2d680d1023e2ba42c283da809f0fbc068818c803f36542338d89009e007c144c3731cfd08fe3698148803f013c6c780c31b3216a42d084111b36365c6ac8241003d030e20283730185007e234801e8473001c1d4410387de106401c82a502060b143aa404f9b26013c26b830d00e6337a027cd930a56107c6cb823f1b1e10ec66f82390706025402783ff1a421b6403a820f15fe1d2406742399b22363c6c9852b0876337c1e880750706062c11c423f8b5e35646cd824119be0a2411f830080a30e0c028441f88ce3622152cb0902060cec20c812906f6107c15244678b5a16cc2d88d951ab236646c78cdf1b360e0c75f443b9b2a10ec6c7444987062e5a21dcd931b32337c202809487a3365469083d119bd108e3b18d58818719c417b830d07b2030c17f44138a5a364a208cd9b0a5e36521f6c55507910f461c1804e876b0e0c31343a98636100a1cfc31b00e503ee07d80628727168c6e6436585b6264a1a7ce8b06490c1e0688b69060e0ed4606432f801a0aa201bc32f00be3b7c01b8306861307bc21d40578c6637c201bc4c100ae13d401b427985160e2c2fc8220806f113c2768036835b19fc06888070ed61d540d684a30942154a01fc2131d36098401f8278837b28fc0de42f187c2104a154c1cf0661076e1ec867f02ab034423f40e78b0215a204cc0671b95023640787e5073d01660e48058810b1cbc385854c80c3381c55d8d9a80bf16cc02f8cdd00ce017c678805f010a01840468ce480c3108c1548ef107520dec09483ed00c1023602f80850b5e023467b852f0482098410981f30e0a1cec75981bd01f60724075845d1e5601845c38353108a120415b82bb028602a40c2408580be337402f8ce500be019c2d58cf100be11bc66d82410a5e017c1b28cf480bf021402f808d01ce026469340e78b5e017c033808d01321a5c0aa8d3108fa34da04cc4231de23cac2408697057a0d3c1c980e680bf16ac04c8d6b011a1a5c04c8dcf057a076c1848bfb09da114402f41db8dc600143b680a107fe10440ed82c506fa11da04cc0a1011a1a5c15e809906122fec7718466813316bc04680a1057a169434b84490dc6019c1ff8411058a12141e88015013202740ac84a3039224fc5ad854d05e2202c12b44858dc6076c002837d0eda11de1838e0d061a13bc33d87548893023405082bd0d2e16bc03383a90d163b8c2d2861908920c245fd84679dba13b422887548893028404686e70b5e0e640c0806707fe104416283d1002a026404e8159127e03b42518b5b0a9a138423380fd140228142f0844888cf119c6b742c58e323b6a046c2c5010b02340428e8088df16bc67b42c58b66019c162435784820c0a162c5af058a36241ab8dba88db1e1429143579b8214bc170c6571b610b1623782e108da348c2118ef11e560e4c1ab806107da0b12236c2e10b5e366c1c3847c85c311bc2d7846d05f2380c6e58011079e09046988cbd08463bc479585a507260d4c1ab8dff00c2)))) (q (q (q (ReplayFast.packedGroup 6 0x6843ca877902ce02e41968dcd035204b20b3c32d025f37340358d32815b317c01382950e7a1c7c0d08795013208ec3828c5b00d6311c05c8c6b056a168c6334099804e02b404c815307f60bdc1ad837309d604bc651409983421de404c84d707f60c3417b835b06e6059c65b82151bc5059e5b385a11bf608546604099813205961968de6813306843ca877905ba0be401683310392073c5e581611c0a16a470382410131058619e8b9716ce1c4c22f846506fe0c6477f4153865a35a2096ce0701df16a470240ad989a025c62f84d7061a16dc11d8705052a1cf40d087950ef20b745b383310396020462380b90b42168c649408184761bbc07e824d0102123204bc2950e7a1c7c15a8c668103101c22f80810159009e01380971b190086010814c812f009c6c4802701de054c04b8cdf00be363c0b78387079235643418d5908d204b469080cb04b236620a9c067004e337c0778027012e017c0a98417000a08ec3ca8d8f1ab21c1439d8683025a02e4690415381de009c6278783003a07cc6ac8683037e1cf40ee8135800e329204bc02701de366a013c027012e36ca076ca530b6903ae03a820f017900f6382873b0079025e013809719d10266121870308d2096c19086a8812f025c04c80eb145a0e2c14b81690b42069c38c8c1881d7025c013809900720c141c581f304ee376a04cc027196a03ac0138c5d1ba60cb404c40eb804e03ac04b849318ba04d40768dc3093e375c1968ddb051e376411381c902560154099c25b1abd04ae2c6814f026601fc097835b077d03b609a832d1bb603b40a983730b1a13cc3978579077e148415f833f0255054e6eb82d7042903b61478dd880ab0f6412386d104aa1b24037830700460b7c063866f00a903ae01380ef1bbd025e01380971ba603bc0768c5d02a6370c06f80eb196a00340ee81b882a7009c65a800d01de054c2d280df1bb6174c1468dd702e60dcc08b850508360bdc1bd849b046d054e65a800d01d103b66ea829101d7073c04cc5a51bb5025e01380ef1bbe026418280eb01d2370c6af80df08d201ac16a8d2b1bb603440b08725086607b404e809707b203b41cd8a8c81d7317465a8dd50112370a074c6ff04ad026607780271bbe02641998cb4813314b46eb837305ee357c06f83d908d218340e78a531bb502260068420804f022404c8067004e36ec297878305c1026601380ef00ce026406dcdbb02ca195a04cc09902de36c204ccdb10e46019c0d980f300ce36ec1348db88113009c0778dc080571634397402781de009c033802b19e100f674d80b88057017c01e8067011233dc675867919e6325c015808d8b4233d2015c05f19d619e4679852f168a00ac28380110ce60a3c0d5822f03fa078417d8649029e058c0b386b90f2e1a9c0e481cb039a0f644c9813719de05d404c8cdb011a053460181f3024e17a43028664811b19cc297818b032a097c2b4827b0119022602f801100ce06cc67b802b19da33ac5a2852f0cf2079411781fd03c20bec67987450c921ae43cb8ec70d4e072c0e68c97071233bc2d08cf50ce6065c743817302ea153c2a6835b0c8a0b9c31b8635063a08f423186b6807b019c678803d19ce1e0c03381b301e60c9c676808905b500f606d803d1889036e6738067036603cc6768c45011233bc12e835b07c902e61208469184603ac0df409988121852029c153060d009e02980ef004e00f404c805f007a1244033805f08ed00f602f8279051605a41c583390dba02e401e811b0a490266033805301de036c04c801118ca0ff465e40db81b611ec074419b8b4232fa0b5c06b1ad103ae20680ea81d3004463583fd1985036e62d8135051e3742013c06700a6017c07780271b8a00fe36f8656804f014c03381b301de009c06d8dcb1c0619e46ff83cf00d609042348d310532380401f816b083d036e06d80110336330c29781fd03ca0bec381864903920f6404f8ca30dc203b423480e88337009c06d847b0cf2019c0d98df51c0e0e246fe8d6d00d634dc0b5c1ad0b9a1744229854c81b7374429783331965009e03380271b9631946f78011063e054c1838cbc804f019c00e81f302d609946618cb90a5e004402f802b03c2079411782fb04c21b243db87450d72072c0e6823d18620c7c0a98263046628ac01385170a2a036c0cd86991665099623d801118d610846fa416b9ba205ac20a426382a60c7c0f2822f04121d1435c87af0911014e3c180ef00a605bc03381b301e6098c00680091879098e0338151836603cc20f825681e70dcc0838e970b9a12b2029c0ef02de014c06ec00d001230c2029c06700a609a465e405380ce05dc13283ad00de085409a824304c61c741b1871f0e7a1f3c36a8ed50396073409b853d00a6053c0a8814b029207cc0c581bf00c60a0406e80f284cb019c635801d03e6099462642679d420fe422e82368153099c3c18373020e0bcc42280a8834705a40d1838a860f01bc1f443058022003466342a99b3e003c655401d803a0532077c0ef1b6603bc1548d89060a168c6de430580be36d46d8801105e10b2626a82b9824a0792154c0ef00be05bc62c8d89001236d403387830b4636ec6db8dbd055216a46df42a98002049412b41d9881210c2077c1d90552362c6c6805f1b1e0f2416480ef1b2235641c3806b1a42032c1838d99061a) (ReplayFast.packedGroup 6 0xc445c484031c3e1014713405180c2014c0288031004e023405b85a501020a54002871f0e7a1f2415982b50392027c6f840b780c2014c0288031004e023405b409f8eda1de417c8507062201f417e83c106b60df41ec8359013a027c06c894b094609d42a885810b1e046c28a83451dd102de14a871f0e7a0ac40e482b5000a1e5407180b70b42168c0568df31bea378437e8d62816f379c6f8812f016e068a071c76d0ef20c4403e82fd07820d6c1be83d906b2027c4a584a304ea154a056c1690b1a1bd403f830d0d4a0efa040c1690716068c2f9807e80c3009c04680610b4a0a5438f873d01590186013808d052a1c7c39e82b5000a1e546e283931b9a37442d08dcf0dfa3572028c08100a2009c029829500c21cf438f85a502cd01860028779052a1cf45c4847b0b4a16bc030817b1be90206013805300a2020414a873d0e3e038c0968e5504460ac41f385a10eb104b66b38def00d60582071c0050eda1de46f281ff0ae21ca47004081800a1de45c481d300b211ec0e78081080a04146f082231a59020609685a30b42382202cc29505650146013808d00a6014414a873d0b4a16bc6e6839912d1014600287791b8a372c028844903a634a46e783ff079500c602c8027010200c414a871f0e7a0ad42d28df88063009c029808d0102038c14a871f0e7a0ad4018849c81c7372414a871f01c6372c12a8efb02ee053c0a4819102c905de4c98cb282cb052c2e781f3018e03446948eef1ab902060408059811a36c46dc8247196205dc1dc836100b102060408027052a095c38f873d04fe0ad41694081804e014c0468080825f04bc6b44081852a1c7c39e82b504761c14002879504ae02040b28d651bf201ac69780b90b4637f20b2c52d00620edc6614081852a1c7c39e82b103960ad40098d5d1b9232cc0408993037234a20b0c2231a6104860ca8160811b06b404680530072009c17c8165032e02340d685af0242095a0b2c2f902ca063a0d6c0530072009c17c81ad0a0a045c1b98671061e0c340468db507b200143138795037506b60468027035a095a0dcc14f01a211aa0d6cdb5000a04842d483a51b7d063e27e82ea826f08a4678408d804e0234029803905f204dc0c78197822e0656338850506e60c3c1bd8376831f023401385a50b5e0a54002871f0e7a0ac415a822f09f214b47034137804e0be40298039011a04dc0b2c11702c316bc2d286710a0a0dcc242830f093619ac21282c300b904de013808d05d616bc20f40d7864633ca046c0d719d6035c66e8027052a023438f873d056a33ca06bc02700a6035c14a871f0e7a04dc15a816106e6294c6f34161800a1e54163815386e60bdc1ec8266826f009c06b8137027719c418686270706379209bc02701ae03be00287950ef219c41b9830d02c20bda06bc16500a6009c07782950e3e054c09b813b029e073c0a58149052e06442e780d701a208442d08de681df0594029802700720a5438f873d0562072c15a829b01de13ac09b814f029605240c885cf01ae034410885a11ad103be14a873d0e3e0ad400282dd00260204077818f0b420e9469a40ef852a1cf438f82b504761c14002879501de34cc05c8e0681df0a5439e871f056a03bc0c6c005074905960b2825702eb12dc6f2416580a6009c14a80050e3e1cf40b2817508fa095a0bac2b103960ad416e801302ce02040c78d3082cf0ad46ff41658ef20e0c1ca8449095634bc00f8dfa82c30f64750845d155e0d620a9c29f1bc504ae26c82f6824337042968db88213388471284491c3902962028b97014a2d9a081ce090a5a37ea02accc30a5e32f2029c0550e46014a044c313012d014e02a8d5b00aa3394013805518b2014c08180891b62132c3bc81a90b4236fa044c089020716946da408989961e543bc85a1024236fa029c05518b2009c0448db10626132c12a824702da0ed43b686c90da20d6c6dd8109196201bc24f8053094236e46db8c0f03e209bc1284097855e2972044c05518b202246da8c59004e32c402981031b6d022601382550d92132c3ca8779024236fc2d48dc104b611a461183d9049a0ffc17a8d27061a0632029c31b00a5015606e805519ba02242d2808900aa009c6758c45011a339c2d18cf70b4233d40d484050d3e1dd2046c5a319ee025c67780c30119025e29687630119022601380550112311467985af012d02266758c4519e6073c0448ce700d6045421b8cdb091633d2044c089012f33dc120826c8113073c0448cef0526325a044c0c30b5233d202ac0550b4a02240a98c4c8113009c02a8089012e169404485af06260a5439e871f056a381c12081bf03e6052c0a78307197d025e01385a5052a1cf438f8097015b0ad46e64097852a1cf438f82b5012e0c6c0818df0812f040c6f88053197d02262d2809680ab01540448d6081330e0c268408980aa02640138d5d189a0c4c0448d1b015a35ac26e85a1029e197c6b440ad85f2187420140898626115202ac027013202b40b082950e7a1c7c0d0876d02ca37141898109076a379415881c9196e022424f80551bc204ac6f1416184761c1414a873d03421e543bc81670b6e16840ba85a302c206a405c8e0882c30be40168ba702c2373a0bac1a10ef205d403581a91a6905d62db82f9005a06843ca8779174e05842d08dce82cf08ec38282950e7a)) (q (ReplayFast.packedGroup 6 0x14e2d8827f04ad0146017802708ed012e00f8207045500be00480ef005d00de00f82070e4a012c0a6402f803e16b400f802f006d013e3bc87f5014900de0c68d35006e3302021c01f0b62018a01bc2070296053c14a818d0e3e264c6fd40359a6e14b4697402f800a11543ca802e8013010c1c68009070e010a004c043001205bc622806700861e0c00f85ad0012013c01a803718bd013e0218783003e16b4004800d006a00dc00e81f3009e1e0c2d681b301e6310c6158c41185a0eec1d4404f801a00243c185a3187630ac6208c2d016630fa021c0511ba6013c0288043004e370c00f805300c2081c0a5814f00c6377c65a8dd70e1a0d3c4c9406386e60082030cddf1a5601846af405380a61c9400f82070296053c0a6804b1bbe32d46eb870d06c9012e00f83730e5e07e436983590ce2067c788804b0ee1018623487411bb9014e2aa8d2b1bbe37741e784690e8101460338043804e03a401380430f06013c6e28783003e01442d380531b9e007c2d38dd11b9634a42978673035627040f0816303161d24390817f01ce0212029cdcf081237346e88dcb0a5e0c940d581fb0ab23a2c0a785bd027101463c1841f1b9e37246e88dcb045e06ac35c814f02ed013e2d6801e8087009c0a88dd1082a372a01ac01f04422704103834b0e92033c0324033881209aa016c5871bd900ae74b81f90909009e2d8801f803e362400f802719bd00860158020804f00b41c380430b56007c0168d8b0066356400f8035004e0a54341873d037e07cc0a6814b0716053c02780bd018e0a94627404f8d06014469283031b5d00ce00f8d59004e007c01680351b16060414a81a10d061cf43bc81bf03e61d0c0a6814b009e02f438c823502e200cc6cc8d9106220bfc2f18a70809f1a0c02780519b320d5c690404f9b5634946d783110099010e021802d070d010e013801f006a363c14a800504761cf43ca87051b36010c05c8d58809b102c34d8b84806b16bc013801f005a00d46c58d8f070e168c001804f010216a40d0804c809f168c65283e30156364a026c04d18aa02246d6404d8f2a1de40d484051022314a01ac027003e168c016804d006a0d9c00782a9038610e42d48cae809b009c00f85a3000a1db401a8d8f1b2215c46cb4035805a007c6c5402d806a01c4027802d004e007c001803500e2060401c82f9013e0a6c088807d0306366c6528d591a42090436580fd04ae1c14072804d13b500d6013801f005a014401a80530ce2010c26e803301d5014e00f80350b4200b46cd8d8f1b26365c0fa8d588087366c6c78d591a4209043c04035805a018400f802d004e01f46cd8d8f08463662016c071005a009c00f80030b52045c01c82f90ce214141b9830f0086138c238849b0ca200d405d83591d2e00cc11f4043874e01ea01ac3730b5200e4238849b06b2106c74b85910da605fc15b839c805b16bc0388039004e007c00185a90536168c31080350cfe10cc02181e503c21ddc35380030aaa0be46c7802d1b32365c0298d9080870b0c6cc80d108fe173c1ec814f1b1e364c6cb8d910e26181c3c6878b0f6e1ec45ed85330b8100d60388039004e007c00185a9053604440568d211ab2000c1ce819103160be4217818301fa021c3768ed500c601b401a82c1042204346578da10086277a056c2551df634846ac808784063662038c01f078e014400f8071010e01f412b4087804e007c00183730a0a0bdc1f583d3046d01f62098d9a80e316bc028c051003e04d400f8c4e80a3014400f8d8f004e007c001829504763a6c03e8d9b00e2364a028c027003e01446c7407d8a0a054a028c18d0779007e028801f001a32c2029c4050d220aac0438b971dce0c5c18a83df07022ac2028c01f00a6009c02885af070e0be401c809f001a1b8403e409f822e048203ec00d00b20664006849c80a3007c1c3802700a6007c028807d05f2027c00686e10332066a04fc039001a01642d081170ce214141b9830f07b232dc6618cbf0506328a03ec01f070e014400f8027001a01f4046ccb71982330c3b18ca280fb003402c806186e603b202cccbb0a5a330a028c5a9003e0e1c029801f004e00e42d1800d00a2327433f800d196e330465c8cbf02aa073c19a4051996e330465c86ab197d00c665b82e51939007e0188ce5004e00c400f85a119e6073c02c401f80a6007c028807d011a169404080610062014c0138cdd19ee33d46768cf304820c4430381cf0baa06f40ed8cda80fb0184018801f04fa01f2046c0610062007c156807d8b4a035a030c5af003f00c467280510062014c013806119d633740358cdb003e33dc66d8cf508d209042028809079a14fa030c0510062014c0138ceb0b4601841c581f30b5233d46798405043501866768cf3039e0b342b84051811a339c018c09f00a600c403080ad00a2009c2d280811b6e16bc002876d062201f4313840306b60df41ff835908e616ac05b8d270e4a02ec34680d50aee163c1bd40b7881636fa056c09f00c201442d780da80c3014402980610062009c04f8db5015a00143b687950ef203642d080b7003e34fc2b88d3a815b02b404040d9800a1de46db81ff1b7d02de2fb85e71c45027e028808d1b6101860288027011a014c6d880db0b5200143bc8061021205a41c58a2d0b460f9c33f8749075610ea030c0050ef2) (ReplayFast.packedGroup 6 0x12620f8067009100d603f807d015600d4044827f0b4a01e400e831b0b56040c20584fb0a020162055c27d003a0c6c02c800700de140411c803f0d921b6c1ff814f004a0524063818b01f602fa044c01d06360164003827d08aa00d411c803f080a053c26e810280ff16bc03f8ded1bc232e400e8007000a1db43bf8dc70b5206346f9407f8b5e003400e831b00fe32dc003801519d6053c183407f8b52007418d85a3002a053c02e807b998200fc67a405d863610140918239197d00c60c98b570535007e0a7842c803b003434b801f003a01ea00fc053003e16bc62f401f803a00c4033805318ba00342d183c300ba16a400f80910102319c6318c6918c210143038a8b06da0dc4058809b01122f7417a8ad5168e14cc567405d803a014c2d18c5b18ce318c1f080ab1861014e34b800c8063007424085b1006200340ae85a9172618ac3a38185028e0aec0298210803b0074006404f9bde14bc6fa401d80ba019c00e837305ee14140d884ef09ce07e41c782370aee0f4c3208478803b0174033815718ba007402e81570166316401c80670aaa14c42218c3118b6013c633807f06923184274809718be16ac6348181189a181c32682950c4e100c07a89410f9212bc200835f03ae144203fc06702ae057c37a807f17e6115c3c283470bde0e3c34e404f80ba055c61885a50b42317c6348405000a085c0278c60816716a402e82bd02ae168c03385af016d017634b82530b461a5c12985a9002a057c02e83730b5e0bdc05486710a0a0f64186834d07620d6422e80b318d2311462f87fb18b902ce6488c89019231fa02ec01502be1a5c12985a918ca110c6348c6718b631842d78c5f059202da00ec5b1003a1a5c129401d816616c42d6808f0b4e055c033805d0b6602dc033801c816716c4047815d0166092c3d181df028502de6348c6118ba319c62f80cd18b502ce129820507ed02b6105824a814b1e8c04fc24b14ad0246343845a803f057c3f8808d165206bc1cb801e811b057c0a0804700fe2fcc2e587848113286c5878142810f2a7c0a04085800a1db43ab80f5099a3912040cb3b07b60bd201bc0371869018e3278dc2803b0dcc282801d0ce2018c17b406183de10d40304017818e005a032c0650e2101f66f6852d1be901c60388d2a80f731ac2968c6280f3381c2968df880e3019c698406d800e31e2032c5ff1dc101861f884bc80bb1bd43c2807e800310f4000405b80ce05d2029c629027d014673f8143123a3a12015c4d7048a00ac08c401f803e0bcc17b833b013500865298020809707841098e9b1cee0242021cbdd0c3d01060a0813f039205cc0c4403f800e0c1a01cc179001900ce0f78f1a80630674006400982620022015c45701e1009e1bc83f905ed0086033810706ea1094565805d00560b0c1ee401f86da0dc404d84bf025100761b9812a802309c4205840e801b007c2d980091b1e007c2d680091b320f0c0068027002210140048d59070e00c2006c00907da0032008c0091b1e00440048d988023004401380091b1a03dc061807c8023019c006c00d0012337a006c011070e00840088009003e0074103800c80430044004801f0042081c4e085b117ce0a743b883ff1b1e105c6ac80318d66366a010c0110012007c20b801d9b1635646c78d991a4216c401840118012000c008816f1b19004600480031b1a00243c1804b1b1e0f1c6ac8d99003a34840f980328013007c2d98008801b120c4e04009801a33ac00f800d0072007c004800d007e044c16e85dd0b62004469682070296169c0a78de70086378457f838b0ef6317c65b80210082378a010c38b00ce158c278834706de0082021c31101c22e0c0e487c9038e01e40da8c5e80230024008800d007e044c2ee804300a237841c58c5f06260182028c5dd00220c440304043881607cc1358d60807f00340048027007d00e62d68de8801b00e401380090022007c028800d00b6010c1f0809704b60c44189805280b7004420284b5022a0c4402986b31a3631341778d6280a731ac6fa82ef1a6d003600685a70b5a3812021c5ad1ad50036008800d080a1acc021405180720024008805105a2179a028c039004e0024008801f001a093423480438b4e35a201cc0270072002400f85a700ce376c1f08ddf002204ca01cc0270086007c01c85ad055a33dc67a876319b900e600f85ad004e010c004801f007200446b384cb00a21e5419e8ea107c2169c736403980860024013801103a6101401c405188d2380a021c01f0b4e009c02180091abe1bfc6ef8ddb08d20a1a021c01f0b4e009c004801105e2125412b403988f63822018c4090d520d0c234800d8b4e381a004c00d1b8a007c2d6800d070e0034004801f0b6200c201bc05b199500c66e7823b1d3610146e88c231ab900be6e5852f1ba10036017800d196e002401780dd001a00c417c801f006e0dcc33882f7061a0f6408f85d9192900de00f85b104fa010a018c009005e0374006803900a20dcc33882f7061a0f642ec8031006e3272018c3d905f2007c08f80311941014600f85b100b2010e2d6808c805f0024017804319d6007c2d680510072014c01b8671061a34b4030cde9000a1de403b405382760146029801e8087007c00480510b62018417c801f0b4e010c1b982f305ee1414031c34d03f212b2030c01f005e))) (q (q (ReplayFast.packedGroup 6 0xde036844500f201bc2268036803b003c00b81b7001a04040248080801f16ac0074019987601bc61f400f802e0094006800b001e0404041800d02be05040e48101003a17541868019008e110a007c025002e002c046840b0122003c371809f16121694038409f8016027c012400f80160094007809f1611003e00b8007001e002c012809118ee01bc2d28c788123003455981c90121023600680170d2e020e1448444809301240af85ab0fe205040468af10105005e00b80248147112c1eb40498b4a16ac02487f0804b16bc02f80a300c6077439e800b036e037c5c280248147017c0048d8d00a6026204fc30d00f10076205801c813310641f7805103ce1d52005c053188e002c69485af1a6e003468d82410132001c64e409985b20724028400b80a6311c005801280d315cc03440978542180a03fc2cf03a9012603f815f087604f40248b7880ff01fc5f9813d11cd01fe0ad807e807300e400640938b4a319a048c40b0baa007418680c70dc900ce34b803309ae1164162408f810e022621e8012810f1b8c0094085888e004a040c6e3087901b60368ccc80df102c037407f97e6148a01ac0351db50016002846c80fb00142334079800a0fd2038c00508c101be002822480d700142474069800a09c2033c0050509017600280f880b7001410c4059800a084a02bc00503f901560028566809f0f6417a830d039216f4043404b800a012a026c005045d012627a861b11cd00460028010808b001c009402f800a0b8c5ed40239dc6092c0114029800a0782013c00501ed00860028208803f00140f2401d83ee1baa00bc00505d5004e12b8005801a005c00f8005003a004c0f1814302fa023c032401f802e007c01085a300be16a400280a900b6009c6d88dbf1b6a349c1a18dbc804f007c0108027002e017c05485a305f200bc1c2801700be0034054805b0b4616a4002801d005207040178de91bce0bb415c81c90dae3782017c05b000a00a4178816a8053017c69682f11a65009e010801f001a0af400b80a900ce016c2d48dcf1b960e4c6e381dd0249008600f800d002e019c24b8021005e0054338870703890086033805f000a126436f806b0821007e010800d0b52007c00e800519d234ac6d98d5f196a377400381d90b5e374a00fc2bd003e16a400280270052011402d840308aa11ba022c017000a0dcc17b83d90bb2136c69a4029803a00a400383b28053001412a8e770b5e37946758d2d020a37a2013c2bd003e16a400e80270b5e168c00a814f00f600a465b803f19d500a600e840500ba100c0058dc68043001400e80211a5636cc6af8cb51bbe33a400386bf06ae374c012c5ab1bb90086006801d002600846518cdd000e01bc28086c9057a00543c88c048043003400e82bd002a053c00f8021196200fc6724021800a008466186e1193a325c3c0804d196e16ac6604021800a0074003865904aa1cf43648403007e00a467b8cdb0482029c0df401f802e00741868313063619c46e34005802e007c002837305ee0bcc010802503620032012c01706e613bc27381f9076210942d284868043005c0028373003e0082002c00d003a007c012806700b600143b6802f002e0af400a804f0366053c0ad831f04660a9c1ad80c70ed60f42012c017001a0af4024802500ae0d6c00e800b000a1db40224025803e1bfc00e8313003e015415680690016028401283b51785015e01c817d04e5011600e816d0089012600b800d003e00bc39280390582027a012c01d00de0c4c12a800502da00fc31386c90eda0d741af8381004a0ba4220821d01690116228801c803f005c024801f06e6106c2a78661001a07e40228039057a167200fc049003e1c9402b4039948e1c9409382010071015e00680170fd2008e052813e803f012400b8023001a16c4771813f057a029410583c3003e01c2011c02306a6003415e801700460dbc00e80131c1a16bc1ad801d00b6004c0428dc48047012400b80570b5e0d64006805b196e11d43f4813f0b520af42a78553029e05640d986610b3a049c27a820b085603040638ceb003a01bc151802280af012400b800d027e0af42a781591dc901262d78017003a003402482bd02fa16c401c805900e2007c6e28cb71bc233ac18f8a91007d007e02d85a9003e339c6d88dcf1b8e06840ee87790892370c0928392803f16a400e801f19da33d418f85a319e62a4408e401f803a091c12a823b1cfa39dc74d8099003e37542d18056803f00741238e7d0d8e0c7c52e83b7003e052a038c05b001a0af400e8dcb1bca37bc18f80970745016e21f801c80b3005c00682bd0b5200740098373015219c428282f701460d3418683d909ce0ec41ed80bb06b2031c049845d0282053c02c8007196e3a843c687b7197e33045c18cb880b30a9c00e4027802e0dcc17b8505004e08dc10f84750c82026c0fc85768093080405640398e4a1e8c0a54035845a08c40a04017802e00b615e800c802f007401a8049002e00b4259805f00b600e42d184e100160c7c1dd824f05e237e201cc035002e12cc09b801d001a00540f4814f061a00fc1dd4017806a012400e855500ce375c04885a300b2370c01c8ddb1baa00342d48ddd0c0e00746748cb500de001c2d78dd31dc6020428086190d9225242048071002a005c05d405980ce375418f824f1969) (ReplayFast.packedGroup 5 0x69401583ff03d20ca41958d33084e04a402d83d906e20bda015c015029e07a4186806700f631a2007c01502b6141c02181e906521a5c065800f00560c2c1ff824900b60f6408782f6805707a419481d10055003e34b80cb002a056c0f9820d00ba0724007402b87e60532011c01502b6053c0f4830d0a0e349c00880431b7a019c6df820f00ea0d4421483f2800b001434b8c45008a008a012c01502b605641b5807f015e0b2a002c015029e07a41868697014200cc011803f18ce019c0028c68804702840198015029e07a41868697186232fc033807b000b07a4194832b075e19740024021805a014c63080451971007610381df038d006e0298c5d0026001c65a40198eca0032008c3fb00560c22007c023001710d47704005813602c417b40038b56003415e85af001a1a5c00180050072003404781eb00a100162d9800d0b4a0064005800f00be001470d8e191c2e385470986070c8e00843d885c30b8207241ec83d7013a113c01a40058b6600342d2800b001e36fc005801f0036001463980111a7d006e3bb800b00be34ec6388077013218fa002c019001600843d8801f0c0e006c6248d3d1a82001432383ff0116170200dc7770016017c03b80990be1003e1ea8473001e0034001801900621502007c01b028a003a00dc00d003204fc5948f18801f11cc5f183d30b66003434b80c5001e002c0424003805a006402f80030036169407f8dd71bb237546ed80210f5e16ac0068ddd0c0e00bc288814f061a04fc1b482f28037000c00f805f00c60772007c05f05ea0bdc20e835501460d32001c5ab001e00240018025003633d401280090006003c00c801b19de00940048003001e006c67880210f5e16942c1801d0a22181c679401d8b060c3418d82f306b609740b9813f0c56053c5ed8092803700843d885a50032006c7008e051bf60e0c2d7806b1c1231a40ae80408037007c3bb8019003637dc1c1806b05fa318c186815d0076164c559401b80421ec43d785a5003637fc30385af1c06191c5c0804f0b81006e02b879700421ebc1c18073012a160c02a830d0bbe0bcc289835b029e006c12e400f8012000c012801d003237246e5858319ce0e0c007807d02ba26ea012c01d1b8e37bc6768019060237b200ec01d00d232e200ec311003a01a465e8073192d00760348cbb0033005c00682890d2e022200bc00d0d2e021a007cdcb18b60e7c6e4400b836e0094006800b002e003c00e85ab00c2011c01b804d0de6330420581f700321a8403c4037802e003c00e81b7004a00342d58061008e017c00586e3006e001c1f782f5061a01e4634404782ba2af40a5810b16d9)) (q (ReplayFast.packedGroup 2 0x192002c00d1dc6141c02180050036012c02c8029003e39dc029800f1556009c1ff80150cb2327200ac6591982083c04b86d8801f311c62c802718d231342d4803d18d5001600680050a0e07a400a8025061a053c0ad800f004616b42d3802b003a081c06981c6805734cc0338d34801f00440028697001e) (q (ReplayFast.packedGroup 1 0x2c000801e801700240028d8b19ce0164377815d157a2ab400c81a703e634a432a8d5c800b00840068011001a3b8c0028697030e078c0a1800b02fa) (ReplayFast.packedGroup 0 0x5c00980030002001462f8007196d0016001800100121a5c6c74001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31638 : (runProg 6 (evenMask 217) (s31638,get4 s31638 0) p31638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h73 h74 h83 h85 h101 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have good : Claims4 f s31638 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u83 Z1394 83),Z5265,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2197,Z6636,Z2197,Z2197⟩,⟨Z3044,(R (R Z7683 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z378,Z4243,Z378,Z378⟩,⟨(R u32 Z1575 32),Z5741,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z6853,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3235⟩,⟨⟨Z737,Z4659,Z737,Z737⟩,⟨(R (R Z1791 u3 3) u51 51),Z5986,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),(R Z7134 u71 71),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3443⟩,⟨⟨(R Z1143 u85 85),Z5068,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1995,(R (R (R Z6304 u21 21) u77 77) u85 85),Z1995,Z1995⟩,⟨Z2840,(R Z7452 u77 77),Z2840,Z2840⟩,Z3672⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨(R u32 Z1432 32),Z5368,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z6688,Z2229,Z2229⟩,⟨Z3105,Z7719,Z3105,Z3105⟩⟩,⟨⟨Z512,Z4355,Z512,Z512⟩,⟨(R u96 Z1608 96),Z5770,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),(R Z6928 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4733,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1839,(R Z6046 u70 70),Z1839,Z1839⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7308 u21 21) u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3496⟩,⟨⟨(R u32 Z1221 32),Z5127,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R (R Z6452 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7537,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z3719⟩⟩,⟨⟨⟨Z258,Z4023,Z258,Z258⟩,⟨Z1485,Z5537,Z1485,Z1485⟩,⟨(R u48 Z2255 48),(R Z6729 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u121 Z3143 121),Z7767,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4489,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),Z5840,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6980 u21 21) u70 70) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3337⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4849,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1859,(R (R (R Z6121 u21 21) u71 71) u85 85),Z1859,Z1859⟩,⟨(R Z2759 u50 50),Z7352,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3563⟩,⟨⟨Z1281,Z5164,Z1281,Z1281⟩,⟨(R u112 Z2076 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7642 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3773⟩⟩,⟨⟨⟨Z320,Z4123,Z320,Z320⟩,⟨(R u32 Z1533 32),Z5679,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2305,(R (R Z6823 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3193,Z7825,Z3193,Z3193⟩⟩,⟨⟨Z628,Z4551,Z628,Z628⟩,⟨Z1727,Z5872,Z1727,Z1727⟩,⟨(R u48 Z2471 48),(R Z7086 u71 71),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3393⟩,⟨⟨(R u83 Z1021 83),Z4932,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1943,(R (R Z6246 u21 21) u85 85),Z1943,Z1943⟩,⟨Z2797,(R (R (R Z7427 u21 21) u77 77) u85 85),Z2797,Z2797⟩,Z3620⟩,⟨⟨(R u74 Z1339 74),Z5217,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2144,Z6516,Z2144,Z2144⟩,⟨Z3006,(R (R Z7667 u21 21) u85 85),Z3006,Z3006⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3869,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 Z1401 83),Z5280,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2205,Z6648,Z2205,Z2205⟩,⟨Z3055,(R (R Z7687 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z4255,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1580 32),Z5745,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z6865,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3252⟩,⟨⟨Z741,Z4689,Z741,Z741⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6004,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2645,(R Z7141 u71 71),Z2645,Z2645⟩,Z3451⟩,⟨⟨(R Z1147 u70 70),Z5072,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1999 u37 37),(R Z6332 u77 77),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2865,(R (R Z7501 u21 21) u85 85),Z2865,Z2865⟩,Z3684⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3973,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1446 96),Z5400,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,(R (R Z6713 u70 70) u71 71),Z2235,Z2235⟩,⟨Z3113,Z7734,Z3113,Z3113⟩⟩,⟨⟨Z531,Z4379,Z531,Z531⟩,⟨(R u32 Z1631 32),Z5778,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2403 48),(R Z6952 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3319⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4751,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1845,(R (R (R Z6056 u21 21) u70 70) u85 85),Z1845,Z1845⟩,⟨(R Z2679 u115 115),(R (R Z7333 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3515⟩,⟨⟨(R u96 Z1236 96),Z5138,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 (R u113 Z2930 113) 121),Z7551,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,Z3756⟩⟩,⟨⟨⟨Z262,Z4039,Z262,Z262⟩,⟨(R Z1514 u85 85),Z5547,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2269 112),Z6768,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3164,Z7786,Z3164,Z3164⟩⟩,⟨⟨(R Z586 u10 10),Z4515,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1652 96),Z5852,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R Z6994 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3352⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4891,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1867,(R Z6130 u71 71),Z1867,Z1867⟩,⟨Z2780,Z7358,Z2780,Z2780⟩,Z3574⟩,⟨⟨Z1307,Z5183,Z1307,Z1307⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6482 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u121 Z2973 121),(R (R Z7647 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3799⟩⟩,⟨⟨⟨(R Z325 u3 3),Z4177,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u96 Z1547 96),Z5704,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,(R (R Z6827 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3205,Z7829,Z3205,Z3205⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4579,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1736 u50 50),Z5934,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2475 112),(R (R (R Z7109 u21 21) u71 71) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3399⟩,⟨⟨(R u83 Z1025 83),Z5056,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R Z1948 u37 37),Z6268,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z2809 u51 51),(R (R (R Z7431 u21 21) u77 77) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3637⟩,⟨⟨(R u74 Z1349 74),Z5242,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2164,Z6552,Z2164,Z2164⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7671 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1409,Z5303,Z1409,Z1409⟩,⟨Z2217,Z6668,Z2217,Z2217⟩,⟨Z3077,Z7696,Z3077,Z3077⟩⟩,⟨⟨(R u74 Z498 74),Z4279,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1600 96),Z5752,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z6879,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3262⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4715,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨Z1821,Z6014,Z1821,Z1821⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7153 u71 71),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3456⟩,⟨⟨(R u83 Z1181 83),Z5097,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2009,(R (R Z6356 u21 21) u85 85),Z2009,Z2009⟩,⟨Z2870,(R (R Z7506 u21 21) u85 85),Z2870,Z2870⟩,Z3703⟩⟩,⟨⟨⟨Z186,Z3991,Z186,Z186⟩,⟨(R u96 Z1456 96),Z5459,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2240,(R (R (R Z6719 u21 21) u70 70) u85 85),Z2240,Z2240⟩,⟨Z3121,Z7748,Z3121,Z3121⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4399,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1638 32),Z5788,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z6971 u21 21) u70 70) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3323⟩,⟨⟨Z883,Z4769,Z883,Z883⟩,⟨Z1850,(R Z6080 u70 70),Z1850,Z1850⟩,⟨Z2734,(R (R Z7339 u21 21) u85 85),Z2734,Z2734⟩,Z3536⟩,⟨⟨(R u96 Z1244 96),Z5142,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 (R u113 Z2937 113) 121),(R (R Z7633 u21 21) u85 85),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩,Z3761⟩⟩,⟨⟨⟨Z267,Z4067,Z267,Z267⟩,⟨(R (R Z1518 u77 77) u85 85),Z5603,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u112 Z2279 112),Z6796,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3175,Z7792,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z593 74),Z4529,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1656 96),Z5858,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),(R Z7016 u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3372⟩,⟨⟨Z1001,Z4904,Z1001,Z1001⟩,⟨(R u101 Z1899 101),(R Z6150 u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2784 u117 117),Z7366,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3595⟩,⟨⟨Z1325,Z5189,Z1325,Z1325⟩,⟨(R u121 Z2112 121),(R (R Z6486 u21 21) u85 85),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2982 121),(R (R Z7651 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3820⟩⟩,⟨⟨⟨Z356,Z4203,Z356,Z356⟩,⟨(R u96 Z1557 96),Z5714,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u101 Z2329 101),Z6833,(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3211⟩,⟨⟨Z680,Z4615,Z680,Z680⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z5956 u70 70),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2479 112),(R (R (R Z7114 u21 21) u71 71) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3428⟩,⟨⟨Z1041,Z5060,Z1041,Z1041⟩,⟨(R u101 Z1955 101),Z6276,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2822,(R Z7435 u77 77),Z2822,Z2822⟩,Z3644⟩,⟨⟨Z1355,Z5257,Z1355,Z1355⟩,⟨(R u74 Z2172 74),Z6576,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u121 Z3028 121),(R (R Z7675 u21 21) u85 85),(R u121 Z3028 121),(R u121 Z3028 121)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨Z156,Z3879,Z156,Z156⟩,⟨(R u32 Z1425 32),Z5309,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2224,Z6680,Z2224,Z2224⟩,⟨Z3100,Z7703,Z3100,Z3100⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4315,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1604 96),Z5762,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),(R (R Z6896 u70 70) u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z775 u71 71),Z4725,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1827,Z6026,Z1827,Z1827⟩,⟨Z2671,(R Z7166 u71 71),Z2671,Z2671⟩,Z3488⟩,⟨⟨(R u32 Z1215 32),Z5110,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,Z6390,Z2020,Z2020⟩,⟨Z2888,(R (R Z7510 u21 21) u85 85),Z2888,Z2888⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4007,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1476,Z5501,Z1476,Z1476⟩,⟨(R u48 Z2248 48),(R Z6724 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3130 u57 57),Z7752,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z548,Z4419,Z548,Z548⟩,⟨(R u96 Z1644 96),Z5816,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6976 u21 21) u70 70) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3328⟩,⟨⟨(R Z907 u50 50),Z4778,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1854,(R Z6094 u70 70),Z1854,Z1854⟩,⟨Z2750,Z7344,Z2750,Z2750⟩,Z3555⟩,⟨⟨(R Z1275 u9 9),Z5146,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2070 112),(R (R Z6472 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,(R (R Z7638 u21 21) u85 85),Z2958,Z2958⟩,Z3765⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4109,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1523 32),Z5658,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),(R (R Z6818 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,Z7821,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z606 74),Z4541,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5865,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2466 48),(R Z7021 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3382⟩,⟨⟨(R u83 Z1016 83),Z4916,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R Z6162 u71 71),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2790,(R (R (R Z7399 u21 21) u77 77) u85 85),Z2790,Z2790⟩,Z3616⟩,⟨⟨(R Z1331 u10 10),Z5203,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2136,(R (R Z6492 u21 21) u85 85),Z2136,Z2136⟩,⟨Z2991,(R (R Z7656 u21 21) u85 85),Z2991,Z2991⟩,Z3826⟩⟩,⟨⟨⟨Z365,Z4227,Z365,Z365⟩,⟨(R u96 Z1561 96),Z5721,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2344 u77 77),Z6845,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3228⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4639,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1765,(R Z5972 u77 77),Z1765,Z1765⟩,⟨(R u112 Z2483 112),(R Z7119 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3434⟩,⟨⟨(R Z1119 u21 21),Z5064,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1967,Z6288,Z1967,Z1967⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7447 u77 77),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3651⟩,⟨⟨(R Z1381 u19 19),Z5261,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u74 Z2180 74),Z6588,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3035,(R (R Z7679 u21 21) u85 85),Z3035,Z3035⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u83 Z1395 83),Z5266,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2201,Z6640,Z2201,Z2201⟩,⟨(R Z3050 u115 115),(R (R Z7684 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z379,Z4247,Z379,Z379⟩,⟨(R u32 Z1576 32),Z5742,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z6855,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3236⟩,⟨⟨Z738,Z4661,Z738,Z738⟩,⟨Z1796,Z5992,Z1796,Z1796⟩,⟨(R u49 Z2501 49),(R Z7135 u71 71),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3445⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5069,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1996,(R Z6312 u77 77),Z1996,Z1996⟩,⟨Z2841,(R Z7457 u77 77),Z2841,Z2841⟩,Z3675⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3884,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1440 96),Z5375,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2230,Z6696,Z2230,Z2230⟩,⟨Z3107,Z7720,Z3107,Z3107⟩⟩,⟨⟨Z518,Z4359,Z518,Z518⟩,⟨(R u32 Z1627 32),Z5771,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2390 112),(R (R (R (R Z6934 u21 21) u70 70) u77 77) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4734,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1840,(R Z6048 u70 70),Z1840,Z1840⟩,⟨(R (R Z2676 u114 114) u115 115),Z7316,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3510⟩,⟨⟨(R u96 Z1229 96),Z5132,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),(R (R Z6453 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7538,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,Z3724⟩⟩,⟨⟨⟨Z259,Z4027,Z259,Z259⟩,⟨(R Z1487 u21 21),Z5540,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2259 48),(R Z6730 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3155 u117 117),Z7768,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z563 u67 67),Z4501,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1649 96),Z5847,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z6981 u21 21) u70 70) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3339⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4854,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1860,(R (R (R Z6122 u21 21) u71 71) u85 85),Z1860,Z1860⟩,⟨Z2774,Z7353,Z2774,Z2774⟩,Z3564⟩,⟨⟨(R u121 Z1284 121),Z5167,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z2083,(R (R Z6479 u21 21) u85 85),Z2083,Z2083⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7643 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4135,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1534 32),Z5690,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2307,(R (R Z6824 u21 21) u85 85),Z2307,Z2307⟩,⟨Z3201,Z7826,Z3201,Z3201⟩⟩,⟨⟨Z634,Z4557,Z634,Z634⟩,⟨(R Z1733 u50 50),(R Z5879 u70 70),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2472 112),(R Z7088 u71 71),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3394⟩,⟨⟨(R u83 Z1022 83),Z5001,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1944,(R (R Z6248 u21 21) u85 85),Z1944,Z1944⟩,⟨Z2801,(R (R (R Z7428 u21 21) u77 77) u85 85),Z2801,Z2801⟩,Z3632⟩,⟨⟨(R u74 Z1341 74),Z5224,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2158 u10 10),Z6536,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3009,(R (R Z7668 u21 21) u85 85),Z3009,Z3009⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3870,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u83 Z1403 83),Z5287,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2209,Z6650,Z2209,Z2209⟩,⟨Z3056,Z7688,Z3056,Z3056⟩⟩,⟨⟨(R Z404 u71 71),Z4259,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1581 32),Z5746,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z6867,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3258⟩,⟨⟨Z742,Z4695,Z742,Z742⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6006,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2646,(R Z7142 u71 71),Z2646,Z2646⟩,Z3452⟩,⟨⟨Z1148,Z5077,Z1148,Z1148⟩,⟨Z2002,(R Z6340 u77 77),Z2002,Z2002⟩,⟨Z2866,(R (R Z7502 u21 21) u85 85),Z2866,Z2866⟩,Z3697⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3983,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u96 Z1450 96),Z5414,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R Z6715 u70 70),Z2236,Z2236⟩,⟨Z3114,Z7735,Z3114,Z3114⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4383,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1632 32),Z5785,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2404 48),(R Z6953 u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3320⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4757,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1846,(R Z6060 u70 70),Z1846,Z1846⟩,⟨(R u49 Z2682 49),(R (R Z7334 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3528⟩,⟨⟨(R u96 Z1238 96),Z5139,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),(R (R Z6457 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 (R u113 Z2933 113) 121),Z7556,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩,Z3758⟩⟩,⟨⟨⟨Z263,Z4041,Z263,Z263⟩,⟨(R Z1515 u77 77),Z5550,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2273 112),Z6769,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3165,Z7787,Z3165,Z3165⟩⟩,⟨⟨(R Z588 u10 10),Z4519,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1653 96),Z5855,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),(R Z6995 u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3353⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4900,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1868,(R Z6134 u71 71),Z1868,Z1868⟩,⟨(R (R Z2781 u114 114) u117 117),Z7359,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3575⟩,⟨⟨Z1309,Z5184,Z1309,Z1309⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6483 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u121 Z2976 121),(R (R Z7648 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4185,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1548 96),Z5706,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2316 u37 37),(R (R Z6828 u21 21) u85 85),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3207,Z7839,Z3207,Z3207⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4587,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1737 u50 50),Z5943,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2476 112),(R (R (R Z7111 u21 21) u71 71) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3424⟩,⟨⟨Z1028,Z5057,Z1028,Z1028⟩,⟨Z1950,Z6270,Z1950,Z1950⟩,⟨(R Z2810 u51 51),(R (R (R Z7432 u21 21) u77 77) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3639⟩,⟨⟨(R u74 Z1350 74),Z5247,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2167,Z6566,Z2167,Z2167⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7672 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R u32 Z1414 32),Z5304,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2218,Z6670,Z2218,Z2218⟩,⟨Z3078,Z7699,Z3078,Z3078⟩⟩,⟨⟨(R u74 Z501 74),Z4299,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1601 96),Z5757,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z6883,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3264⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4719,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨Z1822,Z6018,Z1822,Z1822⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7154 u71 71),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3460⟩,⟨⟨(R u83 Z1192 83),Z5100,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u101 Z2014 101),Z6360,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2876,(R (R Z7507 u21 21) u85 85),Z2876,Z2876⟩,Z3704⟩⟩,⟨⟨⟨Z187,Z3995,Z187,Z187⟩,⟨(R u96 Z1457 96),Z5462,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2241,(R Z6720 u70 70),Z2241,Z2241⟩,⟨Z3125,Z7749,Z3125,Z3125⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4403,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1640 32),Z5801,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z6972 u21 21) u70 70) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3325⟩,⟨⟨Z894,Z4773,Z894,Z894⟩,⟨Z1851,(R Z6084 u70 70),Z1851,Z1851⟩,⟨Z2736,(R (R Z7340 u21 21) u85 85),Z2736,Z2736⟩,Z3540⟩,⟨⟨(R u96 Z1245 96),Z5143,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 (R u113 Z2939 113) 121),(R (R Z7634 u21 21) u85 85),(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩,Z3762⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4073,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u32 Z1520 32),Z5624,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),Z6803,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3176,Z7793,Z3176,Z3176⟩⟩,⟨⟨(R u74 Z594 74),Z4531,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1657 96),Z5859,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),(R Z7017 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3373⟩,⟨⟨Z1005,Z4909,Z1005,Z1005⟩,⟨(R u101 (R u69 Z1901 69) 101),(R Z6156 u71 71),(R u101 (R u69 Z1901 69) 101),(R u101 (R u69 Z1901 69) 101)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7367,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3613⟩,⟨⟨(R Z1328 u10 10),Z5191,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u121 Z2115 121),(R (R Z6488 u21 21) u85 85),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2984,(R (R Z7653 u21 21) u85 85),Z2984,Z2984⟩,Z3821⟩⟩,⟨⟨⟨Z357,Z4205,Z357,Z357⟩,⟨(R u96 Z1558 96),Z5715,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u101 Z2332 101),Z6836,(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3222⟩,⟨⟨(R Z694 u10 10),Z4619,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z5958 u71 71),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2480 112),(R (R (R Z7115 u21 21) u71 71) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3430⟩,⟨⟨Z1095,Z5061,Z1095,Z1095⟩,⟨(R u101 Z1956 101),Z6278,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨Z2823,(R Z7440 u77 77),Z2823,Z2823⟩,Z3645⟩,⟨⟨Z1360,Z5258,Z1360,Z1360⟩,⟨Z2176,Z6580,Z2176,Z2176⟩,⟨(R u121 Z3029 121),(R (R Z7676 u21 21) u85 85),(R u121 Z3029 121),(R u121 Z3029 121)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨(R u32 Z1426 32),Z5311,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2226,Z6682,Z2226,Z2226⟩,⟨Z3101,Z7704,Z3101,Z3101⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4327,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1605 96),Z5764,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),(R (R Z6898 u70 70) u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z777,Z4727,Z777,Z777⟩,⟨Z1828,(R (R Z6030 u70 70) u71 71),Z1828,Z1828⟩,⟨Z2672,(R (R (R Z7295 u21 21) u77 77) u85 85),Z2672,Z2672⟩,Z3489⟩,⟨⟨(R u32 Z1216 32),Z5116,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2028 u71 71),(R (R Z6449 u21 21) u85 85),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2890,(R (R Z7511 u21 21) u85 85),Z2890,Z2890⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4009,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1478,Z5502,Z1478,Z1478⟩,⟨(R u48 Z2249 48),(R Z6725 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3131 u57 57),Z7753,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z557,Z4449,Z557,Z557⟩,⟨(R u96 Z1645 96),Z5834,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z6977 u21 21) u70 70) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3331⟩,⟨⟨(R Z908 u50 50),Z4779,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1856,(R Z6100 u70 70),Z1856,Z1856⟩,⟨Z2754,Z7347,Z2754,Z2754⟩,Z3559⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5147,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),(R (R Z6473 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,(R (R Z7639 u21 21) u85 85),Z2959,Z2959⟩,Z3767⟩⟩,⟨⟨⟨Z308,Z4111,Z308,Z308⟩,⟨(R u32 Z1530 32),Z5665,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),(R (R Z6819 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3182,Z7822,Z3182,Z3182⟩⟩,⟨⟨Z616,Z4543,Z616,Z616⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5867,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2467 48),(R (R (R Z7056 u21 21) u71 71) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3384⟩,⟨⟨(R u83 Z1017 83),Z4926,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1924,(R Z6164 u71 71),Z1924,Z1924⟩,⟨Z2791,(R (R (R Z7423 u21 21) u77 77) u85 85),Z2791,Z2791⟩,Z3617⟩,⟨⟨(R Z1333 u10 10),Z5211,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2138,Z6496,Z2138,Z2138⟩,⟨(R Z2998 u114 114),(R (R Z7657 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3827⟩⟩,⟨⟨⟨Z366,Z4235,Z366,Z366⟩,⟨Z1572,Z5727,Z1572,Z1572⟩,⟨Z2348,Z6846,Z2348,Z2348⟩,Z3232⟩,⟨⟨Z724,Z4643,Z724,Z724⟩,⟨(R Z1786 u51 51),Z5974,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2484 112),(R Z7128 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3436⟩,⟨⟨Z1134,Z5065,Z1134,Z1134⟩,⟨(R Z1976 u70 70),Z6290,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7449 u77 77),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3654⟩,⟨⟨Z1383,Z5262,Z1383,Z1383⟩,⟨(R u74 Z2182 74),Z6596,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u121 Z3037 121),(R (R Z7680 u21 21) u85 85),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3866,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u83 Z1397 83),Z5267,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2203,Z6644,Z2203,Z2203⟩,⟨Z3052,(R (R Z7685 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z4249,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1578 32),Z5743,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),Z6863,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3248⟩,⟨⟨Z739,Z4681,Z739,Z739⟩,⟨(R (R Z1812 u97 97) u115 115),Z5996,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7136 u71 71),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3446⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5070,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1997,(R Z6316 u77 77),Z1997,Z1997⟩,⟨Z2847,(R Z7458 u77 77),Z2847,Z2847⟩,Z3677⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3885,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1444 96),Z5381,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,Z6698,Z2232,Z2232⟩,⟨Z3108,Z7721,Z3108,Z3108⟩⟩,⟨⟨Z519,Z4363,Z519,Z519⟩,⟨(R u32 Z1628 32),Z5773,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,(R (R (R Z6947 u21 21) u70 70) u85 85),Z2401,Z2401⟩,Z3317⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4739,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1843,(R (R (R Z6053 u21 21) u70 70) u85 85),Z1843,Z1843⟩,⟨(R (R Z2677 u114 114) u115 115),Z7319,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3512⟩,⟨⟨(R u96 Z1232 96),Z5133,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),(R (R Z6454 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 (R u113 Z2927 113) 121),Z7548,(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩,Z3733⟩⟩,⟨⟨⟨Z260,Z4033,Z260,Z260⟩,⟨(R Z1490 u21 21),Z5541,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2260 48),(R (R (R Z6736 u21 21) u71 71) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,Z7776,Z3158,Z3158⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4509,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1650 96),Z5849,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R Z6982 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3341⟩,⟨⟨(R u83 Z967 83),Z4863,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1865,(R (R (R Z6123 u21 21) u71 71) u85 85),Z1865,Z1865⟩,⟨Z2775,Z7355,Z2775,Z2775⟩,Z3566⟩,⟨⟨(R u121 Z1287 121),Z5173,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2084,(R (R Z6480 u21 21) u85 85),Z2084,Z2084⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7645 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4147,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1535 32),Z5692,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2308,(R (R Z6825 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3202,Z7827,Z3202,Z3202⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4575,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1734,(R Z5883 u71 71),Z1734,Z1734⟩,⟨(R u112 Z2473 112),(R (R (R Z7107 u21 21) u71 71) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3395⟩,⟨⟨(R u83 Z1023 83),Z5007,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R Z1945 u37 37),Z6255,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2807,(R (R (R Z7429 u21 21) u77 77) u85 85),Z2807,Z2807⟩,Z3633⟩,⟨⟨(R u74 Z1343 74),Z5230,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2159 u10 10),Z6542,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3018,(R (R Z7669 u21 21) u85 85),Z3018,Z3018⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u83 Z1404 83),Z5293,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2212,Z6656,Z2212,Z2212⟩,⟨Z3067,Z7691,Z3067,Z3067⟩⟩,⟨⟨(R Z405 u70 70),Z4271,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1582 32),Z5748,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z6868,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3260⟩,⟨⟨Z743,Z4707,Z743,Z743⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨Z2647,(R Z7144 u71 71),Z2647,Z2647⟩,Z3454⟩,⟨⟨(R Z1172 u21 21),Z5083,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z2004 101),(R (R Z6353 u21 21) u85 85),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2867,(R (R Z7503 u21 21) u85 85),Z2867,Z2867⟩,Z3699⟩⟩,⟨⟨⟨Z167,Z3985,Z167,Z167⟩,⟨(R u96 Z1451 96),Z5417,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,(R (R Z6716 u70 70) u77 77),Z2238,Z2238⟩,⟨Z3115,Z7738,Z3115,Z3115⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4387,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1633 32),Z5786,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),(R Z6956 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4762,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1847,(R Z6074 u70 70),Z1847,Z1847⟩,⟨(R u49 Z2686 49),(R (R Z7336 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3533⟩,⟨⟨(R u96 Z1241 96),Z5140,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 (R u113 Z2934 113) 121),Z7564,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩,Z3759⟩⟩,⟨⟨⟨Z264,Z4043,Z264,Z264⟩,⟨(R (R Z1516 u77 77) u85 85),Z5586,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2274 112),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3166,Z7790,Z3166,Z3166⟩⟩,⟨⟨Z590,Z4523,Z590,Z590⟩,⟨(R u96 Z1654 96),Z5856,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),(R Z6998 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3355⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4902,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1869,(R Z6142 u71 71),Z1869,Z1869⟩,⟨(R (R Z2782 u114 114) u117 117),Z7360,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3578⟩,⟨⟨Z1312,Z5185,Z1312,Z1312⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6484 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u121 Z2978 121),(R (R Z7649 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3813⟩⟩,⟨⟨⟨Z353,Z4195,Z353,Z353⟩,⟨(R u96 Z1549 96),Z5707,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2319 u37 37),Z6829,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3208,Z7849,Z3208,Z3208⟩⟩,⟨⟨Z671,Z4607,Z671,Z671⟩,⟨Z1749,Z5951,Z1749,Z1749⟩,⟨(R u112 Z2477 112),(R (R (R Z7112 u21 21) u71 71) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3425⟩,⟨⟨Z1030,Z5058,Z1030,Z1030⟩,⟨(R u101 Z1951 101),Z6272,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R Z2813 u51 51),(R (R (R Z7433 u21 21) u77 77) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3641⟩,⟨⟨(R u74 Z1352 74),Z5252,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2169 74),Z6568,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7673 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨Z152,Z3877,Z152,Z152⟩,⟨(R u32 Z1419 32),Z5305,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,Z6672,Z2219,Z2219⟩,⟨Z3080,Z7700,Z3080,Z3080⟩⟩,⟨⟨(R u74 Z504 74),Z4303,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1602 96),Z5759,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),(R (R Z6885 u70 70) u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z773 u77 77),Z4721,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1824,Z6020,Z1824,Z1824⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7156 u71 71),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3462⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5103,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z2015 101),Z6380,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2879,(R (R Z7508 u21 21) u85 85),Z2879,Z2879⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3997,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1458 96),Z5463,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R Z6721 u70 70),Z2242,Z2242⟩,⟨(R Z3126 u57 57),Z7750,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z544,Z4407,Z544,Z544⟩,⟨(R u32 Z1642 32),Z5813,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z6973 u21 21) u70 70) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3326⟩,⟨⟨(R Z905 u50 50),Z4774,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1852,(R Z6090 u70 70),Z1852,Z1852⟩,⟨Z2748,(R (R Z7341 u21 21) u85 85),Z2748,Z2748⟩,Z3542⟩,⟨⟨(R u96 Z1247 96),Z5144,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),(R (R Z6469 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2942 121),(R (R Z7636 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3763⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4079,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u32 Z1521 32),Z5649,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),Z6804,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3179,Z7819,Z3179,Z3179⟩⟩,⟨⟨Z600,Z4535,Z600,Z600⟩,⟨(R u96 Z1658 96),Z5860,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R Z7018 u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3375⟩,⟨⟨(R Z1014 u19 19),Z4910,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u101 (R u69 Z1906 69) 101),(R Z6158 u71 71),(R u101 (R u69 Z1906 69) 101),(R u101 (R u69 Z1906 69) 101)⟩,⟨Z2787,Z7378,Z2787,Z2787⟩,Z3614⟩,⟨⟨Z1329,Z5192,Z1329,Z1329⟩,⟨(R u121 Z2121 121),(R (R Z6489 u21 21) u85 85),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2985,(R (R Z7654 u21 21) u85 85),Z2985,Z2985⟩,Z3823⟩⟩,⟨⟨⟨Z359,Z4211,Z359,Z359⟩,⟨(R u96 Z1559 96),Z5716,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u101 Z2335 101),Z6841,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3224⟩,⟨⟨(R Z697 u10 10),Z4631,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5966,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R (R (R Z7116 u21 21) u71 71) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3432⟩,⟨⟨Z1107,Z5062,Z1107,Z1107⟩,⟨(R u101 Z1958 101),Z6282,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2833,(R Z7444 u77 77),Z2833,Z2833⟩,Z3647⟩,⟨⟨Z1363,Z5259,Z1363,Z1363⟩,⟨(R u74 Z2177 74),Z6582,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3031,(R (R Z7677 u21 21) u85 85),Z3031,Z3031⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨(R u32 Z1430 32),Z5312,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2227,Z6684,Z2227,Z2227⟩,⟨Z3103,Z7712,Z3103,Z3103⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4335,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1606 96),Z5767,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),(R (R (R Z6920 u21 21) u70 70) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4729,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1830,(R Z6040 u70 70),Z1830,Z1830⟩,⟨Z2673,(R Z7297 u77 77),Z2673,Z2673⟩,Z3493⟩,⟨⟨(R u32 Z1218 32),Z5121,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),(R (R Z6450 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2891,Z7522,Z2891,Z2891⟩,Z3715⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4015,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1479,Z5505,Z1479,Z1479⟩,⟨(R u48 Z2253 48),(R Z6726 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u121 Z3132 121),Z7763,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4457,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1646 96),Z5836,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z6978 u21 21) u70 70) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3333⟩,⟨⟨Z920,Z4843,Z920,Z920⟩,⟨Z1857,(R Z6108 u71 71),Z1857,Z1857⟩,⟨(R Z2756 u50 50),Z7348,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3560⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5152,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2073 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,(R (R Z7640 u21 21) u85 85),Z2962,Z2962⟩,Z3769⟩⟩,⟨⟨⟨Z309,Z4117,Z309,Z309⟩,⟨(R u32 Z1531 32),Z5669,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R (R Z6820 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3184,Z7823,Z3184,Z3184⟩⟩,⟨⟨Z621,Z4547,Z621,Z621⟩,⟨Z1712,Z5870,Z1712,Z1712⟩,⟨(R u48 Z2468 48),(R (R (R (R Z7070 u21 21) u71 71) u77 77) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3385⟩,⟨⟨(R u83 Z1018 83),Z4927,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1937,(R Z6166 u71 71),Z1937,Z1937⟩,⟨Z2795,(R (R (R Z7424 u21 21) u77 77) u85 85),Z2795,Z2795⟩,Z3618⟩,⟨⟨(R u74 Z1336 74),Z5213,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2141,Z6508,Z2141,Z2141⟩,⟨Z2999,(R (R Z7658 u21 21) u85 85),Z2999,Z2999⟩,Z3828⟩⟩,⟨⟨⟨Z372,Z4239,Z372,Z372⟩,⟨(R u32 Z1573 32),Z5733,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),Z6849,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3233⟩,⟨⟨Z735,Z4647,Z735,Z735⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z5981 u21 21) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2485 112),(R Z7130 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3437⟩,⟨⟨Z1139,Z5066,Z1139,Z1139⟩,⟨Z1977,(R (R (R Z6301 u21 21) u77 77) u85 85),Z1977,Z1977⟩,⟨(R Z2838 u115 115),(R Z7450 u77 77),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3656⟩,⟨⟨(R Z1385 u19 19),Z5263,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2183,Z6600,Z2183,Z2183⟩,⟨(R u121 Z3038 121),(R (R Z7681 u21 21) u85 85),(R u121 Z3038 121),(R u121 Z3038 121)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 Z1400 83),Z5272,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2204,Z6646,Z2204,Z2204⟩,⟨Z3054,(R (R Z7686 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z4251,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1579 32),Z5744,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z6864,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3251⟩,⟨⟨Z740,Z4685,Z740,Z740⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6002,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2628,(R Z7139 u71 71),Z2628,Z2628⟩,Z3447⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z5071,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z1998 u37 37),(R Z6328 u77 77),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2864,(R Z7470 u77 77),Z2864,Z2864⟩,Z3680⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3886,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1445 96),Z5389,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2233,Z6710,Z2233,Z2233⟩,⟨Z3109,Z7728,Z3109,Z3109⟩⟩,⟨⟨Z522,Z4367,Z522,Z522⟩,⟨(R u32 Z1629 32),Z5776,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R Z6949 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4745,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1844,(R (R (R Z6054 u21 21) u70 70) u85 85),Z1844,Z1844⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7332 u21 21) u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3514⟩,⟨⟨(R u96 Z1235 96),Z5137,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),(R (R Z6455 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 (R u113 Z2928 113) 121),Z7550,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩,Z3739⟩⟩,⟨⟨⟨Z261,Z4035,Z261,Z261⟩,⟨(R (R Z1513 u77 77) u85 85),Z5543,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u48 Z2261 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3163,Z7783,Z3163,Z3163⟩⟩,⟨⟨Z565,Z4511,Z565,Z565⟩,⟨(R u96 Z1651 96),Z5851,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R Z6992 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3351⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4875,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1866,(R (R (R Z6124 u21 21) u71 71) u85 85),Z1866,Z1866⟩,⟨Z2776,Z7357,Z2776,Z2776⟩,Z3572⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5178,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2105 u9 9),(R (R Z6481 u21 21) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7646 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4171,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1546 96),Z5697,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2311,(R (R Z6826 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3203,Z7828,Z3203,Z3203⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4577,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1735 u50 50),Z5930,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2474 112),(R (R (R Z7108 u21 21) u71 71) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3397⟩,⟨⟨(R u83 Z1024 83),Z5053,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R Z1946 u37 37),Z6260,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2808 u51 51),(R (R (R Z7430 u21 21) u77 77) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3635⟩,⟨⟨(R u74 Z1347 74),Z5236,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2162 u10 10),Z6548,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7670 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z1406 83),Z5298,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2214,Z6664,Z2214,Z2214⟩,⟨Z3075,Z7693,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z497 74),Z4275,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1599 96),Z5749,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z6873,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3261⟩,⟨⟨Z749,Z4711,Z749,Z749⟩,⟨Z1820,Z6012,Z1820,Z1820⟩,⟨Z2648,(R Z7152 u71 71),Z2648,Z2648⟩,Z3455⟩,⟨⟨(R Z1173 u19 19),Z5091,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u101 Z2006 101),(R (R Z6354 u21 21) u85 85),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2869,(R (R Z7505 u21 21) u85 85),Z2869,Z2869⟩,Z3701⟩⟩,⟨⟨⟨Z185,Z3987,Z185,Z185⟩,⟨(R u96 Z1452 96),Z5453,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2239,(R Z6717 u70 70),Z2239,Z2239⟩,⟨Z3120,Z7739,Z3120,Z3120⟩⟩,⟨⟨(R Z535 u9 9),Z4391,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1636 32),Z5787,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),(R Z6957 u70 70),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4763,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1848,(R Z6076 u70 70),Z1848,Z1848⟩,⟨(R u49 Z2692 49),(R (R Z7338 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3534⟩,⟨⟨(R u96 Z1242 96),Z5141,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 (R u113 Z2936 113) 121),Z7566,(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩,Z3760⟩⟩,⟨⟨⟨Z265,Z4047,Z265,Z265⟩,⟨(R (R Z1517 u77 77) u85 85),Z5597,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u112 Z2275 112),(R (R Z6794 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3167,Z7791,Z3167,Z3167⟩⟩,⟨⟨(R Z591 u10 10),Z4527,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1655 96),Z5857,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z6999 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3357⟩,⟨⟨Z989,Z4903,Z989,Z989⟩,⟨Z1870,(R Z6148 u71 71),Z1870,Z1870⟩,⟨(R (R Z2783 u114 114) u117 117),Z7361,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3591⟩,⟨⟨Z1316,Z5186,Z1316,Z1316⟩,⟨Z2110,(R (R Z6485 u21 21) u85 85),Z2110,Z2110⟩,⟨(R u121 Z2979 121),(R (R Z7650 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3816⟩⟩,⟨⟨⟨Z354,Z4199,Z354,Z354⟩,⟨(R u96 Z1556 96),Z5712,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u101 Z2326 101),Z6830,(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3210⟩,⟨⟨Z679,Z4611,Z679,Z679⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z5954 u70 70),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2478 112),(R (R (R Z7113 u21 21) u71 71) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3427⟩,⟨⟨Z1031,Z5059,Z1031,Z1031⟩,⟨(R u101 Z1953 101),Z6274,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨Z2821,(R Z7434 u77 77),Z2821,Z2821⟩,Z3642⟩,⟨⟨(R u74 Z1353 74),Z5253,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2171 74),Z6574,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z3026 121),(R (R Z7674 u21 21) u85 85),(R u121 Z3026 121),(R u121 Z3026 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨Z154,Z3878,Z154,Z154⟩,⟨(R u32 Z1420 32),Z5306,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,Z6676,Z2223,Z2223⟩,⟨Z3099,Z7702,Z3099,Z3099⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4311,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1603 96),Z5760,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),(R (R (R (R Z6889 u21 21) u70 70) u71 71) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4723,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z1826,Z6022,Z1826,Z1826⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7157 u71 71),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3465⟩,⟨⟨(R u32 Z1209 32),Z5104,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u101 Z2017 101),Z6384,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2887,(R (R Z7509 u21 21) u85 85),Z2887,Z2887⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3999,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1466,Z5480,Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R Z6722 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3127 u57 57),Z7751,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z545,Z4415,Z545,Z545⟩,⟨(R u96 Z1643 96),Z5815,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z6975 u21 21) u70 70) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3327⟩,⟨⟨(R Z906 u50 50),Z4775,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1853,(R Z6092 u70 70),Z1853,Z1853⟩,⟨Z2749,(R (R Z7342 u21 21) u85 85),Z2749,Z2749⟩,Z3553⟩,⟨⟨Z1254,Z5145,Z1254,Z1254⟩,⟨(R u112 Z2067 112),(R (R Z6470 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,(R (R Z7637 u21 21) u85 85),Z2946,Z2946⟩,Z3764⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4107,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1522 32),Z5652,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6805,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3180,Z7820,Z3180,Z3180⟩⟩,⟨⟨(R u74 Z605 74),Z4539,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5862,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2465 48),(R Z7020 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3378⟩,⟨⟨Z1015,Z4915,Z1015,Z1015⟩,⟨(R u101 (R u69 Z1912 69) 101),(R Z6160 u71 71),(R u101 (R u69 Z1912 69) 101),(R u101 (R u69 Z1912 69) 101)⟩,⟨Z2789,Z7379,Z2789,Z2789⟩,Z3615⟩,⟨⟨(R Z1330 u10 10),Z5197,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6490 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2988,(R (R Z7655 u21 21) u85 85),Z2988,Z2988⟩,Z3824⟩⟩,⟨⟨⟨Z360,Z4223,Z360,Z360⟩,⟨(R u96 Z1560 96),Z5720,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u101 Z2338 101),Z6842,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3226⟩,⟨⟨(R u74 Z716 74),Z4635,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5968,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2482 112),(R (R (R Z7117 u21 21) u71 71) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3433⟩,⟨⟨Z1114,Z5063,Z1114,Z1114⟩,⟨Z1962,Z6284,Z1962,Z1962⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7446 u77 77),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3649⟩,⟨⟨Z1376,Z5260,Z1376,Z1376⟩,⟨Z2179,Z6584,Z2179,Z2179⟩,⟨Z3032,(R (R Z7678 u21 21) u85 85),Z3032,Z3032⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨Z160,Z3882,Z160,Z160⟩,⟨(R u32 Z1431 32),Z5362,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2228,Z6686,Z2228,Z2228⟩,⟨Z3104,Z7714,Z3104,Z3104⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4339,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1607 96),Z5768,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),(R Z6922 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4731,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,(R (R Z6044 u70 70) u77 77),Z1834,Z1834⟩,⟨Z2674,(R Z7303 u77 77),Z2674,Z2674⟩,Z3495⟩,⟨⟨(R u32 Z1219 32),Z5122,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R (R Z6451 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2892,Z7525,Z2892,Z2892⟩,Z3716⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4017,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1482,Z5508,Z1482,Z1482⟩,⟨(R u48 Z2254 48),(R Z6728 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u121 Z3137 121),Z7764,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4471,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1647 96),Z5837,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z6979 u21 21) u70 70) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3335⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4848,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1858,(R (R Z6112 u71 71) u77 77),Z1858,Z1858⟩,⟨(R Z2757 u50 50),Z7350,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3561⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5160,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2074 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,(R (R Z7641 u21 21) u85 85),Z2965,Z2965⟩,Z3771⟩⟩,⟨⟨⟨Z310,Z4119,Z310,Z310⟩,⟨(R u32 Z1532 32),Z5671,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2302,(R (R Z6822 u21 21) u85 85),Z2302,Z2302⟩,⟨Z3189,Z7824,Z3189,Z3189⟩⟩,⟨⟨Z622,Z4549,Z622,Z622⟩,⟨Z1723,Z5871,Z1723,Z1723⟩,⟨(R u48 Z2469 48),(R (R (R Z7083 u21 21) u71 71) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3392⟩,⟨⟨(R u83 Z1019 83),Z4931,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1942,(R (R Z6245 u21 21) u85 85),Z1942,Z1942⟩,⟨Z2796,(R (R (R Z7425 u21 21) u77 77) u85 85),Z2796,Z2796⟩,Z3619⟩,⟨⟨Z1338,Z5216,Z1338,Z1338⟩,⟨Z2142,Z6512,Z2142,Z2142⟩,⟨Z3005,(R (R Z7659 u21 21) u85 85),Z3005,Z3005⟩,Z3829⟩⟩,⟨⟨⟨Z377,Z4241,Z377,Z377⟩,⟨(R u32 Z1574 32),Z5738,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z6852,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3234⟩,⟨⟨Z736,Z4649,Z736,Z736⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z5984 u21 21) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2487 112),(R Z7133 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3439⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5067,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1984,(R (R (R Z6302 u21 21) u77 77) u85 85),Z1984,Z1984⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7451 u77 77),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3658⟩,⟨⟨(R u83 Z1388 83),Z5264,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2189,Z6632,Z2189,Z2189⟩,⟨(R u121 Z3041 121),(R (R Z7682 u21 21) u85 85),(R u121 Z3041 121),(R u121 Z3041 121)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31638 ok31638)
