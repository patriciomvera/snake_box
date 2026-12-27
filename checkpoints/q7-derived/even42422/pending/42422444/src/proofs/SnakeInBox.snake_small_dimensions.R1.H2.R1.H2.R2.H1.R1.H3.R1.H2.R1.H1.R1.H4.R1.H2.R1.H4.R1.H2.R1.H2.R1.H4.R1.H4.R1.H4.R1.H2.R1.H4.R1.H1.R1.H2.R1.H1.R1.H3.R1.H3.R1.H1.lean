import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s40743 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3522833) (lf 1098956382188765198) (lf 2113540)) (node (lf 122606218076311) (lf 900819991971561526) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105533) (lf 7895981168451274506268) (lf 2105533) (lf 2105533)) (node (lf 6241869901) (lf 891790796242821134) (lf 6241869901) (lf 6241869901))) (node (node (lf 42333143965709) (lf 3342663) (lf 108856349114388) (lf 42333143965709)) (node (lf 11879653541) (lf 6641512492847125954576) (lf 11879653541) (lf 11879653541)) (node (lf 1053955576194228362) (lf 7822257243650597011486) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1712289) (lf 747687700647411745) (lf 1712289) (lf 1712289))) (node (node (lf 97316510998665) (lf 3342715) (lf 8781397861293667696666) (lf 97316510998665)) (node (lf 11879686313) (lf 6715317487938654404632) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 9298086850338686091310) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762097385646) (lf 1126008769299300422) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 1134996726765027356) (lf 9002920926362240368678) (lf 1269787)) (node (lf 104466222637210) (lf 6863008534118911098904) (lf 104466222637210) (lf 104466222637210)) (node (lf 8191327264458147414166) (lf 88519813898248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034554964132026) (lf 909801896485928968) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 11208302727) (lf 3293467) (lf 7305658328797149446158) (lf 11208302727)) (node (lf 1319069) (lf 1080966176089964602) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 9150422815860589019164) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353229) (lf 141298250317844) (lf 16980353229) (lf 16980353229))) (node (node (lf 918820095555379338) (lf 3457359) (lf 1071972167417741332) (lf 918820095555379338)) (node (lf 24741897609229) (lf 8043483056850111528976) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 9371927861033094037534) (lf 13758980237) (lf 13758980237)) (node (lf 16712081639) (lf 11141390374) (lf 16712081639) (lf 16712081639))) (node (node (lf 29139004465157) (lf 756694357259911184) (lf 7748524308352129875994) (lf 29139004465157)) (node (lf 134153036562613) (lf 7526983234382605828120) (lf 134153036562613) (lf 134153036562613)) (node (lf 1522266157846528083) (lf 8043681236124437119030) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8389599349) (lf 5534653800828964536328) (lf 8389599349) (lf 8389599349))) (node (node (lf 120407060603019) (lf 819747502097350696) (lf 945866977925742634) (lf 120407060603019)) (node (lf 8389107741) (lf 9371783742546483036184) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 141296371318792) (lf 14564384981) (lf 14564384981)) (node (lf 8523833455) (lf 6051171644292049518604) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 22541666230281) (lf 3408169) (lf 134149948997646) (lf 22541666230281)) (node (lf 810742502202319010) (lf 1144026466477916236) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535120453641) (lf 6641584558137745408030) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114587355) (lf 725164212468531222) (lf 17114587355) (lf 17114587355))) (node (node (lf 96216999387271) (lf 3473761) (lf 10066673686) (lf 96216999387271)) (node (lf 34637770743823) (lf 7895963147455695224848) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028197523471) (lf 9372080988917983051816) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846282987) (lf 2105386) (lf 16846282987) (lf 16846282987))) (node (node (lf 1252047979033116695) (lf 734172511369134104) (lf 891802890870800420) (lf 1252047979033116695)) (node (lf 855785096552431766) (lf 7600815246673852039192) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1089990970819895442) (lf 9298086856935755857978) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1135043461982617780) (lf 9002650693891923230728) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 15944730714125) (lf 900814494413422636) (lf 134154512400466) (lf 15944730714125)) (node (lf 4228309039) (lf 7896161310237346398232) (lf 4228309039) (lf 4228309039)) (node (lf 52232909905995) (lf 738678858970333196) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 9224047653772882788364) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261243017) (lf 3359035) (lf 10334978068) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 1144031964036055126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646729) (lf 7379481342685233922078) (lf 1646729) (lf 1646729)) (node (lf 729121) (lf 1157516374034399258) (lf 729121) (lf 729121))) (node (node (lf 7600842271574581174406) (lf 3211639) (lf 9224443976037650251798) (lf 7600842271574581174406)) (node (lf 1071961176664227982) (lf 8043600150440423374864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532684431) (lf 6863008546213539004462) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856700463) (lf 14094180434) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7896026205551422750854) (lf 1144003925751349272) (lf 9224443983734231646244) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 7379481339386699038744) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 9371909873022863589454) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827377979483) (lf 8781325793804024987656) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 990895282853224602) (lf 1116988376039227438) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9371806279240076607646) (lf 7822131141761518780444) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066907) (lf 1125988426924900364) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 111060070252556) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3211543) (lf 7748308128972945932302) (lf 1204363)) (node (lf 122606218043535) (lf 963870386754863158) (lf 122606218043535) (lf 122606218043535)) (node (lf 1450145) (lf 7600842270470639566876) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 1157536164438687758) (lf 8389369941) (lf 8389369941))) (node (node (lf 9887797121271134789636) (lf 3539273) (lf 13288128532) (lf 9887797121271134789636)) (node (lf 11879653513) (lf 7895891089861657165840) (lf 11879653513) (lf 11879653513)) (node (lf 51132458688525) (lf 9297996769550045495326) (lf 51132458688525) (lf 51132458688525)) (node (lf 1892515) (lf 11007172644) (lf 1892515) (lf 1892515))) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 891797393312661530) (lf 7674638256168252850316)) (node (lf 16174686377) (lf 7600761203478323494936) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 8855419035764380090414) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132323012656) (lf 1071967772794011722) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 50031738740763) (lf 810737553727979550) (lf 9224443984833743274022) (lf 50031738740763)) (node (lf 137451571470490) (lf 7822239225953552613400) (lf 137451571470490) (lf 137451571470490)) (node (lf 999917328870719638) (lf 725156514947497992) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227619388) (lf 108860778528776) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 9002758783581515202574) (lf 13355835527)) (node (lf 1368227) (lf 918844286085726280) (lf 1368227) (lf 1368227)) (node (lf 179226167328839) (lf 7600977378459460927516) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826911) (lf 17247322132) (lf 1826911) (lf 1826911))) (node (node (lf 1171471) (lf 3293523) (lf 84672461881366) (lf 1171471)) (node (lf 11879686309) (lf 6641539514444890226704) (lf 11879686309) (lf 11879686309)) (node (lf 1810637) (lf 7600842277067709333544) (lf 1810637) (lf 1810637)) (node (lf 16712081609) (lf 891803996489564198) (lf 16712081609) (lf 16712081609))) (node (node (lf 10182836931263069331460) (lf 819744752043212816) (lf 9002920919765170602010) (lf 10182836931263069331460)) (node (lf 1499191) (lf 8043492068447412797464) (lf 1499191) (lf 1499191)) (node (lf 185823505596499) (lf 8855364996966898057270) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528305913909) (lf 7305541231908302716936) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102815008776331) (lf 927833893154439208) (lf 1071972167417741354) (lf 102815008776331)) (node (lf 16980091067) (lf 8043681219631762702360) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 945844441561317384) (lf 14564368585) (lf 14564368585)) (node (lf 140204578693311) (lf 9002650696090946486284) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 9740061028098951421956) (lf 3195179) (lf 9002902898769591320590) (lf 9740061028098951421956)) (node (lf 1368103) (lf 1117005968225271886) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 7600815249972386922526) (lf 14027399367) (lf 14027399367)) (node (lf 14967038111) (lf 88520752709654) (lf 14967038111) (lf 14967038111))) (node (node (lf 113811198713999) (lf 3211631) (lf 111060741341206) (lf 113811198713999)) (node (lf 91277957943850287122169870) (lf 7600833256674315042832) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967755) (lf 8855220876281263800364) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980517069) (lf 141300800765994) (lf 16980517069) (lf 16980517069))) (node (node (lf 87421443301511) (lf 783715955561054232) (lf 108862657576996) (lf 87421443301511)) (node (lf 3825655833) (lf 8855193843688383250456) (lf 3825655833) (lf 3825655833)) (node (lf 12544200349672429731860) (lf 9150566947541339553850) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523538487) (lf 9126969352) (lf 8523538487) (lf 8523538487))) (node (node (lf 51129237069837) (lf 1116987276527599660) (lf 137455329034356) (lf 51129237069837)) (node (lf 8523341871) (lf 9372026936926361485336) (lf 8523341871) (lf 8523341871)) (node (lf 50033349713947) (lf 88520081621004) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 738667307521572876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900812294652502150) (lf 3375425) (lf 747687700647411732) (lf 900812294652502150)) (node (lf 26940786663461) (lf 1144034163059310682) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 8855220868584682405918) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 17248239642) (lf 1827033) (lf 1827033))) (node (node (lf 26939175854093) (lf 3342711) (lf 90170288537626) (lf 26939175854093)) (node (lf 3288719377) (lf 8043681215233716191248) (lf 3288719377) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 9371765740242601426990) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1648386740299874350) (lf 17248977012) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 48929945346069) (lf 783715955829489692) (lf 945847186716180518) (lf 48929945346069)) (node (lf 16711622809) (lf 7895990173451506008088) (lf 16711622809) (lf 16711622809)) (node (lf 5839151127) (lf 9372026966613175435342) (lf 5839151127) (lf 5839151127)) (node (lf 1702429936633724986) (lf 84671522357256) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 17044242358287) (lf 837768497676632116) (lf 17044242358287) (lf 17044242358287)) (node (lf 466993) (lf 9150296715071022415900) (lf 466993) (lf 466993)) (node (lf 138003407855819) (lf 1157507577135939598) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 137448349712396) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 872488965) (lf 3408153) (lf 6125057700878335901710) (lf 872488965)) (node (lf 8191210140627843104910) (lf 1135007172595253302) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14295867593) (lf 8043591149838238384156) (lf 14295867593) (lf 14295867593)) (node (lf 8389369885) (lf 1157555955648282638) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293049483) (lf 3260747) (lf 16375513108) (lf 95118293049483)) (node (lf 1342104577880981547) (lf 5829873768000938803216) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1495245659191222284) (lf 8043699237328807100446) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 133056612319394) (lf 909817295487451172) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 14161207443) (lf 3359103) (lf 1125984577425588250) (lf 14161207443)) (node (lf 64325255864341) (lf 9371648634557661675544) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948557) (lf 9372080992216517935150) (lf 16174948557) (lf 16174948557)) (node (lf 16175194289) (lf 1157562556744679498) (lf 16175194289) (lf 16175194289))) (node (node (lf 1270064576834289691) (lf 927831144039825438) (lf 15972810794) (lf 1270064576834289691)) (node (lf 4094124077) (lf 9297978751853001097240) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 88519813005320) (lf 8120901719) (lf 8120901719)) (node (lf 16980599029) (lf 134149546344456) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 909805195020812302) (lf 7305658333200028598407)) (node (lf 3020234789) (lf 981894680869027912) (lf 3020234789) (lf 3020234789)) (node (lf 118210990497927) (lf 8043735265026314502172) (lf 118210990497927) (lf 118210990497927)) (node (lf 6376087583) (lf 141300532297748) (lf 6376087583) (lf 6376087583))) (node (node (lf 43433863667727) (lf 3539285) (lf 8781388851895389683734) (lf 43433863667727)) (node (lf 12684992653) (lf 7526983229984559317008) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 8043618178033072422952) (lf 1695823) (lf 1695823)) (node (lf 136355549855944) (lf 945847192018108454) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1237015) (lf 927831143100301328) (lf 9003083049351756234778) (lf 1237015)) (node (lf 4228309015) (lf 9371657641756916432920) (lf 4228309015) (lf 4228309015)) (node (lf 133605361361107) (lf 8043744286519220420662) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 5534662808028219293704) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073868939) (lf 1080956280485314600) (lf 130855172161606) (lf 120409073868939)) (node (lf 12684992669) (lf 9371846792941266337816) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 1157559253780561928) (lf 14564270233) (lf 14564270233)) (node (lf 1153061708313116862) (lf 747674506507747340) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 84122371432583) (lf 3391789) (lf 9003083042754686468110) (lf 84122371432583)) (node (lf 161631833538599) (lf 981901277938794580) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027399367) (lf 6420241643651337650206) (lf 14027399367) (lf 14027399367)) (node (lf 778333) (lf 909809593067249686) (lf 778333) (lf 778333))) (node (node (lf 96217938911367) (lf 3342703) (lf 137449020801046) (lf 96217938911367)) (node (lf 105015105872015) (lf 7379481334988652527632) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967695) (lf 8043618180232095678508) (lf 131405666967695) (lf 131405666967695)) (node (lf 138554573144268) (lf 141303216980010) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 100615985488019) (lf 900809545872900120) (lf 134151425392676) (lf 100615985488019)) (node (lf 3825541145) (lf 7379472332187444281368) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771155) (lf 9372026963314640552008) (lf 134704738771155) (lf 134704738771155)) (node (lf 205617130815542) (lf 1098953083653881864) (lf 205617130815542) (lf 205617130815542))) (node (node (lf 85837127537679366701088780) (lf 819750800632234030) (lf 9002956972751445442630) (lf 85837127537679366701088780)) (node (lf 12819325087) (lf 6346391615862070296604) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357895706) (lf 891801246301208588) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 747674506776330252) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624254603) (lf 3506497) (lf 909817289648668692) (lf 13624254603)) (node (lf 10920724719606218145800) (lf 1135043456478969976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 120410416455883) (lf 6862999530218191224862) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810649) (lf 1157536165243994138) (lf 1810649) (lf 1810649))) (node (node (lf 82208726765350394861289480) (lf 3449251) (lf 8781388854094412939290) (lf 82208726765350394861289480)) (node (lf 7583703085) (lf 7896134284241535614992) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 9150422825756193669166) (lf 1712209) (lf 1712209)) (node (lf 132507191861423) (lf 909835981346619425) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84628054252200188107194376) (lf 900809546141335580) (lf 115459861659686) (lf 84628054252200188107194376)) (node (lf 34638576050203) (lf 9371729699350954491928) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441748167) (lf 9372081013107238862932) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067032763) (lf 7453223270889304653832) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696838159) (lf 954862087988478004) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 6862945485923151052828) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675210) (lf 738678859104550926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 7748542315054057996300) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 2483134469) (lf 3522841) (lf 7453223274187839537166) (lf 2483134469)) (node (lf 270365) (lf 927843788759089210) (lf 270365) (lf 270365)) (node (lf 1736904) (lf 7527109337371195686940) (lf 1736904) (lf 1736904)) (node (lf 14832853149) (lf 141297310679060) (lf 14832853149) (lf 14832853149))) (node (node (lf 112710479126669) (lf 3457357) (lf 1071965570347876372) (lf 112710479126669)) (node (lf 1417261) (lf 6862891436130552741904) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 8043744273325080887326) (lf 14832738507) (lf 14832738507)) (node (lf 1892519) (lf 1157562554194542628) (lf 1892519) (lf 1892519))) (node (node (lf 29139004497941) (lf 3506559) (lf 130852219371546) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 6641539518842936737816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 9371864822732938641460) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 1157562559160598638) (lf 16846332147) (lf 16846332147))) (node (node (lf 120407194837147) (lf 1116982328389730334) (lf 945864778902454314) (lf 120407194837147)) (node (lf 4094074909) (lf 7896044216647034552344) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 738678858701897736) (lf 5973385241) (lf 5973385241)) (node (lf 16980549853) (lf 9002902895471056437256) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 40133315338245) (lf 3227943) (lf 108861181181966) (lf 40133315338245)) (node (lf 3557138469) (lf 1144024267454660680) (lf 3557138469) (lf 3557138469)) (node (lf 1035941177416278150) (lf 9371927859933582409756) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 6375989279) (lf 130852689133588) (lf 6375989279) (lf 6375989279))) (node (node (lf 1216014783430770703) (lf 3318163) (lf 7305658333195195957270) (lf 1216014783430770703)) (node (lf 61026184060967) (lf 8043492064049366286352) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556295) (lf 9298059825442386935848) (lf 61028197556295) (lf 61028197556295)) (node (lf 136355549610152) (lf 1125991177113255974) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 47832447049751) (lf 1080953530431176720) (lf 91270471270436) (lf 47832447049751)) (node (lf 855785096552431766) (lf 6715371531134182948888) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 133605361344659) (lf 8043681238323460374586) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863572) (lf 78074452492296) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8043618172539944263818) (lf 783720904101576748) (lf 130855440597066) (lf 8043618172539944263818)) (node (lf 4228341815) (lf 8043708241229526974488) (lf 4228341815) (lf 4228341815)) (node (lf 51133398278219) (lf 88520081440780) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056889) (lf 945832893064839180) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110511187370119) (lf 3522861) (lf 1125982378402168852) (lf 110511187370119)) (node (lf 127004935774343) (lf 981902377450422358) (lf 127004935774343) (lf 127004935774343)) (node (lf 1712329) (lf 7600833264370896437278) (lf 1712329) (lf 1712329)) (node (lf 761937) (lf 1098966829831716886) (lf 761937) (lf 761937))) (node (node (lf 6420178585566483398790) (lf 3457393) (lf 9002920917566147346454) (lf 6420178585566483398790)) (node (lf 1071961176731410598) (lf 7895990169053459496976) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609439694991) (lf 9371873825534146887724) (lf 122609439694991) (lf 122609439694991)) (node (lf 138554572898476) (lf 13288874054) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 7895918115861830975622) (lf 981874339165716504) (lf 7748542328248197529636) (lf 7895918115861830975622)) (node (lf 12416639145) (lf 8043555118842196099096) (lf 12416639145) (lf 12416639145)) (node (lf 16443449557) (lf 9372026965513663807564) (lf 16443449557) (lf 16443449557)) (node (lf 16712114361) (lf 675614713715015688) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386186381) (lf 954858789453594670) (lf 9224444004624952574026) (lf 103914386186381)) (node (lf 17114325175) (lf 6862900449926877265948) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139083) (lf 1157540562351046668) (lf 138003542139083) (lf 138003542139083)) (node (lf 3350935) (lf 9224119711366920847372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 909811796654784651) (lf 3211591) (lf 91262283989012) (lf 909811796654784651)) (node (lf 11342766245) (lf 5829855753602429288464) (lf 11342766245) (lf 11342766245)) (node (lf 129207314800843) (lf 8043591150937750011934) (lf 129207314800843) (lf 129207314800843)) (node (lf 1777873) (lf 1157555956453589018) (lf 1777873) (lf 1777873))) (node (node (lf 79724190736521) (lf 3187075) (lf 91269800181786) (lf 79724190736521)) (node (lf 11879702701) (lf 6198808653873847435288) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 7822347324439237607470) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762366017742) (lf 1071965573770756166) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 972865490711134344) (lf 963859940924637212) (lf 7748524314949199642662) (lf 972865490711134344)) (node (lf 11585104751533025091610) (lf 7600869289869380583448) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122609976631447) (lf 9372081016405773746266) (lf 122609976631447) (lf 122609976631447)) (node (lf 138005018534075) (lf 7748380183268449107976) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 86441664369572614550798350) (lf 1116991674574110772) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 6641602571436743295004) (lf 2105535) (lf 2105535)) (node (lf 9224362949183415074970) (lf 141296773971982) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408145) (lf 738668406630416398) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 1138823) (lf 3178773) (lf 675618012249899022) (lf 1138823)) (node (lf 105014032031887) (lf 918834390481076278) (lf 105014032031887) (lf 105014032031887)) (node (lf 1515697) (lf 8043555121041219354652) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 891801246435426318) (lf 8389369947) (lf 8389369947))) (node (node (lf 42334217707533) (lf 3424585) (lf 111055640805396) (lf 42334217707533)) (node (lf 101716168319113) (lf 6862873421732043227152) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173263995018) (lf 8043618172535514284062) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 9445732885817342951584) (lf 747687708901818404) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 114908697043081) (lf 3375485) (lf 9002758790178584969242) (lf 114908697043081)) (node (lf 11879686289) (lf 6862891440528599253016) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 9371873826633658515502) (lf 5436416017) (lf 5436416017)) (node (lf 9372022478413690945710) (lf 1157562556476244038) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 32437673631771) (lf 756694358199435294) (lf 9224281855247157641254) (lf 32437673631771)) (node (lf 137451705696443) (lf 7379517368183718068248) (lf 137451705696443) (lf 137451705696443)) (node (lf 999917878962176150) (lf 88520082333708) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9298289549712696230074) (lf 945830694041763848) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 7453232281387094294542) (lf 13355786375)) (node (lf 1319065) (lf 1116994973108994106) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 9297996768450533867548) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832738461) (lf 91270269943828) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828891648401546) (lf 3195219) (lf 1099009158747635732) (lf 918828891648401546)) (node (lf 33538124898317) (lf 6198817656675055681552) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712333) (lf 9372026940224896368670) (lf 1712333) (lf 1712333)) (node (lf 16175128777) (lf 11141128230) (lf 16175128777) (lf 16175128777))) (node (node (lf 46731190509573) (lf 774708755769425936) (lf 8781541976481743814682) (lf 46731190509573)) (node (lf 134152768102564) (lf 7600770210677578252312) (lf 134152768102564) (lf 134152768102564)) (node (lf 1522266157846528083) (lf 9371846809433940754486) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867093) (lf 6051162634893771505672) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073885339) (lf 837761900606865448) (lf 1071967769371164714) (lf 120409073885339)) (node (lf 12685107381) (lf 7600959361861928157208) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 10805641224) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186097745982) (lf 78074720927756) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 40133852274697) (lf 3424553) (lf 137448483930126) (lf 40133852274697)) (node (lf 94569275629730) (lf 963883580894396494) (lf 94569275629730) (lf 94569275629730)) (node (lf 48933166964745) (lf 6715371534432717832222) (lf 48933166964745) (lf 48933166964745)) (node (lf 14967070879) (lf 738678859641421846) (lf 14967070879) (lf 14967070879))) (node (node (lf 113809185431687) (lf 3490145) (lf 891795194289405974) (lf 113809185431687)) (node (lf 61026049810447) (lf 8043537100045640073232) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 6715398563727063498796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 108862456250410) (lf 16040943819) (lf 16040943819))) (node (node (lf 87421443301523) (lf 734173610880778264) (lf 909817289648717860) (lf 87421443301523)) (node (lf 104465886920854) (lf 7822176175558769311768) (lf 104465886920854) (lf 104465886920854)) (node (lf 1089990970954113170) (lf 9371873833230728282170) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8523817047) (lf 675614712372822024) (lf 8523817047) (lf 8523817047))) (node (node (lf 33537051025429) (lf 918828892922937388) (lf 137453047332946) (lf 33537051025429)) (node (lf 4228309023) (lf 8043744270026546003992) (lf 4228309023) (lf 4228309023)) (node (lf 52232909840411) (lf 1157515273583230988) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105585) (lf 6125012663782550487052) (lf 2105585) (lf 2105585)))) (node (node (node (lf 756688309946753158) (lf 3473723) (lf 891797393312530452) (lf 756688309946753158)) (node (lf 8486322021408760414342) (lf 1080983768276009050) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399305) (lf 7527055295275178770462) (lf 14027399305) (lf 14027399305)) (node (lf 663585) (lf 141297579278362) (lf 663585) (lf 663585))) (node (node (lf 7600842271574514024582) (lf 3252619) (lf 9224470997635414523926) (lf 7600842271574514024582)) (node (lf 1450033) (lf 9371765723749927010320) (lf 1450033) (lf 1450033)) (node (lf 131406606491791) (lf 7600878309163263246382) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826438094895) (lf 15973228654) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253401) (lf 734173611149213724) (lf 11140415526) (lf 1253401)) (node (lf 16711622837) (lf 7527055291976643887128) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 9298140911126400680014) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827377979451) (lf 9224047651573859532808) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8117414157133615939724) (lf 1135002774548742190) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516145) (lf 7895918118056491204636) (lf 516145) (lf 516145)) (node (lf 138003676356811) (lf 88520215658510) (lf 138003676356811) (lf 138003676356811)) (node (lf 3547567) (lf 115458116829196) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3277079) (lf 8781325797102559870990) (lf 1335435)) (node (lf 7010483411371519295630) (lf 981884785264377910) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105521) (lf 8855220867485170778140) (lf 2105521) (lf 2105521)) (node (lf 6241820701) (lf 945844441963970574) (lf 6241820701) (lf 6241820701))) (node (node (lf 86321394720907) (lf 3162443) (lf 13556596756) (lf 86321394720907)) (node (lf 12416524425) (lf 8043465042451602014224) (lf 12416524425) (lf 12416524425)) (node (lf 1495245659191222346) (lf 9371783745845017919518) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1990891) (lf 891802890870751265) (lf 1990891) (lf 1990891))) (node (node (lf 7674638256168252850312) (lf 3473789) (lf 945840589646413850) (lf 7674638256168252850312)) (node (lf 16174686353) (lf 7895909108658213191704) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 9371927869829187059758) (lf 16174948559) (lf 16174948559)) (node (lf 1657395039200477232) (lf 1157555959674814538) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1270046982769180699) (lf 819744752982736926) (lf 13288128554) (lf 1270046982769180699)) (node (lf 137451705688218) (lf 7896026202248525037592) (lf 137451705688218) (lf 137451705688218)) (node (lf 1777753) (lf 1157502079175065608) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 111059801817096) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 9224119712466432475150) (lf 11208417415)) (node (lf 1351717) (lf 927851485340483656) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 7896125283639350624284) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087639) (lf 1318932) (lf 6376087639) (lf 6376087639))) (node (node (lf 25840603766799) (lf 3342675) (lf 90170020102166) (lf 25840603766799)) (node (lf 11879686285) (lf 6715326490739862650896) (lf 11879686285) (lf 11879686285)) (node (lf 14832738445) (lf 7379508369780556333096) (lf 14832738445) (lf 14832738445)) (node (lf 16712081577) (lf 1157533967026012198) (lf 16712081577) (lf 16712081577))) (node (node (lf 10182981046451145187332) (lf 837759150552727568) (lf 9224281848650087874586) (lf 10182981046451145187332)) (node (lf 3825655847) (lf 8855148807692109463576) (lf 3825655847) (lf 3825655847)) (node (lf 120410953392339) (lf 9150512902146787754038) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 7453115184498247565320) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407194820747) (lf 954855490918711336) (lf 1099009158747635754) (lf 120407194820747)) (node (lf 12685058221) (lf 8855337958876459368472) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 1157540562082611208) (lf 16711885013) (lf 16711885013)) (node (lf 1153061709118554334) (lf 675616911396077580) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 9740205143287027277828) (lf 3244331) (lf 8781559984283183562766) (lf 9740205143287027277828)) (node (lf 30239724216359) (lf 1135020366734786638) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 7895963155152276619294) (lf 14564270279) (lf 14564270279)) (node (lf 17114587343) (lf 141297310842902) (lf 17114587343) (lf 17114587343))) (node (node (lf 96217938911371) (lf 3244399) (lf 115458787917846) (lf 96217938911371)) (node (lf 97318524477583) (lf 7895981161854204739600) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 9371729710346070769708) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517037) (lf 115459526115370) (lf 16980517037) (lf 16980517037))) (node (node (lf 100615985504407) (lf 810737553325326360) (lf 111061680865316) (lf 100615985504407)) (node (lf 8120639543) (lf 9150341748868272947224) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400632852) (lf 9298140900131284402234) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 205617131094102) (lf 891787497707831304) (lf 205617131094102) (lf 205617131094102))) (node (node (lf 51131384569883) (lf 1135001675037114412) (lf 7748542346939895201862) (lf 51131384569883)) (node (lf 8523341855) (lf 9372062965723380514840) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 141296639754252) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227907) (lf 90169349013516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812294652559497) (lf 3408193) (lf 90162772344852) (lf 900812294652559497)) (node (lf 31338833174565) (lf 1117024659922944112) (lf 31338833174565) (lf 31338833174565)) (node (lf 181424653697099) (lf 9297942726354516951070) (lf 181424653697099) (lf 181424653697099)) (node (lf 1827025) (lf 891801247240732698) (lf 1827025) (lf 1827025))) (node (node (lf 26939175854089) (lf 3375481) (lf 7305649328194964455450) (lf 26939175854089)) (node (lf 7583703087) (lf 7600977371862391160848) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 7600896323561772761134) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058031) (lf 16778215457) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31337759285257) (lf 810737553593761820) (lf 1125991174495354918) (lf 31337759285257)) (node (lf 9150418326558640242840) (lf 8043564126041450856472) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6376054855) (lf 9372062995410194464846) (lf 6376054855) (lf 6376054855)) (node (lf 140204713140467) (lf 738665108498317320) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 52228882915351) (lf 900818892459933748) (lf 52228882915351) (lf 52228882915351)) (node (lf 466977) (lf 9297870667660967264284) (lf 466977) (lf 466977)) (node (lf 120410684874907) (lf 725164211931660302) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 7453376395475658784780) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1409359877) (lf 3424537) (lf 738668407033200654) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 1144014371850010678) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14228750536) (lf 9371756723147742019612) (lf 14228750536) (lf 14228750536)) (node (lf 14832853205) (lf 1098966829294845966) (lf 14832853205) (lf 14832853205))) (node (node (lf 112710479093899) (lf 3293515) (lf 16778215444) (lf 112710479093899)) (node (lf 163830319906859) (lf 6198808649475800924176) (lf 163830319906859) (lf 163830319906859)) (node (lf 14027432139) (lf 7896134291938117009438) (lf 14027432139) (lf 14027432139)) (node (lf 958501) (lf 1157536165915082788) (lf 958501) (lf 958501))) (node (node (lf 14161240211) (lf 3383707) (lf 108861986488346) (lf 14161240211)) (node (lf 64324987297813) (lf 6198817661073102192664) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 7896026217641687826484) (lf 14027432081) (lf 14027432081)) (node (lf 16175194321) (lf 1098993765584617505) (lf 16175194321) (lf 16175194321))) (node (node (lf 87421711769747) (lf 963859941058854942) (lf 16375513130) (lf 87421711769747)) (node (lf 4094124061) (lf 9371765728147973521432) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 141296371138568) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245757) (lf 137448081276936) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1122313) (lf 3473695) (lf 945833992576647182) (lf 1122313)) (node (lf 3557105701) (lf 1080973872671359048) (lf 3557105701) (lf 3557105701)) (node (lf 118211393151111) (lf 8855419025868775440412) (lf 118211393151111) (lf 118211393151111)) (node (lf 6376054863) (lf 111061479538708) (lf 6376054863) (lf 6376054863))) (node (node (lf 1215997190170869775) (lf 3359067) (lf 9224110709665224228886) (lf 1215997190170869775)) (node (lf 846773498580074636) (lf 7600770206279531741200) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 7822320299542938452008) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355549855912) (lf 1071947981584711718) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 30238650343447) (lf 954852740864573456) (lf 9224443978236673507354) (lf 30238650343447)) (node (lf 3691307031) (lf 6346436649659320827928) (lf 3691307031) (lf 3691307031)) (node (lf 120410819158163) (lf 9372026953419035902006) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028021) (lf 6051171642093026263048) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6862900449933387776138) (lf 1116985077504344104) (lf 134153707094086) (lf 6862900449933387776138)) (node (lf 16980091053) (lf 7896125281440327368728) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 1125988426656464904) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 76968632680460) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92918464454791) (lf 3440941) (lf 10066509844) (lf 92918464454791)) (node (lf 100617059377319) (lf 1080980469741125716) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270279) (lf 6862963501421172195358) (lf 14564270279) (lf 14564270279)) (node (lf 778329) (lf 909815645481811990) (lf 778329) (lf 778329))) (node (node (lf 113810124955783) (lf 3375473) (lf 7748524306153106620438) (lf 113810124955783)) (node (lf 131404458746023) (lf 7527055287578597376016) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609439695047) (lf 7527172396562072010796) (lf 122609439695047) (lf 122609439695047)) (node (lf 138554573144236) (lf 141303619682346) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 118208171532435) (lf 927831143637172248) (lf 137449960325156) (lf 118208171532435)) (node (lf 8120639529) (lf 7527046284777389129752) (lf 8120639529) (lf 8120639529)) (node (lf 14832804051) (lf 9372081006510169096264) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 1125974681820758024) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 837765199141748782) (lf 9224317901636362715206) (lf 85837127663781805736280084)) (node (lf 17114325179) (lf 6420178592157042720796) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439179) (lf 1157533965281181708) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293443) (lf 91268860657676) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10403045515) (lf 3522881) (lf 945846087204503572) (lf 10403045515)) (node (lf 10920724719606218129416) (lf 1144050655733727352) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 113813212455051) (lf 7379508364282998194206) (lf 113813212455051) (lf 113813212455051)) (node (lf 1810641) (lf 945844442769276954) (lf 1810641) (lf 1810641))) (node (node (lf 82209907429036952849072140) (lf 3473785) (lf 9002749782979330211866) (lf 82209907429036952849072140)) (node (lf 3288670225) (lf 9372026932528314974224) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 9297996778346138517550) (lf 5436465229) (lf 5436465229)) (node (lf 131407411798191) (lf 909835987185123398) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 119307280507017) (lf 918823944650850332) (lf 130853024677926) (lf 119307280507017)) (node (lf 67624193450027) (lf 6715425574329711493144) (lf 67624193450027) (lf 67624193450027)) (node (lf 119311441748119) (lf 9372026971011221946454) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578857179) (lf 747672307753074696) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 52228882882575) (lf 963869287243235380) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564857) (lf 7379454319987958022172) (lf 1564857) (lf 1564857)) (node (lf 8191345281055680184474) (lf 747686058359308302) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326221) (lf 8781596011980690964492) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 2483200005) (lf 3195163) (lf 8781388847497343172622) (lf 2483200005)) (node (lf 270361) (lf 954865386523361338) (lf 270361) (lf 270361)) (node (lf 1736908) (lf 7822257242551085383708) (lf 1736908) (lf 1736908)) (node (lf 14832804045) (lf 88521021014036) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3490125) (lf 1098987168514752532) (lf 112711552868493)) (node (lf 26941055131685) (lf 7379400270195359711248) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679563) (lf 8855419026968287068190) (lf 1679563) (lf 1679563)) (node (lf 16040911047) (lf 91270269976614) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190542357) (lf 734170311808974864) (lf 134150754304026) (lf 46731190542357)) (node (lf 134702591025317) (lf 6715326495137909162008) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855378520966094717072) (lf 9372026952319524274228) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16443662547) (lf 1157562559563251828) (lf 16443662547) (lf 16443662547))) (node (node (lf 102814874558611) (lf 1144003926154002462) (lf 1071965570347876394) (lf 102814874558611)) (node (lf 8389107765) (lf 8043618169236979400728) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 747686057956655112) (lf 8120901705) (lf 8120901705)) (node (lf 16980549821) (lf 9224263824355973709832) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 22541666164741) (lf 3260711) (lf 111060204470286) (lf 22541666164741)) (node (lf 3020201989) (lf 1080976071694614604) (lf 3020201989) (lf 3020201989)) (node (lf 1035945575462789254) (lf 9372026939125384740892) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8523603999) (lf 141303216979988) (lf 8523603999) (lf 8523603999))) (node (node (lf 87420906365067) (lf 3375457) (lf 7748380190965030502422) (lf 87420906365067)) (node (lf 34637770743847) (lf 9297870661063897497616) (lf 34637770743847) (lf 34637770743847)) (node (lf 43435743043599) (lf 7896134297435675148328) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958123) (lf 1157562554328760358) (lf 1958123) (lf 1958123))) (node (node (lf 1252030385236410391) (lf 1116982327450206224) (lf 7305658340891777351716) (lf 1252030385236410391)) (node (lf 104465954168998) (lf 6862945483724127797272) (lf 104465954168998) (lf 104465954168998)) (node (lf 1089990970954121427) (lf 8043699252721969889338) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1135043461982863540) (lf 7305550239107557474312) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 8043618171440365453450) (lf 810742501865848876) (lf 134153975529546) (lf 8043618171440365453450)) (node (lf 4228341807) (lf 9150512885654113337368) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978123) (lf 76974471151628) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056881) (lf 1098955282677137420) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110512261111943) (lf 3457327) (lf 738675003700232212) (lf 110512261111943)) (node (lf 100617059360903) (lf 1080981569252753494) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399305) (lf 8043555122140730982430) (lf 14027399305) (lf 14027399305)) (node (lf 1056861) (lf 738675003700289562) (lf 1056861) (lf 1056861))) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 9224281846451064619030) (lf 7600770206283894702214)) (node (lf 1071953480082833550) (lf 8855220860888101011472) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405532717199) (lf 9372026947921477763116) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 13556596769) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551489900690) (lf 1080953530968047640) (lf 8781559996377811468324) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 6641611576436974796824) (lf 12416639129) (lf 12416639129)) (node (lf 16443482325) (lf 9372062994310682837068) (lf 16443482325) (lf 16443482325)) (node (lf 16711884985) (lf 82472499068936) (lf 16711884985) (lf 16711884985))) (node (node (lf 121506572230797) (lf 963865988708352046) (lf 9224471026222716846154) (lf 121506572230797)) (node (lf 12819226783) (lf 7379409283991684235292) (lf 12819226783) (lf 12819226783)) (node (lf 121510733373595) (lf 1071933684510367756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3416479) (lf 9395585036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 3227975) (lf 11140382740) (lf 1155085)) (node (lf 11879653543) (lf 6198790635077291409424) (lf 11879653543) (lf 11879653543)) (node (lf 120410416439435) (lf 7600878300367170224158) (lf 120410416439435) (lf 120410416439435)) (node (lf 2105561) (lf 1098966830100152346) (lf 2105561) (lf 2105561))) (node (node (lf 114908697059469) (lf 3219847) (lf 7305658335394219212826) (lf 114908697059469)) (node (lf 11879702697) (lf 6346382606463792283672) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 7896134300734210031662) (lf 5436448841) (lf 5436448841)) (node (lf 9372026984762366017710) (lf 1157555959406379078) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 972878685320454294) (lf 981874339434151964) (lf 8781541983078813581350) (lf 972878685320454294)) (node (lf 94905178124558541550600218) (lf 7896017195049270280216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 118211661586583) (lf 9372063014101892137072) (lf 118211661586583) (lf 118211661586583)) (node (lf 138004481663163) (lf 8781397851398063046664) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 86441664369572614550765582) (lf 1135006073083625524) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 6862963500321660567580) (lf 1548473) (lf 1548473)) (node (lf 9224371956382669815962) (lf 10805690382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440913) (lf 9529622542) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 1204359) (lf 3227925) (lf 82472901722126) (lf 1204359)) (node (lf 122606218076303) (lf 927841589735833654) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515681) (lf 9297933718055750565916) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 1157533965415399438) (lf 6241869853) (lf 6241869853))) (node (node (lf 42334217805837) (lf 3457353) (lf 130849266024468) (lf 42334217805837)) (node (lf 12416524453) (lf 7526956208386795044880) (lf 12416524453) (lf 12416524453)) (node (lf 1053962173398212746) (lf 8855274911780210950174) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1925351) (lf 90170758348836) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559497) (lf 3391869) (lf 9224119719063502241818) (lf 114910844559497)) (node (lf 16174686381) (lf 7379400274593406222360) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 9150548926545760272430) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 945866977925742625) (lf 1974385) (lf 1974385))) (node (node (lf 50029859676187) (lf 774708756708950046) (lf 8781596026274342125606) (lf 50029859676187)) (node (lf 1126004373065261210) (lf 7527091320773662916632) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 972895731106496662) (lf 10805583914) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9372076526007534436538) (lf 1098953083654062088) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 7748380186566983991310) (lf 10134610055)) (node (lf 1319057) (lf 1135009371618508858) (lf 1319057) (lf 1319057)) (node (lf 179225630408775) (lf 9371783744745506291740) (lf 179225630408775) (lf 179225630408775)) (node (lf 16980353181) (lf 141298384551956) (lf 16980353181) (lf 16980353181))) (node (node (lf 918828892453707914) (lf 3227987) (lf 1126034055449444372) (lf 918828892453707914)) (node (lf 11068316686594672508940) (lf 6346391609265000529936) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027432077) (lf 9372080983420424912926) (lf 14027432077) (lf 14027432077)) (node (lf 16711999689) (lf 17248337958) (lf 16711999689) (lf 16711999689))) (node (node (lf 46732801187861) (lf 783715955024183312) (lf 9002902905366661087258) (lf 46732801187861)) (node (lf 134153036538020) (lf 7822131139562495524888) (lf 134153036538020) (lf 134153036538020)) (node (lf 185823237144659) (lf 9371864823832450269238) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727597867061) (lf 6124949611188743929864) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008776339) (lf 900812295390167080) (lf 1098989367538040874) (lf 102815008776339)) (node (lf 12685107373) (lf 7822320290746845429784) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 1157533965012746248) (lf 16711885015) (lf 16711885015)) (node (lf 140204578824415) (lf 7748272099076415275020) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 40134926016521) (lf 3506473) (lf 7748524301755060109326) (lf 40134926016521)) (node (lf 98967322140834) (lf 981897979403911246) (lf 98967322140834) (lf 98967322140834)) (node (lf 12101460473106039095304) (lf 6862945487022662680606) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14967038159) (lf 1157515274254319638) (lf 14967038159) (lf 14967038159))) (node (node (lf 96217938927759) (lf 3514795) (lf 945838390623158294) (lf 96217938927759)) (node (lf 34637770711055) (lf 6420241635954756255760) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 7527055302971760164908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250187) (lf 141300532297770) (lf 16846250187) (lf 16846250187))) (node (node (lf 100615582834835) (lf 756694357796782104) (lf 945846087204552740) (lf 100615582834835)) (node (lf 1515577) (lf 7895963151853741735960) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 8043735281518988918842) (lf 1744981) (lf 1744981)) (node (lf 8523817015) (lf 738665108095533064) (lf 8523817015) (lf 8523817015))) (node (node (lf 51129237069845) (lf 963864889196724268) (lf 134156391448686) (lf 51129237069845)) (node (lf 8523341879) (lf 9150548914451132366872) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195803) (lf 747686058225090572) (lf 67626341195803) (lf 67626341195803)) (node (lf 3162371) (lf 84671790792716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 900803498022609030) (lf 3506491) (lf 1071941381091704852) (lf 900803498022609030)) (node (lf 8486322024707295297670) (lf 1117012565295038554) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270217) (lf 7600842271570151194654) (lf 14564270217) (lf 14564270217)) (node (lf 106390194915959185433296928) (lf 10805788698) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1187857) (lf 3277175) (lf 6125057707475405668378) (lf 1187857)) (node (lf 3288719405) (lf 8043618164838932889616) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297862) (lf 7896026214343152943150) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648379043718479918) (lf 17248927854) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 13745439023113) (lf 756694358065217564) (lf 891803990382428198) (lf 13745439023113)) (node (lf 12416524441) (lf 7600842268271616311320) (lf 12416524441) (lf 12416524441)) (node (lf 5839151175) (lf 9371927887421373104206) (lf 5839151175) (lf 5839151175)) (node (lf 68727731871803) (lf 6051225685288554807304) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 990895282853224588) (lf 1144009973803499566) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 516129) (lf 8043492070646436053020) (lf 516129) (lf 516129)) (node (lf 122610245001371) (lf 141296773791758) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 130851279847436) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335443) (lf 3326231) (lf 84671925010446) (lf 1335443)) (node (lf 8191075032088930599054) (lf 1080963977066709046) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105505) (lf 9371729701549977747484) (lf 2105505) (lf 2105505)) (node (lf 8389369933) (lf 1071934784021995534) (lf 8389369933) (lf 8389369933))) (node (node (lf 95117487743115) (lf 3195211) (lf 14093533204) (lf 95117487743115)) (node (lf 6789194545579406164104) (lf 9297843639466133225488) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249052440094493458444) (lf 7600977379558972555294) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1925283) (lf 891802896977936420) (lf 1925283) (lf 1925283))) (node (node (lf 7674638256168252833928) (lf 3506557) (lf 1071941381091835930) (lf 7674638256168252833928)) (node (lf 8855234388183685070992) (lf 8043483061248158040088) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448465) (lf 9372026949020989390894) (lf 14027448465) (lf 14027448465)) (node (lf 1974511) (lf 1098989367538040865) (lf 1974511) (lf 1974511))) (node (node (lf 1270064574955225115) (lf 837759151492251678) (lf 13556596778) (lf 1270064574955225115)) (node (lf 1548349) (lf 8043600154838469885976) (lf 1548349) (lf 1548349)) (node (lf 5973401685) (lf 725157614459142152) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025499227422780) (lf 115457848393736) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13355901063) (lf 3359007) (lf 9529802766) (lf 13355901063)) (node (lf 29140078370853) (lf 954873083104755784) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 8043699236229295472668) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376087631) (lf 2105364) (lf 6376087631) (lf 6376087631))) (node (node (lf 43432789811215) (lf 3391829) (lf 7305649325995941199894) (lf 43432789811215)) (node (lf 12684992677) (lf 6862900443329807499280) (lf 12684992677) (lf 12684992677)) (node (lf 1679501) (lf 7379517376979811090472) (lf 1679501) (lf 1679501)) (node (lf 16174882985) (lf 909818394999078950) (lf 16174882985) (lf 16174882985))) (node (node (lf 10182981059645284720644) (lf 900809545336029200) (lf 8781596019677272358938) (lf 10182981059645284720644)) (node (lf 3825655831) (lf 9150296712871999160344) (lf 3825655831) (lf 3825655831)) (node (lf 133605092925651) (lf 9371873831031705026614) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320629) (lf 7748263089678137262088) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 120409073901723) (lf 963862690173468712) (lf 111063962566726) (lf 120409073901723)) (node (lf 12685058205) (lf 9150485864056349065240) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 1071945231127920648) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118423230) (lf 693631310173995020) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 9740205152083120300036) (lf 3309867) (lf 9002920913168100835342) (lf 9740205152083120300036)) (node (lf 161631296618535) (lf 1144027565989544014) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646791) (lf 8043537107742221467678) (lf 1646791) (lf 1646791)) (node (lf 14966972575) (lf 10805755926) (lf 14966972575) (lf 14966972575))) (node (node (lf 113810124955787) (lf 3285391) (lf 130851950936086) (lf 113810124955787)) (node (lf 131403519221927) (lf 8043555114444149587984) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967751) (lf 9371765739143089799212) (lf 131405666967751) (lf 131405666967751)) (node (lf 16174915757) (lf 141301337702442) (lf 16174915757) (lf 16174915757))) (node (node (lf 118208171548823) (lf 819744752580083736) (lf 115459727441956) (lf 118208171548823)) (node (lf 3825639449) (lf 9297915701458217795608) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230484) (lf 9371927876426256826426) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 205617131094070) (lf 909801896485748744) (lf 205617131094070) (lf 205617131094070))) (node (node (lf 51129237020685) (lf 1144008874291871788) (lf 9002920943954426413126) (lf 51129237020685)) (node (lf 12819325111) (lf 9372080980121890029592) (lf 12819325111) (lf 12819325111)) (node (lf 67626072629275) (lf 10805673996) (lf 67626072629275) (lf 67626072629275)) (node (lf 3252619) (lf 7305649320498383061004) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597722763) (lf 3440961) (lf 11006148628) (lf 9597722763)) (node (lf 22542605918217) (lf 1135039058432458864) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459003467) (lf 9371729702649489375262) (lf 181425459003467) (lf 181425459003467)) (node (lf 2105567) (lf 1157533966220705818) (lf 2105567) (lf 2105567))) (node (node (lf 44531361898505) (lf 3408249) (lf 7453223280784909303834) (lf 44531361898505)) (node (lf 3288703017) (lf 7896125277042280857616) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 8043618181331607306286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 16778535034) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84628054252200188107210772) (lf 819744752848519196) (lf 108862791794726) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 9150368770466037219352) (lf 1531963) (lf 1531963)) (node (lf 6376054807) (lf 9372081009808703979598) (lf 6376054807) (lf 6376054807)) (node (lf 140204713140443) (lf 90169080578056) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 52228882915343) (lf 918833290969448500) (lf 52228882915343) (lf 52228882915343)) (node (lf 401441) (lf 9371657643955939688476) (lf 401441) (lf 401441)) (node (lf 138003407855771) (lf 1157509776159227918) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178765) (lf 8781541968785162420236) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 2483101701) (lf 3473689) (lf 90169483231246) (lf 2483101701)) (node (lf 1318945) (lf 900822190994817082) (lf 1318945) (lf 1318945)) (node (lf 14228750536) (lf 7896026204447548293148) (lf 14228750536) (lf 14228750536)) (node (lf 14832853197) (lf 1157559254183215118) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552835723) (lf 3342667) (lf 909835981346619412) (lf 112711552835723)) (node (lf 163831125213227) (lf 6346382602065745772560) (lf 163831125213227) (lf 163831125213227)) (node (lf 14027432139) (lf 8855364983772758523934) (lf 14027432139) (lf 14027432139)) (node (lf 1958119) (lf 1071946878649925665) (lf 1958119) (lf 1958119))) (node (node (lf 115459056910483) (lf 3408255) (lf 111061009776666) (lf 115459056910483)) (node (lf 11363464596172608667668) (lf 6346391613663047041048) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948553) (lf 9371765743541136310324) (lf 16174948553) (lf 16174948553)) (node (lf 1974481) (lf 1126015363751493665) (lf 1974481) (lf 1974481))) (node (node (lf 87421711769739) (lf 981874339568369694) (lf 16778215466) (lf 87421711769739)) (node (lf 8389107771) (lf 7379535382582227583000) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 725162012505718792) (lf 5973385289) (lf 5973385289)) (node (lf 16980599005) (lf 7453376393276635529224) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13745036271621) (lf 3490079) (lf 1071934784022069262) (lf 13745036271621)) (node (lf 2751766533) (lf 1117002669690388552) (lf 2751766533) (lf 2751766533)) (node (lf 1035945575865450695) (lf 9150566931048665137180) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8523604055) (lf 141300800765972) (lf 8523604055) (lf 8523604055))) (node (node (lf 1216014782356914191) (lf 3391835) (lf 747680004334469142) (lf 1216014782356914191)) (node (lf 1433647) (lf 7822131135164449013776) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 7896107275837910876200) (lf 44535523139599) (lf 44535523139599)) (node (lf 131956832010408) (lf 1157555957258895398) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 47830836387863) (lf 963859940119330832) (lf 9224470999834437779482) (lf 47830836387863)) (node (lf 101717107859607) (lf 6420223625954293252120) (lf 101717107859607) (lf 101717107859607)) (node (lf 133604958691475) (lf 9372062982216054931510) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641074869) (lf 6124958618387998687240) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8043492070650799079562) (lf 1134999476013858856) (lf 137452242026566) (lf 8043492070650799079562)) (node (lf 16980091037) (lf 7822347312344609701912) (lf 16980091037) (lf 16980091037)) (node (lf 9150562459341049888920) (lf 639588115115261964) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056895) (lf 9395404812) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110510650499207) (lf 3457325) (lf 1071939182068416532) (lf 110510650499207)) (node (lf 96218610196615) (lf 1117009266760155220) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502125705) (lf 7379472335485979164702) (lf 119310502125705) (lf 119310502125705)) (node (lf 778321) (lf 945844442500841494) (lf 778321) (lf 778321))) (node (node (lf 113811198697607) (lf 3408241) (lf 8781541974282720559126) (lf 113811198697607)) (node (lf 131403384938639) (lf 7600842263873569800208) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717255) (lf 7600977387255553949740) (lf 131405532717255) (lf 131405532717255)) (node (lf 131957100478636) (lf 141304022384682) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 118209782210711) (lf 954852741401444376) (lf 7453376408669798318116) (lf 118209782210711)) (node (lf 8120639513) (lf 7600833261072361553944) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206611) (lf 9371873843126332932172) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710125068344) (lf 5682272789415183171592) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85837127663781805736280076) (lf 900815593925050414) (lf 9003083073541012045894) (lf 85837127663781805736280076)) (node (lf 12819292335) (lf 6641539521041959993372) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139091) (lf 909815644810723340) (lf 138003542139091) (lf 138003542139091)) (node (lf 3318163) (lf 8781397853597086302220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624270987) (lf 3547567) (lf 1071946878649925652) (lf 13624270987)) (node (lf 101716168335525) (lf 1144052854756982908) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314784459) (lf 7600869293167915466782) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105565) (lf 1157540563290570778) (lf 2105565) (lf 2105565))) (node (node (lf 82209907429036952849072136) (lf 3506553) (lf 9224110711864247484442) (lf 82209907429036952849072136)) (node (lf 7583703081) (lf 9372080975723843518480) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 9371783754641110941742) (lf 5436465225) (lf 5436465225)) (node (lf 131407143362735) (lf 1157536168196784198) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 119309428007063) (lf 927831143905607708) (lf 134151559610406) (lf 119309428007063)) (node (lf 67623924883483) (lf 6862999526919656341528) (lf 67623924883483) (lf 67623924883483)) (node (lf 119311441649815) (lf 9372081014206750490710) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578857147) (lf 91268592222216) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 86440483642843358226989070) (lf 981883685752750132) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564849) (lf 8043537106642709839900) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675162) (lf 1157516373229092878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 9002956940865608237068) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 9597689991) (lf 3244315) (lf 9002749776382260445198) (lf 9597689991)) (node (lf 270353) (lf 963872585778118714) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 8043618171436002656284) (lf 1630279) (lf 1630279)) (node (lf 16980353237) (lf 141297579147284) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552966797) (lf 3359055) (lf 1126008766681628692) (lf 112711552966797)) (node (lf 26941055131661) (lf 7600761199080276983824) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 9150566932148176764958) (lf 13758980237) (lf 13758980237)) (node (lf 16040911015) (lf 141298384584742) (lf 16040911015) (lf 16040911015))) (node (node (lf 29138736029701) (lf 734172510832263184) (lf 137449289236506) (lf 29138736029701)) (node (lf 103366442524836) (lf 6862900447727854010392) (lf 103366442524836) (lf 103366442524836)) (node (lf 1728595) (lf 9372080995515052818484) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 5239505895649074839560) (lf 16846315731) (lf 16846315731))) (node (node (lf 120407060603027) (lf 783718705078321192) (lf 1098987168514752554) (lf 120407060603027)) (node (lf 4094009373) (lf 9150422813661565763608) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 1157516372826439688) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 9224470989938833129480) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40133852209157) (lf 3309863) (lf 115458251046926) (lf 40133852209157)) (node (lf 99517413531813) (lf 1117004868713644108) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865442438) (lf 9372080982320913285148) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 14967070935) (lf 141303619682324) (lf 14967070935) (lf 14967070935))) (node (node (lf 96216999387275) (lf 3408225) (lf 8781397859094644441110) (lf 96216999387275)) (node (lf 25841409253391) (lf 6346436645261274316816) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 9372026945722454507560) (lf 61028197556239) (lf 61028197556239)) (node (lf 2056427) (lf 344097) (lf 2056427) (lf 2056427))) (node (node (lf 1252047977422454807) (lf 1134996725959720976) (lf 7453232293481722200100) (lf 1252047977422454807)) (node (lf 104465954168982) (lf 7379454317788934766616) (lf 104465954168982) (lf 104465954168982)) (node (lf 981902380739747986) (lf 9371864826031473524794) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1117027414004367540) (lf 7748272096877392019464) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 8043618172539877081226) (lf 819749701120606252) (lf 137452510462026) (lf 8043618172539877081226)) (node (lf 4228341791) (lf 9298086838244058185752) (lf 4228341791) (lf 4228341791)) (node (lf 51133398212635) (lf 141296639574028) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105599) (lf 1125976880844013580) (lf 2105599) (lf 2105599)))) (node (node (node (lf 92919001391241) (lf 3391797) (lf 747682203089190932) (lf 92919001391241)) (node (lf 127005875364007) (lf 1117010366271782998) (lf 127005875364007) (lf 127005875364007)) (node (lf 1777865) (lf 6641611579735509680158) (lf 1777865) (lf 1777865)) (node (lf 761889) (lf 738678859909857306) (lf 761889) (lf 761889))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 8781596017478249103382) (lf 7600842263877932630150)) (node (lf 1071961176731410574) (lf 9371729694952907980816) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491847) (lf 9372080991117006307372) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574799) (lf 13557309514) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7896026202252887867526) (lf 1116982327987077144) (lf 9224281854147646013476) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 6715398552731947221016) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269854716114) (lf 9372081008709192351820) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153058410180837560) (lf 7305586267904576503816) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 846764701413228684) (lf 981880387217866798) (lf 9003083080138081812562) (lf 846764701413228684)) (node (lf 17114325167) (lf 7526983236581629083676) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 1071945231396356108) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 945832893065019404) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740152582149) (lf 3260743) (lf 1098969576328445972) (lf 24740152582149)) (node (lf 12416524455) (lf 6346364587667236257808) (lf 12416524455) (lf 12416524455)) (node (lf 1053962173398221003) (lf 7896026205547059920926) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1777825) (lf 1157559254988521498) (lf 1777825) (lf 1777825))) (node (node (lf 97316511015049) (lf 3244411) (lf 7453232287984164061210) (lf 97316511015049)) (node (lf 11879702673) (lf 6420169582758764707864) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 8043708253324154880046) (lf 7583965261) (lf 7583965261)) (node (lf 8855513644349823500462) (lf 1098987171535028294) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7969822190145161576584) (lf 1080953531236483100) (lf 9224263840848648126502) (lf 7969822190145161576584)) (node (lf 138001394393243) (lf 8043591147639215128600) (lf 138001394393243) (lf 138001394393243)) (node (lf 122609976533143) (lf 9372081028500401651824) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034555501134042) (lf 9127149576) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 87421577519247) (lf 1144013272338382900) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 7379472334386467536924) (lf 1548465) (lf 1548465)) (node (lf 1810525) (lf 9530515470) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 909805195020632078) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1335431) (lf 3277077) (lf 7305586271203111387150) (lf 1335431)) (node (lf 122608365592731) (lf 954863187500105782) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105529) (lf 7527055294175667142684) (lf 2105529) (lf 2105529)) (node (lf 6241820749) (lf 909815644944941070) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797121270329483268) (lf 3490121) (lf 134148203560980) (lf 9887797121270329483268)) (node (lf 11342749833) (lf 7600743184681767469072) (lf 11342749833) (lf 11342749833)) (node (lf 1679437) (lf 9150422816960100646942) (lf 1679437) (lf 1679437)) (node (lf 1990887) (lf 11006148641) (lf 1990887) (lf 1990887))) (node (node (lf 7674566190327676371080) (lf 3416479) (lf 10335109146) (lf 7674566190327676371080)) (node (lf 11879653521) (lf 7526974227183351070744) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 9371909855430677545006) (lf 14027448525) (lf 14027448525)) (node (lf 1657395039200722992) (lf 945866983227408458) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 50031738724379) (lf 783715955963707422) (lf 9224317884044176670758) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 7600878297068635340824) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 999917878962077846) (lf 108862456733766) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14020102025499227619420) (lf 1125974681820938248) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 8781397854696597929998) (lf 11208351879)) (node (lf 1351843) (lf 1144016570873266234) (lf 1351843) (lf 1351843)) (node (lf 179226167279687) (lf 7527172387765978988572) (lf 179226167279687) (lf 179226167279687)) (node (lf 9298154428528259072156) (lf 10804871188) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 918828892453732493) (lf 3277139) (lf 6125012669280108625942) (lf 918828892453732493)) (node (lf 11068316686594672459788) (lf 6420178585559972954128) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432077) (lf 7379481348182792060968) (lf 14027432077) (lf 14027432077)) (node (lf 15503794345) (lf 891803990382395425) (lf 15503794345) (lf 15503794345))) (node (node (lf 46732801122309) (lf 810737552788455440) (lf 9224263834251578359834) (lf 46732801122309)) (node (lf 1098981675520925860) (lf 7895918115857467949080) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505580115) (lf 7896134305132256542774) (lf 185823505580115) (lf 185823505580115)) (node (lf 8121131061) (lf 76974940848136) (lf 8121131061) (lf 8121131061))) (node (node (lf 120407194820755) (lf 918826693899681832) (lf 1126010965704917034) (lf 120407194820755)) (node (lf 12685107357) (lf 7896107267041817853976) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 909815644542287880) (lf 14564384921) (lf 14564384921)) (node (lf 140204578824383) (lf 8781289767206029213708) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 40134926082057) (lf 3522857) (lf 8781541969884674048014) (lf 40134926082057)) (node (lf 98967590576290) (lf 1080977171206242382) (lf 98967590576290) (lf 98967590576290)) (node (lf 1477229061658451976) (lf 7379454321087469649950) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 17114587351) (lf 1157516373765963798) (lf 17114587351) (lf 17114587351))) (node (node (lf 113810124972175) (lf 3539297) (lf 108861718052886) (lf 113810124972175)) (node (lf 61026049777679) (lf 7379472327789397770256) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300615) (lf 7600842279266732589100) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175161517) (lf 111061479538730) (lf 16175161517) (lf 16175161517))) (node (node (lf 118207768879251) (lf 774708756306296856) (lf 1071946878649974820) (lf 118207768879251)) (node (lf 3825655861) (lf 8043537104443686584344) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158293) (lf 8855419042361449857082) (lf 64327135158293) (lf 64327135158293)) (node (lf 8120885303) (lf 74769609424904) (lf 8120885303) (lf 8120885303))) (node (node (lf 33537051025421) (lf 981879287706239020) (lf 137454926381166) (lf 33537051025421)) (node (lf 4228243487) (lf 9371909843336049639448) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 1157516373094875148) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195139) (lf 6125057699778824273932) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900812294115631238) (lf 3350935) (lf 1125984577425457172) (lf 900812294115631238)) (node (lf 1384489) (lf 1135026963804553306) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 7822203200455068467230) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 10335821850) (lf 1827037) (lf 1827037))) (node (node (lf 9346855575561) (lf 3309943) (lf 738675004102967322) (lf 9346855575561)) (node (lf 3288719401) (lf 7527172381168909221904) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 9150404811357684154414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584177088541343790) (lf 16375881844) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 31337759301653) (lf 774708756574732316) (lf 909818389160345638) (lf 31337759301653)) (node (lf 16711622825) (lf 7822203197156533583896) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 9298239990318203011150) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243499579) (lf 6125012661583527231496) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1302559) (lf 819754099167117364) (lf 1302559) (lf 1302559)) (node (lf 499745) (lf 8855148809891132719132) (lf 499745) (lf 499745)) (node (lf 138003676356763) (lf 725162012908371982) (lf 138003676356763) (lf 138003676356763)) (node (lf 3178761) (lf 134149814779916) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 89070240874630) (lf 3375385) (lf 8781343811501069385742) (lf 89070240874630)) (node (lf 8191210140627843104918) (lf 1116992774085738550) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445588753034933305504) (lf 6862999529118679597084) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 1071945231530573838) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787531) (lf 3244363) (lf 15972810772) (lf 112709673787531)) (node (lf 32438747504683) (lf 9371630615761105649680) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249052440094493458444) (lf 7896125284738862252062) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1990819) (lf 1157533966891794468) (lf 1990819) (lf 1990819))) (node (node (lf 10403111059) (lf 3539325) (lf 1098962979258712090) (lf 10403111059)) (node (lf 1482805) (lf 8855139800492854706200) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 9372062977818008420398) (lf 14027432137) (lf 14027432137)) (node (lf 16175194321) (lf 1157559258209747018) (lf 16175194321) (lf 16175194321))) (node (node (lf 1270064576834273307) (lf 900809546275553310) (lf 14093533226) (lf 1270064576834273307)) (node (lf 4094124085) (lf 9150404799263056248856) (lf 4094124085) (lf 4094124085)) (node (lf 5973401673) (lf 1157503178686709768) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025498824769596) (lf 130851011411976) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 891790796242894862) (lf 13356032135)) (node (lf 24741763391493) (lf 963880282359513160) (lf 24741763391493) (lf 24741763391493)) (node (lf 113812943986823) (lf 9371864809538799108124) (lf 113812943986823) (lf 113812943986823)) (node (lf 8523604059) (lf 108862456250388) (lf 8523604059) (lf 8523604059))) (node (node (lf 43433863553039) (lf 3424597) (lf 7453223278585886048278) (lf 43433863553039)) (node (lf 11611185293) (lf 7379409277394614468624) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 9371765736944066543656) (lf 14832738445) (lf 14832738445)) (node (lf 16711753897) (lf 1157536166049300518) (lf 16711753897) (lf 16711753897))) (node (node (lf 10182981059645553156100) (lf 918823943845543952) (lf 9002956948562189631514) (lf 10182981059645553156100)) (node (lf 34638307581975) (lf 9297870665461944008728) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211795902611) (lf 9371900852629469298742) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 639585915219591176) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120409073868947) (lf 981877088682983464) (lf 115462009143366) (lf 120409073868947)) (node (lf 16980091061) (lf 9298059816646293913624) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 1157555955245629448) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099197104318) (lf 738667307118788620) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9740205152083657170948) (lf 3326251) (lf 8781596013080202592270) (lf 9740205152083657170948)) (node (lf 161631833489447) (lf 963886879429279828) (lf 161631833489447) (lf 161631833489447)) (node (lf 13490512009) (lf 9297915704756752678942) (lf 13490512009) (lf 13490512009)) (node (lf 17114587295) (lf 17248206870) (lf 17114587295) (lf 17114587295))) (node (node (lf 113811198697611) (lf 3309935) (lf 134150485868566) (lf 113811198697611)) (node (lf 131403519221903) (lf 6715398548333900709904) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 7379535393577343860780) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980222125) (lf 130852689133610) (lf 16980222125) (lf 16980222125))) (node (node (lf 118209782161559) (lf 837759151089598488) (lf 130852890460196) (lf 118209782161559)) (node (lf 8120639541) (lf 9371702677753190219800) (lf 8120639541) (lf 8120639541)) (node (lf 14564368595) (lf 9372026955618059157562) (lf 14564368595) (lf 14564368595)) (node (lf 205616728162358) (lf 945830694041583624) (lf 205616728162358) (lf 205616728162358))) (node (node (lf 85835946946058649289785356) (lf 810743601377476654) (lf 9224281872839343685702) (lf 85835946946058649289785356)) (node (lf 12819325103) (lf 6198817663272125448220) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961242) (lf 891789696731193356) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 7748371178268217606156) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10403029131) (lf 3473729) (lf 891802890870751252) (lf 10403029131)) (node (lf 89462576903014139050622984) (lf 1144046257687216240) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 181425459019851) (lf 6715425577628246376478) (lf 181425459019851) (lf 181425459019851)) (node (lf 1826977) (lf 909815645750247450) (lf 1826977) (lf 1826977))) (node (node (lf 44531361882121) (lf 3424633) (lf 7748371185964799000602) (lf 44531361882121)) (node (lf 3288702993) (lf 9371864802941729341456) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 8855274920576303972398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735727) (lf 17249026170) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84628054252200188107210760) (lf 837759151358033948) (lf 111061815083046) (lf 84628054252200188107210760)) (node (lf 67624059232283) (lf 9297942723055982067736) (lf 67624059232283) (lf 67624059232283)) (node (lf 5839052823) (lf 9372026969911710318676) (lf 5839052823) (lf 5839052823)) (node (lf 140204713140411) (lf 7305649318299359805448) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 52231030431771) (lf 927840490224205876) (lf 52231030431771) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 6346436651858344083484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407790235) (lf 738668406630522894) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244301) (lf 9002902897670079692812) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1409392645) (lf 3490073) (lf 7305649321597894688782) (lf 1409392645)) (node (lf 270367) (lf 918836589504331834) (lf 270367) (lf 270367)) (node (lf 1671368) (lf 9371765730346996776988) (lf 1671368) (lf 1671368)) (node (lf 16980353243) (lf 1157562552718147598) (lf 16980353243) (lf 16980353243))) (node (node (lf 95118293082253) (lf 3391821) (lf 945864778902454292) (lf 95118293082253)) (node (lf 163831125229611) (lf 6420169578360718196752) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912724082829) (lf 9371873817837565493278) (lf 114912724082829) (lf 114912724082829)) (node (lf 1892551) (lf 1157555957124677668) (lf 1892551) (lf 1892551))) (node (node (lf 15944596496389) (lf 3441023) (lf 115459056353306) (lf 15944596496389)) (node (lf 11363716799950966136852) (lf 6420178589958019465240) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027399313) (lf 8043618184630142189620) (lf 14027399313) (lf 14027399313)) (node (lf 1974449) (lf 1157559260625666158) (lf 1974449) (lf 1974449))) (node (node (lf 102815008792731) (lf 1080953531370700830) (lf 909835981346619434) (lf 102815008792731)) (node (lf 4094074925) (lf 7600896311467144855576) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 1157507576733286408) (lf 8120901717) (lf 8120901717)) (node (lf 16980598973) (lf 7748524298456525225992) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 22541129293829) (lf 3211559) (lf 1098956382188945422) (lf 22541129293829)) (node (lf 29140078338053) (lf 1135017068199903304) (lf 29140078338053) (lf 29140078338053)) (node (lf 963883583378350214) (lf 9298140883638609985564) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 6376054815) (lf 115459526115348) (lf 6376054815) (lf 6376054815))) (node (node (lf 1216014783430656015) (lf 3490139) (lf 91269531746326) (lf 1216014783430656015)) (node (lf 26941189349391) (lf 7895918111459421437968) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104534087) (lf 9150485872852442087464) (lf 52232104534087) (lf 52232104534087)) (node (lf 136354878521512) (lf 1157559255793827878) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 47832447000599) (lf 981874338628845584) (lf 747687700915863588) (lf 47832447000599)) (node (lf 105015642742935) (lf 6641584554839210524696) (lf 105015642742935) (lf 105015642742935)) (node (lf 133605361377491) (lf 9372080996614564446262) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664330421) (lf 639585916695986184) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8043618172539944263826) (lf 1144006675268616232) (lf 115462277578826) (lf 8043618172539944263826)) (node (lf 1564735) (lf 7896134288639582126104) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 725157614727577612) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 909804095509004300) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92919001325703) (lf 3506477) (lf 1098960780235292692) (lf 92919001325703)) (node (lf 100616656707719) (lf 1135023665269669972) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512009) (lf 7527046288075924013086) (lf 13490512009) (lf 13490512009)) (node (lf 778273) (lf 1157555956185153558) (lf 778273) (lf 778273))) (node (node (lf 113811198828687) (lf 3441009) (lf 9002902903167637831702) (lf 113811198828687)) (node (lf 855780697969049742) (lf 7822203192758487072784) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813078204559) (lf 8855364991469339918380) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554170245292) (lf 13288128545) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 6715326495144419672198) (lf 963859940656201752) (lf 7748524313849688014884) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 7895981166252251250712) (lf 12416639157) (lf 12416639157)) (node (lf 16443416787) (lf 9371927886321861476428) (lf 16443416787) (lf 16443416787)) (node (lf 16712114393) (lf 6124994647185017716744) (lf 16712114393) (lf 16712114393))) (node (node (lf 85837127663781805736230924) (lf 927837191689322542) (lf 9224317903835385970762) (lf 85837127663781805736230924)) (node (lf 12819292319) (lf 6715326497336932417564) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439131) (lf 945844441829752844) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326211) (lf 9002758782482003574796) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13624369291) (lf 3162439) (lf 1098968476816801812) (lf 13624369291)) (node (lf 92919941079177) (lf 5756068777307456864272) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410282221707) (lf 7896017198347805163550) (lf 120410282221707) (lf 120410282221707)) (node (lf 1810593) (lf 1071945232335880218) (lf 1810593) (lf 1810593))) (node (node (lf 82209907429036952849055752) (lf 3539321) (lf 747682203357724698) (lf 82209907429036952849055752)) (node (lf 7583703057) (lf 5829873772398985314328) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 9371864819434403758126) (lf 7583965263) (lf 7583965263)) (node (lf 140203773255855) (lf 945864784204152902) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 828750302635278472) (lf 954852741669879836) (lf 137450094542886) (lf 828750302635278472)) (node (lf 11585104751533025091626) (lf 7379508360984463310872) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 122609976631495) (lf 9372026973210245202010) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578660539) (lf 7305658325498614562824) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550798358) (lf 1080962877555081268) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 6420241642551826022428) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029609626) (lf 88520215838734) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 9003083041655174840332) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 10134560903) (lf 3277083) (lf 91268994875406) (lf 10134560903)) (node (lf 1319071) (lf 981886984287633466) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 8855274910680699322396) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832803997) (lf 90170758299668) (lf 14832803997) (lf 14832803997))) (node (node (lf 774704907479523466) (lf 3440975) (lf 945866977925742612) (lf 774704907479523466)) (node (lf 33538124898341) (lf 7895909104260166680592) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832738507) (lf 9298140884738121613342) (lf 14832738507) (lf 14832738507)) (node (lf 15503777959) (lf 11140382753) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801155093) (lf 734173610343907344) (lf 7453376403172240179226) (lf 46732801155093)) (node (lf 1098981675520925860) (lf 7379409281792660979736) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 50033618231379) (lf 8043618185729653817398) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 630578715964833800) (lf 2007157) (lf 2007157))) (node (node (lf 102814874558603) (lf 810740302842593320) (lf 1126008766681628714) (lf 102814874558603)) (node (lf 8389107757) (lf 9297996766251510611992) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 88519813185544) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 639588114242846732) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40134925950981) (lf 3326247) (lf 130851414065166) (lf 40134925950981)) (node (lf 810742502202319010) (lf 1135019267223158860) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1646665) (lf 6420223629252828135454) (lf 1646665) (lf 1646665)) (node (lf 14967070927) (lf 137449758998548) (lf 14967070927) (lf 14967070927))) (node (node (lf 113809185431691) (lf 3440993) (lf 9224119716864478986262) (lf 113809185431691)) (node (lf 61026049810471) (lf 6420223621556246741008) (lf 61026049810471) (lf 61026049810471)) (node (lf 61029271330887) (lf 9372062974519473537064) (lf 61029271330887) (lf 61029271330887)) (node (lf 1925323) (lf 1318954) (lf 1925323) (lf 1925323))) (node (node (lf 1252047979033067543) (lf 1144003925214478352) (lf 11006197796) (lf 1252047979033067543)) (node (lf 101167352037526) (lf 7527028270378879615000) (lf 101167352037526) (lf 101167352037526)) (node (lf 1089988771796639890) (lf 8043708259921224646714) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1135041812513849524) (lf 8781289765007005958152) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1286173) (lf 837764099630121004) (lf 130855977467986) (lf 1286173)) (node (lf 8523341883) (lf 9371873814539030609944) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978075) (lf 1157507577001721868) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105597) (lf 82472767504396) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110511187435657) (lf 3424565) (lf 84665214124052) (lf 110511187435657)) (node (lf 8486322024707362447522) (lf 1135024764781297750) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14564270217) (lf 6715398556030482104350) (lf 14564270217) (lf 14564270217)) (node (lf 729169) (lf 747686059164614682) (lf 729169) (lf 729169))) (node (node (lf 7600842271574581174410) (lf 3539313) (lf 9003083047152732979222) (lf 7600842271574581174410)) (node (lf 8781505959783715618958) (lf 7896026197850478526480) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439662223) (lf 7600869301964008489006) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574767) (lf 17248632906) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7896026205551489900678) (lf 1134996726496591896) (lf 9224317882944665042980) (lf 7896026205551489900678)) (node (lf 12416622761) (lf 6862972505321892069400) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9150548944137946316878) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 7453160220494521352200) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084556) (lf 1080959579020197934) (lf 9224471030620763357266) (lf 990879889489084556)) (node (lf 17114325151) (lf 7600770212876601507868) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 1157559254048997388) (lf 138003676356819) (lf 138003676356819)) (node (lf 3482023) (lf 108861046964236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 24740957921293) (lf 3293511) (lf 344084) (lf 24740957921293)) (node (lf 11342766217) (lf 6420151563962208682000) (lf 11342766217) (lf 11342766217)) (node (lf 981897982156300426) (lf 7527109338470707314718) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2105553) (lf 1157562553523453978) (lf 2105553) (lf 2105553))) (node (node (lf 114910844559503) (lf 3309947) (lf 7748380193164053757978) (lf 114910844559503)) (node (lf 16174686383) (lf 6641530511643681980440) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 9150512897748741242926) (lf 5436448785) (lf 5436448785)) (node (lf 9372026984762365821102) (lf 1157559257941311558) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 972878685320454280) (lf 1116982328255512604) (lf 7748542329347709157414) (lf 972878685320454280)) (node (lf 138001528610971) (lf 9150395792063801491480) (lf 138001528610971) (lf 138001528610971)) (node (lf 999917878962176198) (lf 9372081032898448162936) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9372081034555501134010) (lf 891787497708011528) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 105014032031895) (lf 837769597188259894) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548449) (lf 7600833263271384809500) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 17248141326) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 1071934784021889038) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p40743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac46208af716260d7c1ac836716322c6c59687b9062a062c40d87c9101204f40f093098bfa186430f8b29164a15263158548a5d31044051431587720c5295fc25505ad3106202813100663102198c7b9063221743ed886b06620fba105cbb903d2060401a8033257e082c57b822125d20fc40f093078c3e4c16311841aa6071ab437d53018442188c04e81e28a93163428f86650a924bfe45e88ad920e22b2461c7e11186199297ec3cf163a0edc1ea83dd16362cc497dc7b506294ba60f480350066005400880ed01d600dc0c08bb9257e082c57b822116264ba41d681e10c3e188c31292f316422cbc58a92f9873e215a97bc66909cd4bd6217803090a71efc3e08b2f165a18241cf87230b2e153415388af11e2214a979cdc325e3027420d52e9806600540088013043a03b40758037006a00e40c081e917724afc1058b1f1626250c57b8b1925d24bcc1c683b1076a2c54597885716421044592872b048e4bc483b52f38442078420786230c4a0c045908b2f162a0e6c42b52f18d5e1d02977c58b0b4616bc2d48b27165a2c94394860925a1215e30682a70922215c44dc8c511354bb643492eb92262442974c013002a1ecc3de87bf0f822cc45978b2d07361c941a7831910ba1f6c43583ef077e0f140c5813b10364b9e47d8808a5cb1ecc3de87bf0f822cc45978b2d07924b8e1cd834f25ab1c9496a420b806600d40c08bb9257e04c4054821f041608341ed83f10cce19340f092d6a5c32d840578ba2a5a71d143a48bc4a2bb457c2e4915c862b0e3c1a383ef25a60c5296fc90710b94b765b880af177d4b6e5ae80af170d4a3e1138279089a4a3a96ccb5b015e2de296bcafd015e2c2296ac31907de4b4e42e890710d54b463dc854d115a1f6c45e856d0cc92076471881ca59f0d3c93c52cd8d7a1b5a0bbc13102ed4b2e7d7800d048d4b263578b2ca58f2cbc3928b2ca58b1af436a52c3848e3eba6e1c301075608f46e18dc1081d4b0618083ab047a0aca95fc13125694ace1cc92bea55b002493d528784464a4433d840e98830d949554bb983d206040988035006e03ac10e80a90026004400a8bb9068a0fcc1fd92b107024a9c1c98c4116260d7c1ac8b19257e2c6a5dcd28703d204c401a80370152004c00a803325660fdc0bb8bb9162641b413c907a97730604956818717714ace09892b320d9310e11e83ab063d31061c9834506c20d941ad8c4118864afe1dc865b8cb60c5295ec2290d7a4a6295dc69f0d214ae61d592b78602103a959d2b503024ac4959907aa56b088c0bb52b384f22c4a5dcc3f7015208341ed86690c8619349488b6b015e2ee2958c21f04154abe35e8690a55b0fdc054820d07a20f6c334864d25222d7e5cb80af16bd4aae62392a98b6205e2953cc4506ca2c72952c4bb08494a8e41583ef0fc221c2712ce231c4a103a65ccb4d252632e2950cec11d7e103a94fc7a70df54a7674d8e9d081d4a6e038849d01414a6634c8690a52f0f341c052858d824a12630cc6125262c5a714ce271c52103a906c46b241a0a5294ac69d04bd4a4e11185b102f94a46111817c8feb1fd447d888ca51f00c4007528d88da4a2e91588a491ff22e447f528988de09348f6888ca493159c9248426a50f00dc01a81e90fa14a1634d8690a5070e8493c456391c61fda2b0c5630ac21992940c42524ff21e43e4888d08d549f648988608fa30ccc3e8527b895a02823e6c7f70f9a20e412652798f6e18441f781d710d649de4838824a4eb1eec384927387de236446d886e91fb229447188fc9017113421a47d18276202c3e8883b049d47fe001843c913b244c44e485fa41a11b2413c2bd23fe0a4a32dc85d10be1f6c3ee886b104e0fbc32d81d6a4e320ec937c8cd1015359e3e187bf0f7a35b436f8d66a4db0afc1638df8a4d719d4336840d07f2069c2fa8111041d495692a842490ff22e443f5269857a0a5a933c0172472000490e881c8fb31f644275265909a1f4e00087d50fa5498e237920d052d49863ec883ea4bf20fc214925d8fb2220292dc8fb0fe949662bd802d02c1495e3e187c10d621acc21f8267084a093492ac87f117220f2929c6950d6149462a2841aa49f1a54348524d8aca492e21492498a52491e43c88fb114548ae471888ea41f1efc3de86bd2456483c3c052458aba34ba921c44d087548ae33a866d245617cc35e922ea483127420d523f85661b4a91ec7c30f7e1274368523b8382005c044480391f2200a91cc1c1031d34a637186df1a5122a645c88a8a46f2334453523588e21b42919c44d0d6148c615f8292a45f1f0c3df849b0da148b61638250a4571af43df87bd0e3a483c3bf412f8382005c09752298d2e1392913c6931e1d48963e087bf080e1004911c31d0e751fb647c87eca44311b490fc001111e487647187caa4370154085521981f2007403680dca42f0a6436952158e92343a909c7471ad54846905846ea41f10041fc8380a41b2134905c8b91125482625c920788de481621491f51119480e14c8292a4031f0c3e086b0a3ff21243e48837049947f6012800ea3f7070404451f980da007400751f780da003a8fac8fb10f1212e471884aa3e715ec2a151f184a247be42491ed91f620da8f5c4b90851395e72b82bf1c9547a615f8296a3cf0afc12851e5897211ba8f1c22905ad478628082f50e11) (ReplayFast.packedGroup 6 0x36e47d982d71f6e0a642078253074a0a4c0db884d0b6e1f54449846f015a2c6c58e831516314a3e17d81b326160e94947930c973f04c4054930f001601bc03b8dbd258636e4180840f074a06dc5cf863f16be4c56309861508352e7e7d78b9f04f20ce2987c0e503664c2c1d28301261a0abc6de8db9081d4c367108e1f081d4bb628792b70c7e4b8623884e6a5b70f741e783d526194b6659180ab16c94b5e05692fd16314b2e43583eea5670f741e783d5263a4c3294ac139170d073e1db821d25ae4b641cc81cf104a1f6c43583ef069e4c52196c2fb073a073c41287db10d60b5c16e82530dee2e0c5d887b5065a0fba5d5c20b002641825d4c2bd04992d7e2848b5da5961a0a404cb1b01562d722b0c13100664ad21e2c53d0a7e1c742fb4259851a1a6413241d1841604c401a803701d603b405480130022005410f880904b20fcc95882130c92193432781d1032e064c0ca83c5169e2d142b08aff86ba1d0c5a547d1a5da0fba2b0cb4f168a1d2459c43c588060fcc054835f06b20d9c5bf83c523c64afc00743c5843a4b6496d831516bd074609880a9043e0fcc109864f0c92190c3338629080e0fec10e83c515f22d3c5a38b450f6a18142a481d11686208c41287e50fb622cc45e86650ac216442e78b4b0ebe1d8498c8b4c878b04c4054821f07e6084c327864d068a0d7c1ac87d1078924463a18b8e8fa3100c1f9827d05ad0f1610e92dd25ae4b6496d8399078a196a12cc809043e04c401c8035006e02a40198aff07ae0f6c3e88259167a251459a80af16821934284820d0326065495b800f09da4a5401842598fa22bfc1ef83db07ae0f441fc83f5076e202410f8131007200d407580ed043a02a4009803310c24acc326820d032606540cc825917622e545b08b8317521ed43b392e112221a0c5d593038e8a2eb25d5c5ab0b4a2e942a48ba6922318bc3da850b17561b7c3d189110fca234c38452e18c3e188c20a42598a124adc27384ed0d86003c97a825926054ace01a880915fe0f6c1eb83df00724b8496e92db0d5e1d149874861844e08a414647d195fe0f7c1ed83d707a20fe41db8809043e082c01c8035006e03ac10e801300221f4459e8af9169e2cec59c8b350f6a0e4c05781cf1682208c412864d0a121f943ed886110d60fbc1a58b4b06f216bc3b387630d062d1c30b8b4c8fa32bfc1f88809043e079c1058131007200d407580a90026004495993170c9a1f44106531787be0f6c1eb83d1076e4c5a98ecb0517622e545c187b50726073c41188250fca1f6c430886b07de0d2c5d683790ebe1d9c3b18ba9175e1ccc30b879c8fa300d401b80e50026004418e823d04f22e043e88fb0a62f087496d92e125ba2d7c96b87b50726073c41287db10d60fbc1a593158d5e4c3e5dd80af16d94ace57f83df07b60f5c1e88809007200d4075821d0152004c0088015173e4c3432692b2a61b4c545d852cf8936120a965c44b09cd4ae6238841aa56f10bc00752b38a121a9c356844d24f3139c27686c30df52e7e10e92db16be4b5c96c8b7d868e4aca57fc809043e04c401c8035006e03ac076821d01ca02a40098011002a00cc95882130cce19b432186490c9a193c57f8193032a065c5be83ad081e2e7c59e8b4f168e2d145a087b50a9202bc5a18b3505f24ba40f24b9f875a103c1d6828106392df610e8b7d128a2cdc5a78b411676003c3da80af062a2cd459c825b06812df693c821d16fa4b84989931096fb08740548b9f05f64b645af831516f92e7e20781d9251e3eba57fc1310152087c109864f0c92190c33686670c5220241058035006e03b410e801300222bfc5cf8af9169e2d1c5a287b50c0a15240e88b43104620943f287db116622f433285610b22173c5a5875f0ece1d8439a8b3b169a0e8c3ce52798f6a2dfc3578bb0973f0044009813115fe02a4958821f042619b45cf4bcb80262e860088fb4973f4ae40728b9d9f6a2e06037809e96fb0cf496d4aff826202a410f82130c9e192432186291012082c01c8035006e03ac076821d0026004400a931716fe2bfc59b8af916962d1c5a2839926392bfe01a8809026202a410f82130c9e0054008801301da03ac01b803904164c5c5bf86490c8619b431492b1043a0394986930f16fa2bfa5bfc7b50f722f2a5bec13106792bfe5be92b7071a2bfc1d98b7f062a2e4c5c78b0117220efc9674b7f96062e745c08ba1173e0d3c1e2927896fb002404f92ca95ff2df457f8b7b16fe4c7630281cf0b22206a463c7e3118d4c3e00a80110026039405481312562087c109866d261a190c987531b84f20b5a98bc1310152087c109864f0c92190c33686670c52087498b8b3715f22d3c5a38b450732073c3da8605104620942a487e50fb62d0c45988bd0ac2173c3af87670ec22cec5a683a926331cc43ce53178152087c109864f0c9a19b4958821d01ca4c3435792e117624c4c98ac7b526214c4e1298338a6232e0c5bb831517294c3e0dd800b00de4b0c7d78301055a103a986c21f03524c2c18083a5081d4c2e04f92c3044e3eba404c21f026202a4019880907e6084c3348178997f1ed43dc8cbe98831f744774bb983a2206e3328825120e22f2404c21f02ed15262ff85488f934a8c0e7420b826200e401a803701d603b410e80a9002600540c081e91772082c1f983fb080a)) (q (ReplayFast.packedGroup 6 0xf543578b7f1966142442e8b5d16de2eae5c592d3178d2dbe09c8b890a922e322c6c1f3015604c410e80e50faa0cb45b48b5d16ce16345d587b30f7e1f045b78b6d19571c8c304866525fe15325d5c50910ba2dac2a487b90d5e2db2429c853078a2c6c65587bd0f822eac5984cab878a2c6c17d83ad0442103c1ee8b310d5e2eae3a28b2c90a7250c10e80e501521f5442986690ce2168c2d785a9164e2cb459287b90a922ca45cf8bab16e32dc40d0847b065d2eae5968b270e8e2c6a5cfc3ad044206740f048538a120cb459386af165a1ee45ae8b250a922ca442e83f910a64bcc58a4b5d875a088430f81e116ba07925b8d2b7001e095c0184b5d80de0c7411e92e896b706e403792e890bb088442e43198066005400980ed01d600d401c81d1039e05dc098821d01522eac0f880ad16b632ac2c5867b0b4616bc2d48b7119660f1417d822106322e2c5e28bc1068e1ee4394831506622e641c68b9e86330bec1108139171e2e243dc83190e52152420792d1171a181c5ae8b84996704c45db83c525292dc60988b7099570bec0988cb319561abc19683c5044232dc5c58bc50f720c545cc83a7079e103c3de8745178d32de09c8b8f063232dc3de8b90996f088420783dd17231d0c5c9485d8c324ae218cc34f0f720e341da83ef172221ac39287db10ba0c62655c2fb04420f145c38347196e1abc5dd87b9062a2e5c1d3840f0f7e32ac5de4cb787ba0f3c5df92fb172d32ce0988b79065a2dc65bd8139078a2dca5adc0ab044204c410e80a90faa2d6c5b8858b0cd219c433d85a30b5e16a45b48b6d16ce1ee4394854925a22dac3038b6318c311c45af4b718a1202ac0f88131043a1abc5b687b9069e0cb45b48c6116e21efc5b78cab87364b525b8c22116e21a0a630c6190c3e2dac2a48b6696e3192c3a18b70975700cc00a801301da03ac01a803903a2073c0bb8131043a2c645d582fb25fa4c4c58d92c9039e08840e8803501d6087400980150f720d3c18a8b1d074e103c3df8b2f07361c941984bab9632250c1108131043a02a43ea8c611756162c33885a30b5e16a49778b27165a2c9459787b90e5215241da92d116520784303819d03424bb45904bab96324b9428482210cb62c9c3578b2d0f722eaa5f9d30116412eae5d593090d052eae325874316612df611083a7079a103a32dc50904421914983868282ef08840bb43c587aa4c4a197c3c50be5073e0e8820b007200d401b80eb043a004c00881cf068a0cbc5be8b3d188e2fcc1b0836903e232ac32d8cb696fb0d141af836506ce2ddc58f8b0516fa2eb2197c1cf068a07441058131006a00dc075821d00260044019832f19662c4c57c81f1015a2d045a487c907322cdc1ab8baa96931ee43dd8b4b0d522d22659c405179704c49544bb988060fcc8f1432f839e100c1f9834503a2082c01a80eb0152004c008801506be0d641b28367065e2ee45e58faf04ea0b5a5e5c0e500de49ea5dcc21d10122ee405583c115ee2c6432d8b2c97732c5c57e8b5b16da2df60f8865b87321ee43e4460b815e02b458b432f86ca0d641af840307e60d1410e80a920b609d482e905f05ae0af44048afd16b60cbc1cc865a839f07441058131007200d401b80ed043a004c0088033039e2df459e8c4717e64a440f9858b0b5a16cc6598cb70c161ee45dc4b7d839e07441058131006a00dc075821d01ca02a40098011002a00cc9498b13128a02ac0568b3516822f2c5be8dbd1f5e36e412282431c6a0eac17c81b7173f0f3c2074b7d802a004c019813125262c4c5a08bcb0a12251403780a116fa2cdc5cf83f707f20f3c1ea81b7167218fc30a81390d06168c5a24b9f97020eac17c806f01422e7c90681b703661854238811305ba0c842f886f50de636ee38c869096fb2be40098011002a36ec1e783d516762df459c4dbb97020be403780a115f2004c0088015173e2cec5be833d16712f2e4a281311c36416c70e824504860be41d5840f07aa2eae59c8139168a15862d1832d8c8a10ac2c341cf83a2082c0988039006a03ac10e80e50152004c00880150ac22eac0e78b1f160a02ac0f880ad16c22e8c6e18dbd1b7636e419683f125650cb617d832d1796103c5a883a505ae094c9884dc3802600545c08dc325864b6a6e1cb050026004400a81b91f6e4c4c5bb8b9516fa2e0a5e5c32d1b862d425cec3cf257d073e0e780e517562e749618bcaa5af21e421352c387e22e0411e831ca57318fc3414b9d839e0054008801301ca2eac0dc8b9ca51f16a42ae47d58faa4b620dcc301251d06de0dc8009036d38d62848e34a55b16a420d528f847a0eac986520d8cda19bc2074b5d8c7e14241fc83f70c2a11c45ae4fb78602004c00a83a526364c320e7c01100263ed407292ad039d38d631f9315251e2d7a5cfc4870532004c1b683a51c5248345cf840f093a38d25cfc49d1c651f5605780ad18c1073e2b08bab03a2082c01a80eb043a004c008801500662e7c1fa8861039e0ad41e781b7036616dc037807725863ecc7db8299052621343ea889325ae11ba0e7c1cf00de3ed20e7c3f510c20fe41fb80a9036a06cc1e981cf0a124adc31f84e70bb64a3e95c85a90d05073e0e787b525b92e7e2b08bab03a204c401a80eb043a03940548013002200540198b9f056a0bec430928f00de01dc6de8dbb2586) (q (ReplayFast.packedGroup 6 0xbc41cf82a710a221543ed87df11aa242c3c786590e1520fe41f868b0d0a1ef43e087c31a661efc69b87b30cea103420081e5182e18441d0878f120a1f6c46a885d0e72480420886d91a4a08f427e8caf05ea1c2a42ec401080e0c8241fc68b0f7a1f0469a87bf1a6e19d420684011a2a1cec3928b2d1c7a377c0f2883f182e21740e08e7c9667061c3b28e7e965b1f0c3df8b1b163f0abc25686d896371ef43e08d350f7e34dc2038401064e2bfe68a89118e4a3ba2380c90b0fbe226424846ff8e021a1437f483f8f7a100433a840d03ca305c509867f0cda377c71e81c11cfa244441f800f1dfe01cc03b8e1509ce3c3c25d8d2c922338f43de84010cea10340f28c17080e23e45c981190642345247cc67b081a101c0bd801f02fd229e0f28c1690bb1ef433d840d080e1004087832102f638f468a8119172520fe3de8a130cea103420081e5182e003c6ef87bd142619fc206840b08022174039869f021220fc1318ae304ee01fc1598ccc90bb3adc3de840b07f201cc7698e1505ae0af4674483f9c2a1ef433f840d081636c408580e715c5202678184b91e311f9e03981bc8cb71f0c3df86bb0da116361c181bc8b1714a42b0c001114e23343e745498d3610f223dc8f90fcd0cc63df87bd0efa17b49074319907e4974213431588160fe4015802505ad09662bd843c847f00b421e420b822601cc00741f18b8e149a0e8c7bd0c961a0a0e7c3d1035208420dcc86104b105de180823d051903b6076839507223012076cbfb073e308a01cc7b90b2218ac33240378cda1ef493c403587f219b41084031807200d401b80eb01da08740548013002a00cc0e881cf044205dc20381b900622c4c59e80ad16822d240f88b430632162c33486710b4616bc5a28b4b0272152459c8b4706ae2cdc39492d10c0e318459f41f18a12101c110861f0b521a0c3258645169e2d1409c8aff167100c60dc834502620874054835f06b20d9c0f88bb9047e02b41058b8317462ddc5d681390f722e9c9888031065a11ec5d2872906620e6c5d78625062911ee30f8314865b067c0cd800e862b0fec429420b86ce0d641af8407068a04c41058315065a15845bf8b8b16f62f143948331072e2d5c20183fb07e611ea196c36706b20d7c20183fb07e60d145bc8b8717762ed43948331072e11ec5aa43158442157c09c8b7f170e2dcc5c785970e524b443dc85fd0c0e2dbc5c2863f18c1082e5dc836706b20d7c20183fb026216a42c6865b065a2e2c5bd8bc50f720c541058b988cb72ee41b3835906be100c1fd8b79170e2eec3dc831504162e5a2c6c5a90c3e0d9c1ac8407044204e45c38b8f0a121a0c3258b90847f02a41b3835906be100c1fd83f3068a087458c8b1b165a1ee418a92a7047e2c943948331072e2c5423dc2d704ea4bc4159423f81522ee420183fb0417187c11081e1033e066c5ce800e83e30d640dc81310c16202496c81f1015604e45b0856116d107c60dc860b25b20d64404836706be101c1fd8345043a2c7c58c8b2d0f720c5495381f1164a165c3948331072e2c5410585a3164e15249688b290c0e068c5f9420b8a12196c42e8b270a922ca20f8c60b25b214241ac8809080e088430f85a90d06196c3258b270e922cc20dcc22102620d941ad81f1037232b409c8cb50b4e05e20f8c365044204c495541b984422f2a0bbc1cf03a2082c01c8035006e03ac076821d01ca02a40098011002a00cc0dc817716262cf405581f1015a2cd45a0823f08f625146de8e21055e090a23dc3ad128a08840988b490b1a2d0c18c86690ce2168c5a281390a922ce45a383d5173e103c17c847b0342003c12d92f488f7088419781e308f611c4051458d875a1424110861f0b521a0c0f081e50c8a01bc5a2813916720f5420782f925d108fe0988b37047e1ecc3df87c119724b8c5a5423f966e2cf4284822102622d2411f8b430632162c33485a30b5e2d145a581390a921ca459c8b4725a20f543048607169a2cfc1da8471081e13ac166834086332d0c284885d06322d1c2a48b44847f2cf42d4823e863314241108645260a1a0a11fcb3d0a12251411081310c3e1a0c3228b4502722ce41ea8319081e0be411f861f0442416c20881e5078b01bc0514319967a0e341d883b5166632e442b8411167d06e60e7822103a2082c0988039006a03ac10e80e50026004400a803302ee0c6458f80ab03e22d8417d83c5075a06e4207858d07ba0f545d88b8302722e9c2d29302806310cc12a803090a708840f041b987f236f470e81b900de12b4051458d875a0bec110840f07ba0f545d88b830b1a4c0a3eac507082d163620c87350eb90f1617d822116ee4b6c1e2840f0f661efc3e08baf25c62eb21e2c3a7076a2ebc3db83c526210c6601980150022004c07680eb006a00e40e881cf02ee0884105813106320eb4429858d0cd219c433d85a30b5e16a43ea82fb081e0f741ea8bab07ba0f5448847d5815604c410e80a90faa25245b48b6d16ce04e43dc88090a922dac5cf8b708b1b02b40f98131043a03942c68b5d0f661efc3e08b5b17120cb45dd8bbd176a165c6554b8982620f143e087bd17561f043de8911827224445c94b7f971204e45e04b5b87f236f45ad8e1c96bb0bec1d682210262103c1ee83d50d5e2d741968bbf170e1d145dd4b5d875a088417d840f07ba) (ReplayFast.packedGroup 6 0x3465dd8e2d0f7a1f0c57987c11af61f845e483550b3e086c3df8d7d0f6619d42068407080212fc0548025004e03546b484f90caa34340688ca30c721f7c1f182ef19b605dc68d872502321d5461d88eb03c21f940c08b868fbf1ef43e187e11792086c03d840707f203cc3ef83c301e119563de87c30fc22f2410d807b080e0fe417480f30fbe0f04078c3410571035625f802701522eec3de87c30fc22f245798e2d0f8235ec1aa859f043601ec3df8d7d0f66034c06a8ca31a1a0f1c17487df01e603c432a84ff02ca29040fd8411105a35bc3f2872311d61d523efc7bd0f821f0c6bd83550b3e086c3df8d7d0f66101c3fd87fd0fba1f7c477886f0eaa0fbc392839f1a3605dc66d44bf8f7a1f0c3f08bc915e62eec218867f0d4e102c1fc8bad097e4afc01b44bf97761ef43e18af30f8235ec3f08bc90b3e086c03d87bf1afa1ecc6b48bbd1a1a1bfc05782e91c22381407984bf09721ff470487df093a2304520860d0cc92ef620583f9257d10c600280030f861ef453787c10cda10341fc802d0052084c651869708621ac46b992b7026a35a40568de897771ef43e18af3000a000c3f08bc9043601ec5378cbd00820bcc5dd8b5b177a1f743fd80f701e213e40548d69256e2eb25dec2f300821ef43e087c31af60d542cf821b1026210c0b78131177a09c41248bb0977b001400187c30f7a29bc336840d07f24adc0148d691b1e084c0568ca297771ef43e18af3197a0bcc3f08bc900821f046bd83550b3e086c03d801d003e008c0108bbb01ee1fec3ee8813176205ba5ddc7bd0f861f0433f866d09f235a42768bb58d2a1aca5d8c7c30f7a19ec336840707f2161c1a084339ae604dc15c44318f861ef433f840d081610cc01184311ad2042c6a88af3008602b46c74bad8f7a1f0c33f840b081a042c579866d09f213fc6b48a41093a139a3f0c8f9174a1f845d5c7c30f7a1f046bd8147028a2e9e6b9874705711f865d2813100f61f0c3de8a6f081a10041fc800f00da01bc0388b47006a30ec6518ba7175a0ae40a78d730c6e2eac3f04baf85863ad23f0c7bf0f7a1f0c6be83a10c2208643d9840107f20754411882b0fca1f84416890d03ee1e2c1de875f070e353a5d6c7bf0f7a1f0c6be83a10c2208643d986750cda0f0c5d681d5104620ac3f287e1105a24340fb878b0c621d7c2fb8d76975b1ef43e1840107f22eae0c183811a9d2e9e3de87c30f7e35f43e08d7b080e100438f87250642346a5a3c675081a10045a34ba5881a101c33d817a903708640c28631103607525d1c8f5173f231440b4b9d9d563b1415f8efa972701d4013800e97230e840eb43e98e4a0fa25c7c7c30f821efc39c868b0da52ce63e187c116712e2e5c188ba97131f7c3fe41498cf619b4206840707f20524948801d04252e1e41681f8970b234c5c1c91310592dfe34a86fa91c323ec4704b7980de00d25bbc7c10f7e1a3c39d4b718d121ac25b7c08d001d0916113824496db1f043df87bd1afe1d1c6ba4b678cca1d5462088be96bb34443708d6c96b71f0c3e086b8969f101c200831c969b118420b4b4b8f861f0434c827f0d652d2600f8338968f01bc0f0486d87de21b43ee88ef0ea92d163d98b3d91da1d52577c7c30f821a6413c86b29483290457787bf0f861b643e08b3d047a1b4434286b294832bbc3df87bd14821f046ad8d5d1a322d0c3928b3d0cb6091413c8f171da61ef420583f905b23adc15f8cf6967b1efc3e18b3d0db12d0e3e187c10f7e1cec34586d0967f2094483881095df1f043de8d5b0f7e35745778725167e3462577c7bf0f861b6403d87bd1ab21ecc33f866d08160fe4368865b0d7a1afc5a18c2f012e2bbc10e82f70a0a1c2c46e87e10ffe03cc05482dd09d633dc0578d5496871ef43df8d5d0f6619d4336840107f2086430883a10f1e24343f0882b03aa06041c385f71a7a061c6ab4b418fbe236259fc7bf0f861b64157840708021c7c1934b3d881610041594b398d621f0c3df86850da522163aa844711e6236c4424b37823e046c609484791ae1f7444184468fc71f8c423483f847a0c9a04ac095001d0ae641f87bd0f8234d43e187bf0da22cdc15c4b2d85ee141438543e987361e3a15cc2b90f861efc41f86d10da61ef433a840d08022cb41f48c17013a07921f4c7bd0f8234d43e18d330f7e34dc3d9867b081a101c30883a10f1e2b8c48283e906a60d543ed8caf172623540bf870b00c214046914b2d8f7a1f0469a87bf1a6e19ec33a871f0e464912571c3a10c221d543c788ed114f241c48242b98f861efc41f86d10da61ef43e08d351a6634dc3d98675081a100415c8caf06a60bd45968b390eaa23b447787db0fba241446b870b0cb214143c78ae30742026c4534b398f861efc41f86d10f7a1f0469a8b378b2e166c69784111a452cb63df87bd0f8234d43908d3685731efc3e082b915ff1c6c2ab873885731ef457f87c30f7e20fc36984070572310c68a42b98f7a1f0469a8d230b361f0c69985010f7e34dc3d9840b07f21c941a787550d621a6434a88ef1d6e3c5c3ee88d70e160ae416c8ce895ff1f0c3df883f0da61ef43e08d351a6e284c2038b2d18862bfa596c71b16371a9c34848518fc6206241fc83f0d16489458d483f8f7a1f0469a87bf1a6e1c8441f822b0f7a1f0c69987bf1a6e1ecc03d82af199a)))) (q (q (ReplayFast.packedGroup 6 0x1e2c48487dd115e152c08d83c08a9b1ef43e087c31af61efc6be803902620e84308867b081a101c1e0859704320d5408d843182e22cfc0e940e981d216443e187bd0fc235dc2f58077007210c409887c30f7a29bc33d866d081a101c1fc800f003a008c1098581194635cc09a83c0886317bc09887c30f7a19ec206840707f249ac0bd854d194503a62c887c30f7a1f846bb85ef007204c4205840708020fe49438bc901d249ac59b8ca281d31ef43e1840b07f21004203803902624a1c5e4867f081a016c0868af30b221f846bb85eb00ee29bc33d866d001e10c42c080e91ae604d465147e18b6e164403b81498d7e4b3a074c66d02620fe420682130f861ef40a48029004e03a2329c40707f20cf22c8c03902621f0c3de866d081a101c1fc820f19460f8c2a6cb3717910f8e01c81311749054e0a983c182f62f220a9c7bd0f860fe43368039026210341078ca30cf6054a1a9c7dd115e15320a9c1351ae6050e295858281d71f0c3df86d881d32ec45e4403980721f6c48287bf0f7a1f0c6be83a10c221f046bd87b3080e10041f4878f0ffa346a01cc7bf0f7a1f0c6be83a10432016c3e08d7b0cfe1034205881111da03a468d80391792167c1aa816f02da00cc08d810d1ade2bcc0208043197a3544075822b047a336c03f82ef0822290427f885681d71ecc2038401078100e633d840d080e05ec02d87bd0f821f0c33f840d081600e4579810d00ba017c35c40398f7a1f043e18d7b01d635cc0748d1b02a6050c1a980391979050e3de87c301d2346c0758d7310d608643df87bd0f8635f41d087b302a60fbc45e803902850f06193871f0ea9050e47c840d080e19ec0bf80e50f7a1f0c537806702862eac00741438f7a1f043e18d7b0b221efc6be861104321ecc33f866d0286328c31b83c70cca343427f84f9148235a40678473089e139a0a1c7c30f7a19b4206814b05720ee41e08d4f1a1a032c0e74039881a101c33d817f006623e43de87c10f8635ec2c888bd0ff21efc6be8611043229bc3d980611aa2140c332803901ea18dc6bb80a91946050c01a81ab001d03ae3de87c310d61efc6be83a104321f046bd87b3029a053c65182b906960f0c1f787bd0f8603a468d87c10cf61034203817f01d6054c579805d0d71054e02d87c30f7a0bcc1778cbd2582336a075c7c30f7a017c0308af305e632f2074c86b105e20443df87bd0f8635f41d0821900b61f046bd87b30cfe1034205834f01e22f240a986530b22166c6b98d51174a05340a78ca305720f0c1f781fb0152042457980eb0f861ef433d840707c60bcc0748cbd03f60184651814d252103ae3de87c30f8235ec0a9859b1aa216446b98653102203c45e4834f10d620bc3df8d7d0742086402d87b31b7e05340a78ca305720f0c1f781fb05e603ac65e80611b15054e3de87c30f8235ec1a787bf1afa1c945a240f1869e08642cf811902d9016e3df87bd0f8635f43e08d7b00f61f845e4821b0b3e0d540788d1b167a209459e87bd0f86054c651805b0fc22f2410d8a6f0cea103420081e1030201bc1968b79001e353c481819d077a1f946bb882d0c6207da5bcc7bf0f7a1f0c6be87c11af603c468d87250736016c53787b300de0cb40078d4f033a35dc30187650f152cf63de87c302a6328c3f08bc9080e0fe40988b3782660cf415c40f181e2101c2008aef06392bfe3e087bf15fd2446087881380de003a219c8f11025054e219805b0f861ef4537840707f2054c19e88eb82a2003a0a9c2b90866016c3de87c314de054c00748259876184408c8b91167e05b20a9c7bd0f821f0c6bd867b0cda10341fc87471ae6054c2c18113041d10ce206806d16f103c602d87c30f7a29bc3e08d7b01e223ac0078433194605440a98ba688671ef43e180f100b629bc475800f0fc22f24219871f0f8235ec1aa859f0f6620943ed8b3c904b1efc3de87c31afa1004078805b14de23ac007810f0cea10340f08c3b074218443f08bc908661c7c088821b00f61ecc3368825120a07543c581850ebe17d46bb48eb8f861efc3de840d08160fe4036806f11d60b5c01a8d0d194602ac579808f011a1b62219c7bf0f7a1f0c6be87c11af619ec33a840d080e1004088810f064215740f08d1b1ade2cdc3928e3c81e3016c3de87c30fc22f2453784070802393c07888eb001e244419087c30f821efc3de867b0cda101c1fc843306721ce415c81371ae614bc2c149118f861f043df87bd1a362e1c3df87bd0f8635f43e089111af52e1e39d84338f861ef433d866d080e0fe438d83410b0610ca475c7bf0f7a1f0c6be86750cda10041fc806d00de01c490783870bee385c6a787651aed03c672787bd0f861f845e4866d081a101c1fc80a90426328c09980f08ffb1c7c19047df8d761be225fc6bb0df5016e3de87c300b6034401280270182030c68686ff097e395c72344bf8f7a1f0c02d87e1179203440148027004a2ec2068c7c10f8619fc206840b0216015402986b880b71ef43e187c108160fe45798bbb01a2007400f80230042016c25f8d0d24a60b7a25fc7bd0f8619b41fc840d0426328c3f08bc901562ec46f440d58f861ef433f80370dfd03463de87c315e61f845e4843101a2354402180d5097e19563e187c124a512fe6c78da50f861ef433f866d09da36bc2608d6881ab00940138bb11b2d) (q (ReplayFast.packedGroup 6 0x1ca46b840f18bd615fa068c7bd0f7e2e945e68d5300661f0c3e086b9050e03443df87bd0f8235fc1aa80c100721ecc2038401064e3474078888481a31ef43df8ba5179a19b41fc840d042632940688e4481e31efc3de866d07f210341098ca506263864068c7bf0f7a19ec33685c0806f1efc3de866d07f21034078801f0426329410b8021004600cc01c87c1006e354c28087c30f6619fc20580d10d722bd402b82f7179a05f438486db01d713b416f80ea82fb1efc3de87c11afe0d542cd80390a0219ec33688d911ba236c4628815110e05bc222856f091903c63df87bd006e354c206867f0cf619b4205840707f2042c57a80f1005e00b40be8213179a32940218d8f0156195416f8d1081e31ef43df867f081610340858af5006e1f0c3e0866d07f21ae432a84ed01d6095416f40eb8f7e1ef46b680391a221b8447c40378f8619fc075842f03e61a5401b87c30f82102c1fc92bf0d6503ae3de87bf01e22bd46b680eb11de0c5447cc7bf0f7a35b43e18d110dfe02bc70848ef8f7e1ef46b688ef01d603c457a87c3081a19ec336840707f205f41098bcd194a02b46c78e1100821bfc5de8cc091df03ac01c84f70f7a1efc0788af505ee08743d9840d0cda0fe4019801f04263294056870901ea21ae46e87fb918a1ffa078c40d0cfe102c90d40eb8f7e1ef401c867b0cda102c1fc86db0dc2344416f825b005600bc5208d3681831efc3de87c11afe00e43d9871f01d623e45e6821b06aa167c3aa88ef11e21fec46b80f100f603040688af505ee141438480f70db6010c0208d53198207cc6b68bbd120907ce33f866d085e13b2060c0f100f61efc3de87c11afe1c7c07588f9179a0d543d9859f0eaa23bc47888d70ff6086c01c80a902ee2bd406080c31a2235b417584f70dc21c220bbc2f70a0a03ca078c7bf0f7a1f046bf871f01d623e45e683550f66167c3aa88ef11e21fec10d8039081a19d4203840103ca30f40788af505ee141443581f30152009c07980f500fe0204021804119ba35746a98cc102ee205e208874083e700e43de87bf01d603c457a82f70f661f046bf871f11f22f341aa859f0eaa23bc47888d70a0a1c2436d867f0cda102c1fc81f3102e00b401584ed05be2d72482c6e11a21205e40b80e71bca05946f448179b7a05946df41f38f7a1efc07580f115ea21ac01c8505080219d420681e5187a1f046bf871f11f22f341aa87b30b3e1d5447a88c5102e23bc47888bf043619b41fc8d8f1b16364c0b781cd0262199410981f3194921ae01c82f70f661efc3de87c11afe1c7c07588f9179a0d542cf875511de23c446b85050e121b6c3fd821b081a19fc336840b07f200cc0118021003e007407a821309da0b7c6528d6d01623442078c40d0cfe102c086801d021103ae075846101e1170609a848d8b0e35d2078c0eb0f7e1f043e1840708021ae435882870d0e488a075c7bf0f7a1f046bf840d080e19ec0bf8bcd0b3e0d5438f87b30eaa23d4462881704362414098816f15e623bc47888bf11da241c44b867f0cea102c2008aff10d610446ae848d03ca043461e8af501e2010468e8cc1258203aa246c03909fa1efc3de8a750f66103433a866d080201ec48881e1187a183c332848d08ce17cc6bc85c10b8639d2435c7bf0f7a1ecc38f840d080e19ec0bf8bcd0f8235fc482813110ae19d42008d710836046c61e81e103ca024c087886a920b2bcc2268aff1209194e3df87bd0ca52bce3df87c1080e1f0c35c86b10d0e1a6439d8177167129062c38b6c910b14042cd8884920b1efc3de867b0cda1604329c65316da34da457c57b02b121ae00784070802089c18e8b7690bb113c20b485784360d542cf816d17461d5241fc90d10572314415482d8d2e10f2412c44f00d116462c88c39184a06245f645918b22322c0c28d4c90231a5c34847fd82221c6c8f947f99cd23bbc1ba8ec08fcb062473f47e18f7e1ef407447dd8f7e1ef433a866d0bee17cc35e871d0efd1f6e939870a8f03113c0334591830e060c650456d8d2e113421c454d8d7e48ba1e0c7bd07823032218cebb1cc23a741f1c37505290f063df87bd1a22342c5998cf482a7061c73f405b889a106201cc7c30f7a19d4206840100b600e40f28c3a81d31af43c0403980b61ef43e1867f081a102c203840107f200e409880e9021a4a1c5798bc902a629040408d8b02ca36f20a9c7bd0f821f0c6bd840b07f210042038039026203a49438bc90cfe103402d810d15e61efc6be815307821c8c3928d6f1a3610446a88b5b0086362c03f883f19b50f063de87c10f8635ec20583f90802101c01c813101d24a1c5e483550b3e1efc6be87b315c5054e33f805b0f7a1f043e18d7b08160fe42008407007204c407492871792167c206810d15e61efc6be83a10c2208643d9867b0cda1c7c57f878f120a1f6c45e85831ae615a42b68dd91b5603bc33240e98f7e1ef43e18d7d0f8235ec3d983e31792167c1aa80e90e3e2b8a074c7bf0f7a1f0c6be8611074200cc0748d6f02a60f8c5e487c11af6167c1aa83c10232217468d43c1843210c20a9c03902621f0c3de867b0cda103420383f90302083c651818502a635da074c0e9007204c43df87bd0f8635f41d086110f8235ec3d9867b0cea19b4206840707f21c8c2cb854d0302083c65181851aee17dc2f9875f0a3a) (ReplayFast.packedGroup 6 0x1f0c3df8e0908e711cc3684b5d8cfe19b4233869524512cf633f866d166613aa579caf3167a01d476f40399ce23c441ba86750cda17dc3d08038968b33b43b08cf280731ef401c83c10dc2350a59ecaf30d0a24147088e0900ee37b420680350cea100403881e30d0e1a143e187bf0f7a0fe436884770efa385c1c38b3c95e71a143e187bf0da62d14037920f168a01b40378ded0d2a119c06a86750cda10041fc83870bee385c57983750b9a34fa5a2c6950532035434386850f861efc3de86d1090e2d145ae877f0efa0db42db885f90be0a525aec40b0d2a0fe45ae869905b12d7633a807308020fe41c3840d03c61f0c3df86850da2121c34a829916f2224c45c884d16b92e1e00b808696f3119c33a866d0bee11b42358b6d02a7054c5bbc6e30dc200e20a9c7c307821b746778c0b0ece054a5b6ce790b9a3c625aec0d50ff20a525adce7906ea3c625a2ce11168a11ac5a3c4b90d2e38125a2c0d5112622e44268293167f49b434c8df495a72b4c57580b115612cf63d0859095e71ef420583f91c2237b470b84b90b9a381434f82df0f4200e43708d0a911f1f0c3de8c97192a1b7c63240d58d0e1a143e187c10f7e19fc3368af30da2126c2438ec90d2a3b4406a8df900f213ac25e846b111e238c4528b391daa2cf47698aff0e723b342a281f0967b1e843e087bd006e1c846b54b398d0e1a143df87bd0efe06c43be40d58f861efc34286d109363b2434a8ed115e6102c20084871b961a1c3de867f0cda101c1fc80731cc62ce474e869f1d8a139425c846b1122233440f8b3d01aa1df41b685b7247238a259ece631d921ef433a866d1daa17dc2e687a11ac92ce633a8401081a2bcc03981e31cc61f0c3df86850da2126c76486951da219b420583f90492483c16c8ed5070e17dc2e687a100e61ef401c83c10b221b840668d6495e7102c203840107f201c40368b3305ba1a645794b37895a1b42599c6850cfe19b4482869b09cd2bce579929c95eb1a7c16c4af39da21ef433f866d00e201b40378ec909d637e4936920f097a340c3d08ed4948307a43fbc0b9000248743fb49058f861ef420583f90dfe1be434e82d691f30c0c08448cf88d6482c46748ef8c821ec2442c6470afd206667392151a09205628c830b0215200628392e08fff143c30a86828e131eec38447e18a2e04223eec7370c3a1e720f2c22103c91ece1d0878c8d4f2e0c407465b829e0d6c06046558b46191428486828ca71aec38145c18d521aac033452f89f61242280c02501b110be3328b8b03f50c6610c8393030e074a18ac21d0102183c0eb425584320e7403f81d683c31edc304872b0f1d05f6189908881d701c423f40c18b4e05ea01bc03701521efc3de80390f861f043d9840d0cfe19ec33a840b080e1004075806d00e6078c61e821902fa043457a82f70a0a2cb446e88c50ffe03d40bb80811aba03040bf8bcd0086046c6a984111ae105f623086b90d620a1c342923e818300dc075806d1b7a030471e87bf0f7a19d40398401081a078c61e87c11afe19fc33d840b080e04340bf8d9315ea2f340208043010201fc6608d531aba337420892c102f903ae3df87bd14ea03ac0078407006e009401383f9068207820f9c319049d07863de87bf006e00940688d3716da19ec336858681d7078406087bf0f7a1f046bf8407080238f40758d710e520c8468e41e1800a1efc3de840d0cf619d4203840103c211840bf8bcd01d635c408d8c3d0a020792075c0c10cf619d407541e1818219ec33a841901d7157429781110ca503563ee87e0806f00dc22680d481a3113406840d5806e03463e187c10d2e1ac201bc7bf0f7a103433f867b0cea102c203840101a2042c57a803702fe07945e68c3d01aa046c18a8d7103c21044577865b01d507863de87bf0cfe102c20680d102162bd43e187c115de07ca06acdbd1b26039c6f24037806e1efc3de8a75081a19b41fc80d5194a084c488821081ab1efc3de80d500f619fc205840d01a2042c57a87c11afe00e433d866d080e05fc5e681e11aa617040208cc1085e379471880ab015a09546888d6d1c76139c379923c8b8303443de87bf0cfe102c206810b15ea035433d80390f8235fc03d840702fe2f340f08d530f86363c6d28d93015602b412a842f1a2235b46d786f50d6507862cf850505ee087402180f7088e200443a888881ab00dc3df87bd14ea03545a3800e81ab1efc3de80d51aa619fc205840d01a2042c57a803701821efc3de8a75081a19ec33a866d080e10040bf81e1179a2444089819d008615742c08d791b5635c428f8d7481ab00dc068867b0cfe14043de87bf081610340858af514ea19d4336840708020fe40bf8d931bca38c40f08bcd008209544888cc11c76084c70c86a701aa329409993131a6d140606087bf0f7a29d4206867b0cea101c200817f03c22f34037800f02264a3c1908d71023e3472246c113102510be06087bf0f7a101c2008c3d023604646b88d1d08220c9c11e80a6862b03043df87bd081a19d4203840103ca0c9c61e81191a39034623080d084ab1efc3de867f0cda1b6c26084ed1ad903463de87bf01a22f343e087c30d7209fc02e8af503e7494c075c67f0cda102c1fc80ea81a3034409887bf0f7a1f046bf8d530b3600e4280803304360d540b7881910ea2224223417d9a3a))) (q (ReplayFast.packedGroup 6 0xae216fc7430e9234aa06ac2df0d0e1a14198403581aa1a545d7866d0cfe02a4276840b07f20b5c16f80350d0a101c3fc8bc5175a23f23fcc40107f20e0c06a8695175e19b433f80a909da102c16b87c10f7a1fe46758cf119ea1d1406a8baf177e094441b88fb10922d6c78184c11e312d6e5e4840107f20e1c5e38b5b06ea13047364bc99d8a13047684bc7975e102c1fc80a905ae1f0c3de8cef19ea1b7414b8ed08f971f2c00048fd867623f25e2c5eb09092f0674786931dfd23f667187c10f7a340c3a28cfe91cb233447242df8d2e1a6416f481991fa358216fc0d5015219ec336840b080e0fe42bf833b0d2a0b7c5d78818977f3aac2608eb4975b2ec45d68efa975f2ebc15e82c71da12ebe5d78e9c977b10a45ddd1f510912ec625e84c11de92eb625d8f0a9757044c2f84ba788521b94465887a974b49541284b45968a10a2465c8e311952e8e3908efe9723171c5c5d21f08dd2de62e4924c96db173423741b1804a06c25a2c87b167b1e8447188cb0dd12cce24d848095eb12c45a34adb8fa620f2482c2a10529035634c80d491fb349c3a28d5e88ef000414b884b0f9511ce2b38b4681ab03546ff86970d0a1ef434387bf0efe1df434a8ee5006a102c1fc82d90f8619fc336840708020cec1c085ef09ca232423982b91a522cca239c4771d49035606a8b3c81e31da447e852881ab1a5406a80350d121a1420583f901e21a7c16c8dff09ae00a424280e324d6003a078c69901e106c608781fd02c103c606a869515b610041fc838308160b642398ee5080e0cec482867b0cda1e8440c80f1036111ce70b8af50cf619b420383f9067620642bf85eb08e52cfe2b78b4695b71a6456d484f909e1da4433890095b7102c1fc869505b210041c380d50ff23bbc59f8adb16892d1e2148879800221e447d87c6968b1a143e187bf0f7a33d46798761246a33b259fc3f9080e0cec3de8b45167e3ad43d08b771a852d163e087bd19ea33c43a28ce0967f0afc7724b3991f64b5a23bc3331c9d035606a84771bf21a5434c80350d2e2ce259ec40b07f2101c20092a09673102c1fc82d9080e100494e8ed11d9219fc33d866d1d8a139425c88c91c96161c1a083330ade349a23bc0d508ee382434c86951e163abc15f840b07f20b6401a8697166719fc33d866d080e0fe427288c90b0e0d0440c4aff8f7e1ef46818d010ec61d849314af59e320afc75d44778d3211da579c7a10dd12b76344800e90331f043de881888ef035434a8477006a1f043de867f0cf619b4205840707f20b6434b84e51192161c1a08adb1033206456e87450e86339256ec7bd0f82206415c87471a0d2b6e7728905857e3a92464c02503fa038a447c8fb11911f9692f825088ef102c1fc8e17167a384416e87a1167e1ef45a38d0288e700d4343867b0cda044c2a181bd03fa161a206c55f085100de3b38765006d0f060fe834081ab19d4336840b08020fe41c385f701aa0f0476a8ec91cc6173434a8ed108e61a7c20644739da23b243df87bd0cfe19b476284e5097210c60668d650ec6358a1e0c6750cda17dc20083f9070e1a541e08f111e16102c1fc843087830f0434a86750cda17dc20083f9070e1ef420584730d320b646768cf50f422db2239c40107f20e1c2058b5b08631a64206c2d90f4206c21e0c69508020fe41c386850f861efc20586d10da6121c98082990526213445c889308d62de457a880881ab19d433685f708020fe41c380d51daa3b2473185cd0d2a3b445bb83c102a634fa1e0c67f0cda48a20a9cb770f7a359c3b18d6481ab0ad420083f9070e1a143e187bf0d2a035436886d3090e4c0414c8b79112622e4426829516b60afc34c843081ab19d433685f71e2239c47858375057e2ddc7578af3019b1efc3de8d3f1a861d846a04035806a2ce4907403581aa2e44482803500ee3c2c06682c31e2202a459e840b081a19fc037810907f20b743de866d02a61e846818add036202b40e78c6c83631ef401b8d0b0eca33d20a9c0771e2202a4205840d0cfe01bc08487c30f7e19d433681b10be206ac57f8f0f02a601e4680876319d5054e3e087bd006e1c8468740358d0a1f0c3df80350da501e636e8adb015a31a201cccc90dba331a01ac0cd01521a143e187bf006a11cc59e403588ee10041fc8387081a033405480350816241416e80d50f7e19d401c807103c601e41e08b3302a6223c6808cfd0fca33aa599c7bf1e322d6c5a2415387821f0c0a986dd1a1101e648280cd1716035201cc40107f20e1c20580cd0152241416e8b9101aa3c2c03c8091007111de34287c30f7e19d433685f708ee1b42482c0cd01521a143e187bf166611cc4824b918d0a1f0c3df86d3019a02a42338b3301aa1a143e187bf05321b442438ba3172211aa5d1c0cd0152119c59984bd09761a5c77d4b91912622e4426829317170b0c15e86991d692d7620580a907f20b7423386750cda10041c385f716ba2e2c6758d3f05862db25c5c4670cea19b42fb840d015200d425e8b6d190602c46764b5d88ce19d433685f7081a02a401a87bf0f7a2d6c16184bd111e340c6808cfd0fcb1d8c3f240cd971601cc90780cc95e719fc336869d0d3e1392066cb8b00ea01b433a840100e62bcc5ae8e71081a078c06687bd0cda0fe41c385f71e22164434a87a11e152e2e5798b5d0d0a) (q (ReplayFast.packedGroup 6 0x388635f84809c3b1bdc3d84e1b8c2617da70cc075001d385601782649c230b6c16e802f05f6098a704c3db042137fe2d485a1086937e638e85ed0226150243cc879084937d621f86b49bdb0f546f4c35b067537960088d6e9bbf038c06d8dd985fa04326e1c4b908d536fe13c8d5f04c609141ab8dbd87aa0cf26d8c64b09c91fce3f988949b5f229c9654daba4ca0a526cbc1c101121fbc3e54d93822243326c7c3d10701362e360924e9aff17b40898d0c9afb089c3484d7b8666401264ac29919290636218881f031935e62f687849aef083c0714d7587560be42074d738d3610e26b8c6c105a64a7a6b7d265052535b62bf81589ad715bc6ad4d6986c2359e2d6817a9acb239441d44b7896e11aa6afc6991abd3106620875491ff2ce446284871146105c8fa88fe9ac715a419981409ac315942134d5f84f209823e8c7d10f4535762b48d5b8666318218dc6fd06160372142c285063609126acc51311f1355e14384570d69355619d81569aa7121c20d4ceb99d622526a8c43f0831353e3ec88d09a871a5c21c4d41805e00a48124d3f89720cc269bc57b04b210ec2848d369a7b0ad414b4d378876343422985d49a6b1c742a0853f0ae21752699c7830efe0f644774d2f86ba1d72696c4cd19c923ee25d88fa9a5723fc20c434394120cfe1a183f3067d23ee47d84249a53062405c4d278aae1062692c44d082d348e2db855f1a19347608c81709a371ad43588d1986ce1d7268ac28b0eb917562ea85df0d05344600686909a1f155c20d4d0d8e3a150a685c69904fa0cd41314d09802610c2683c4b908d622348fa91ea9a0b10fc2094d03a516149a67ec6c11b7533de2a28cf099eb09ec13041db836a08840ed868299e7151c2924cf18ac21492677c02f199133b6230841899d71f641494ce786aa21ca672c44908713376226841299b730ec44a4ccd85860a4a664c6972485108625c8420998f00543e94cc1866609425adcb5b08d932f641a83ee997312c40f380e2996f0af41284cb5a3e20a4a332c8a10cc932ce20c84170b42186c3414caf8b4a1d72656c33b19570d6c0ac4ca5887e328e2a284189943005c3e94c97857a0a4a5dfc5c9177d32561338242991709dc1204c7d897648142354c6d882e106c21f8545084e31a6923852498c305940098c43827e49bc2184c3d8fae22542354c3b80261f5a61cc35906790dfe1be837e985f1c6436087850f061e9c3c9840e84eb0c6c13a824486ff0dfc2074c258ed61a4260bc62518270ed40f244ab8956106a606c0130fa5302e0738086980b172421c843b0962157c237928b11892fee03981fd1192036c165810c9673172494688c495c70ad41494adf84ce01a2489c0e700221f2c3f78086920f01cc08791fc91f711ac478c43f090e105a471cb390f8d236e1138dba919b113c01180648e971e7c3a548c58b9214a2460c4bb085122fe02f810a8f9308643e440798dc601e245ec7b715c5206e302881a91731d7c56f460b8c164b6245bc2192505215e3dc88568a5f181c29747b38f6e1eca1f4c7b907d121d61ac93128eab1ee43aa41d5843207520e9c21903a5075e10c81d68f471ed43d147898f6e1e2207bc21d01ed03ce10e80f28e0f1eec383470b8f761c2a0b8c21b02e105b610d816c82df086c0b7478b8f6e1e2a3c7c7b70f1d1e1e3db87868f1b1edc3c6485990ea2162443c8c5116d219e4628886906b231441a47d790ce1f5a406c86710191fce43387f2904322e441047f191721fc23f5c8b90fd5228646d88a09133236c44c485b91b6216a42ac8db10a9220e4788882916b241c45a4897920e225a459c9131165207e466881e900f233440347ef91c61fba3f4c8fb0fd119964608664917722fc3324871917a1992437c8bb0cc90fbe43883ee8f8b21bc1f740018f8a00023ebc7d700011f1e3e3800083ef085c0fb41f9842e07e20fac21703e903d610e80f483f7085c0fd48018c7e2002477c7bd11dd1f763df87dc91f3089447c47e1844a1f82060c223018107861cd81e082ef08740bb43198c0a0c62596c7bb165909660168258839f087c0e7410d844a0432083c225020d042e112810a8213089408441df8442077a0eec22103b9078e11081e28427087c109420f843e083a5f9c7bb23c105fe111817e82f3088c0bc417b844605ea130c22904c1098e114826284cb08a4132425f8452097a3d8c7bd0f611d763e0875c8487089c1214241844e0902123c227048d083610f820c8423087c10847af8f7a1eba3d6c7bd0f591eae3de87aa8f3b1efc3ce4815844a205232dc2230cb5231e1d89300908723c4421487387de1994463887290d321a41f74bcd87de21d44394bcb83fa036a5e4c69b09c200a421e4bc780da03e40514bc5821e07f43f34bbf88da149c2439250975f03e406d4bad81f20362464c07311912d6e945852889df15942e3924a89d30b1c161916485c313bc33584e885b70b6c1fa82e095bf19d4336840107f217dc1c280cc91ff10fc21347218e423ada46cc5050cca230446d88d91659206638e869085730ae43e087bd1031224e3b488ff11251f3e29b869088631f3c00040cd819a00dc3df87bd0861054e01b815291fb039c05b4837806a495a3fcc5cb0a4d0cc62b7842881ab172c29440358d2e1a6406a803485bf31f40568ade85731f043de82df2426) (ReplayFast.packedGroup 6 0x18f42078ec98b46168420c4ec58836120c20b85a90c7e184c284840e8fff18f43ff4ec18d361bf275dc62303c93ade30f81e49d6b091c1af824285070a0c1224e45805e3912757c0270d3a0b541324eab84860eac1224ea584f2090a74ec02f08793a662e385289d2f141c2754e9380ba05fa747c64b0f5d38763258e1c9cff02ac0244e7d86ca055a70ac69f1c29013e0b2804e9cf318fc32285429ceb19043d64e718bd23432736c27f1c511ffe2d187fe9cd312f42374e63874e068c4294e618932112c2074e5787ae055432482129c9f0b8401783d70c9a0b8427582130d3e14240aa843a9c97193432787029c470c041d2838a95e317343b44ad984f21a6435b42df844a088c01082de8f87397c0e08e2285bf09dc031425d8ace492a12dc383036500ee1128af1043e2adc0588ad9176e04cc16f8165026210141fb834104a6096c12e87c3087a00ec02387d71102109c7174bb7844a087c1118bb7151202b45934e478da61b541d786210f39391634f8438901b0504214880d110138f600f89109c77168471ac645081d38862f484829c2f0f4432181ad041d381603680f9178e02846f2c3b110a5374e37c80c90df5050e2d081429b971b0434a8dba9b8f1844042883f83aa20fc3c64da5829605ea6d0c2f10e1136763238d7587b21eb269bc49b1c412b1e2d9836902fd2a6e54d8081010a2b1a54dcbfd01062a6a69ac5a30b620572680c5b302f5057e22e86b682b7056c002815e99ff1a243594ceb895a105a66bc6950e1a1ac439986d299771c3434a8cb307ba1be2659c6950e1a1bf262dc6150c361502629c0a501420c0c0854c2f8e1a1b5201ac0351ae9308e01a8d3697f700d46174bd7806a32ca0edc03503b52f2e01a8d348bab00d42ea437f806a0dfa3ffc0350ffd195601a865496fb00d471a4b5f806a2df2341c03516bd103e01a8682871700d4207438986ea4182192c38907e20e2a191c32507f60c8a5e0c7490dd12ec62db84b109091ef63de8c9e974706146114b9d893a2d325c7c3cb0f452dde684926f02752d765f1813316152c065eb813516012d3e08985ed03692d2e5e88c5b030e314a59bc52b0be52bbe05680ab16852b06346868f0efa06b43bf48b981f2019241bc375052d205e384886b01e907ce2b7833303e51f0e6258cbb015a2b023e0c43f08491efe0398bca8f7b352c0c18c368f0317341ba92628cff00bc131467b83ce0ad4071466d805609822a6c7a101e1102e00e820a880f0084007440180ee17ac24143f9887e0ae625d9280847b00bc21d40d183ca06ca01cc2e9007103360118780807307e407a8b89106500de13b8242806b00dc15a80350f861f043df840b08020fe406886b108c200e436986d1053212b41598aef05b21ef425880cd1d8a36946f28dd2819b102c203840107f220dc94e8dc71bca367201cc23d0a9a00dc20583f90d760b6457780cd006e102c06883f90d760b64577823d05722f0425c80391d2d0ae63e080350f861acc01b840b01a20fe435d82d904a6205c2a6867f0cda139416e8b370d62118415c80270cfe19ec33685870afe04448fb8bfb1171205e01b840b07f21aec16c8aef0d7a08f478d86931d3108f63e180350f821ac43598b4b102e08f45a747bd806a1f0c3de87de96b71aec3484b4399d611aa40bc7c10f7e205c5a14b4b8f861efc36c8411171d2c7e0f480b8909f213c14b4aff867a098a43bc2c704992026011843a8fd7279436e89de8e4305441074675914e21c225fd211109900de068803684af11c42f840cda44e3a4a01bc037097e3b92026c5c716b500e63498f16806f1f0c01a87c10d6210fc2a6867f097e19b427287bf0816100471d80cd006e2bbc15986d90072121c026815389724a02026cec51d1e0a846e940378f8600d43e086b10a9a03342308e3b0d66099c21f867f097e19b4272803704ae19d402682bf084a36846e5888100221f5a026c7c30f7e102c203840107f24a746e38d9d0022109443b887b08f6212c915804d08d611bc24380830b6e1b4414a86bd02a63aea33ac257097e1f0c01a87c10d6210fc35982671c7603342a68461006e335c33f866d09ca1efc205840708020fe46808cff106e4a7457f8ebb0d7a36ec3904257897e1f0c01a87c10d6210fc35982671c7603342a68461006e335c33f866d09ca1efc5ce82571a0233fc35e8dbb174500de3e187bf16ee12e47628eab1b4a374c008824d107a20e43f5920b1096013414982970532020c369846d0d7a00dc40442579d8a2e7457f8f02819b1f043e180350d661ac406684610f861efc2058407163e0a32066ce3b0f821f0c01a86b30cfe12fc336854d09ca1efc2058b4b15de12b4368841b0d7a38f408580cd1d8a38147818bb105862bfa066c67f0cda139433d84b9019a19d412b802b0b0e0ae233ac229006a099433a8812819b19b420083f91c360e1c0668ed516ba385a33ac675080e10041fc80090142214c087833c9c7b12b411480350cf619d433683f9004e01b48fb826501c605445a7820f1686082c2ae4e3b8a9a3b7a5ddcbbb052500e63e187bd0071336600887d2966f1f0c3df868d166e335e3e187bf08161004113868d247d332e35e88da8073335c01c8cca99af2ddc3e187bd19ae1b7c66c4e318d7e38b603884a1090138a60108260897f00d43e187bd097d))))) (q (q (q (ReplayFast.packedGroup 6 0x72610f8225155a4c2c954871f259e08843aa88f316822cb464286c90d96029c63f8b4b010637820e3d2cf25ba03bc61083550b3e4c2c38f88bc81df4c2c95492cf043e08840e381c925ba0c5c0c292f30b2203bc96b854b1902046c71f454b843e1cd463881191c7d03be10f8221259e4aa40e48317030a4bcc2c8862f0f6a0894556860525ba1c7c10a87310e663204638859902360d340774317a59e072496e92a90e3e089410f821504422a645ec92f30c6216443da83170e621ccc60d8c0f0bfe16641a6811f01df38fc2e685cb1c66152c35f92e1116222b46dc885110e203bc0b84317843e08845ec83cb0c62089454c92dd04462e8c96b86030f0e240c48592eb16821e8c36d8b2d183e1aac3548db317e10726954871f259e089410f82210446061c0c48a9115ee4bcc2c887670c5e0efc0e48beb072a1e24481890b25d62d043d186db165a2f9c35586a91b662f3a0e4c21f0446088457b87310e662f845ea811f1c7d071e98592a9259e19bc112821f04420fdc0e392db03922ba43dd87ad0b220efc63c8aa105ee2cb418b88df11aa229c6198395071e2fd461b4c798f764b3c96d871f044a087c10a818307262ae417b8b2d11be23545e688a7069a31e439987bd193e1e3a619c71f042a08843c48bcd186e0d345fac73318210c5e10f8221259e4aa4979859117ca0ef496d871f042a0dbc96c87310e6630c4608834d023e4b2c96f83168393071c98592a903912ba610f82211866060c64d41c9843e0884967866f07ee1eb42c892db044a088c38686ab0d5201ac0e48d490082011c57441c9843e08845fa81831899071e98592a9259e087c11092f30b22071c98c8d46838f087c6418221259e4c2c95492f30b2218ec3da8d1f044a2b941118b9b183a085417b8505165a237446f87fb038e32c43578d390086167407b81c91185071e020835101ee071c5e65319844a2b941118b9b0e1a1aac3548cb11b6701ac0208d499b661e846d64c35a59e30d46a447bda59e087c11087bca62f1eb42c8530ba6163b9a988c5650b92162a987c4b916f14c2e202867d0eba0ffc190930aa61b04bc4018000a6174b3c10f822126164c340c3818917aa1c9c5f4530d843e088461a872718f2060c6084c35843e088461a530ba59e4c2c6a487271a2d4c2e10f822118421c9c6388185181d4c260388482a60719f433b855c984b1af461253018d7a1c349278b7f0ed61b4297fc243082e4bf635686d49cf71a4c73d52fb8f5a2dfe35d870d16fd4bd626d9286a5e719bc1fb87aca5e3089410f800b000e036a977c40907ee0b5c34e82dca5db0bdc38452e98d76493a673c59f19cd4b963d08750a5c71afc970c0710942120a967c21f044206dc7324c9d850e018a634c28704852e3e634842883df12f41618b4283db00a406c41eb914e1e320e2c63b171d05b60f5850505ee21cc1f781c503921fec5cf817703d205b20f5c2f703de07b40f583ef0ff62e7c64e4d1f943e087c641822107960f0c2c88d1f0cfa19bc1fb92cf1a5d321e38f87549843087c1108c87030a30825d1c21f04422e8a96ec21f0442088c5818185163932760bb81c102d930d661a81831939327e0c18611193d4b6e10f822104462ca40c18b0c869304cc1a48cbd03f54b6610f82210ece1d8c3de52d7843e08843b08ba397463222602c44d180949fe24e8e2d0906417c5be8416884312e420c841b087e121c93f84209bcb18646f24bdb8432087410b8a9100be2f6a96ac5ad02fd4b4e16186e498271874609449180321242968c61903c54b3e3d68dcb0f614b26034810aa58715642ad840ea58315243ff8d72a57f10ec284843ca5730eac18e52b387660be415952ab8906141c24252a98d7a1c643c887829013113c40452a7897a2e2a950c64f0f593b3630a84190a1e3b3294fc68b0a854a5624e847e9c77141c38e8c5b0e3a343471d8540a51b153c20c52878d861212941cd37250318fc241527b8052036a93cc697089a1ad2939c27904c549b6202821f07ee088c0168d54a4d7089410f840907ee037c06d802705b1497610f8223164604dc6495257804a036a929c67d0cee15742095251844a087c01484d701b5492e21f8064915f087c1118111115d208e0e981f71706208a922c63b079607e291fc3a10f1548f6112822304ce01040358d88a46b1fa43e34ee58a1a3b92917c35f06ae098a59bc2af048d0386309863d166d037e06f800301c148a60d992278c320792912c457004610e2911c6b30d6a16bc1b1872d0eb9487675683331ca5486e25d8b46a42b0d5c122521380d2018c2d18517081d484617b85050e1116261ed864f0dde1ec22c2c5890cd21612303c4ff0c0e22ea907c64f0425481600f8160a403127420b51fd8b52168421d51f18cce19cc27551e3855a0aa41c551e187b2191c3d847dd875e1f7282fc07509ae12027dbc43d0dfa1bfc3608d9c9f5f229c4204f1b8f221dfa78cc6c309b6120219bc02b066e099278bc5670a493c460b281289e1f09dc01086991abe091401b8f0b84c60f541ab80349e0721ec2124eef9dde3bfe77f84bd098246b277fd1b9097646c277dc3df0c9e084277ac725219d3bbe81f9039097240ea774c27906c60912772c2fd0192042276fc2ff0da53b5632087770f593b4e2d78ed18b56106270ec3dd1c3935d63258d749d9b) (ReplayFast.packedGroup 6 0x151c29352b5a19e04448e052a1a19204448db529589762e2a946d0c9021e4452928d251022604448545283a11a044482952078976481a93fc8951b854946865810f222d1036258840ca48f3f140898fe2a47f188c0ef522586264c32911d0cf021e446a7dbcfb70f1948566e392471e2d483e1838774a3e7018c3f08068910f221c4864fb7920622cc2e84a4189820b1c5204f0f8bde121276ac84d192d3b163cf86e89d3b414c08790608a53220445585289cfb446408790cc9cc3099c0314d939b2646fa71fc5a702f138d607c80051c6938ee2e48c209c6b22e43bdc77b00cd38866d280629c370afc6b74de187b6083a291c5c90fae22ac2914dc78ace109a6d9c5650851369695a817b0b62019a6b8c09f0146188c42944af895e103a6abc63f1c35352e2bd843a904b00144124d478442089404f4d3b87460c7a477c8ef0efd2bfe1fa840304f62bfa69cc46300cd34be1e6838a9873099461c82609a5b0e9c4294d17890a4aac71a4d1380560cd473e826298df00841314b739a2631bc09a8b7296f7345c63b813316f5347e1ad817a9a2f04e409b8b189a170f6c1094d0185fa042a65dccbb2081339e2b884530479335e1ee87ae99a31eb437c42b185620aac1c54cbb86263fea659c5c908d932c613f8068993f135424292c10901326e1ba91e899230afc8194c85805a114c2ba843a9907184c30d84829763190437c449780e2132424b84808a5310a45d8852898f317a45748e3b090930de2e49220986b00b421d4c338bea03b2618c7ff090930b617f82d6984706fc14c80a4984315842934c1f8436339a1a4c21b0691072610e81c8983b1a1c9114c1b8d76335a60cc6971845076e03781da87270ee41c94c1180e249fa607c69b1f6d302e2248e6098073b142404bfb81da2fea317c6950c5d1836283860c8b8b0bdc2e2436f85d60dba0e5c3a503952fd61ac921497e3126c9414beb8022302a5f4c39f1b8d2f96308923e97c311749464bd5822247ca5d1c07125292e6e35d8cb296cf0d6c6d241438c7a050a5a5c6bb19752ba63628e2095cb1a746b84aa18d2e355a54cc69b1a5923ce01188248f6718443d9487587aa21d2457c02d115d236603a9250917b1a7c74e48b18d2e4892456c3df254121b61ef920e847b1a7c11e485585be3c3a428c5a51a5d1f6e1b48d008f8b0f4c76a47bd8056342a3c4c00f00ca043c3bdc36502f51dd628681088e6f08a495d462f8e1a1aca306c509082d181e26082c70fc917ee1fa85f988060ce22e2c50501e621ac97645bf8bf6199c2fc45998ade109a2c8c6170f39152e17c82d689ff0abc1214393871e0d1c3e2436f8dc21c221a9c2fb07aa094c16b431788060ff418e42a58d0a124c20b85090901072e3bd8382838f19bc1fb86950f61070e076866f07ee1dd43d6416d886605ba077c6110f1d03b69678225043e0854110822326161c7c95480ef01da30d43dc81c7054a320c5cd8ae525e6167c2c8863b02da0e741cc81cb03860e846688d171a961cdc3678d451a760d4c303416d81da087c1528c8304424b3c98592a925e616441e580ef186a088c5cd83550b3e089457287b90e3e08540b68cd105de21b20b6c0ed054a0854967821f1906089457281c704462e6c0778c350f720d54110930b25524bcc2c883cb0b3e05b46a3863b0e3e1b2c36687bd1a7618443c784ff0ce90a960e380ef01da30d4985871f259e4b6c2cf8355054a22f43de42a5a59e03b410a80ef186a071c1c992db06aa089410f81831572088498592a925e616441df831715d21ee436486cb19222d2c053808105de37843e2837510aa0a9218bc7b903930bdc28287da838f03bc0768c350f724c2c954871f259e089410f82150442088c60e8aa1161a2f942cf835525e6164431d81c707220e541c78c03186e30443678737185a30c46208606838f072410f822101da2f94967930b25524bcc2c8863b183a0ef40778c3504462c341aa859f044a2a843dc871f042a0c5c17782f7038e300c57487bd0d9a1e2461688a709fe183443843178f72085443641c9843e0884967930b255203b49798591183a2f941de80ef186a088c58683550b3e1ee438f821506de4b6443681c7844208945508c1d259e0bbc17b8c030d962ba2076d30b25524b3c337821f04420fdc07681c70ece4c5a0e3d2cf01da061c10f82230442062457b80ef17d20d542cf87b9044a2a4498592a90e3e19bc10a83f7038e2f7427f86010eaa23cc47a8b4111862cb43178be70b221c343d741c7843e088c1108af717d20d542cf871f0eaa0884112821f152223b447988a716820c5c5f586c9165a2f9a076c0ef26161c7c967822504424b74610859f06aa071c54c80ed039230643aa88ed11e6229c5a08b2d183e1b245d183178c061e1a0e4c21f04422f64318822515324b741aa859f0f72085427f860116cd03b610f8221038e2f64318822515324b3c96e80ef18420d542cf87b926161c7c10a85bf01da306427f8b6681db4b3c2df821f0442071c5ec8631044a2a6496e80ef1842167c3dc930b0e3e08540e488ed11ea229c4618505183e1b243668ba301da1e3a0e4d2cf25ba03bc61083550b3e321c98541c7a59e4b740778c2106aa167c3dc8225043e08540c28605155a071c5d181c90b9a171418b8c7f0d922364642431789fe02044388897091d)) (q (ReplayFast.packedGroup 6 0x24c32d81dd03be2adc1f883fd074e0ed41d6861f0c322ab455d8aa9156a4f6c55c828f0e56147c3b28aa71e2a3c4c5fd82dc8127087410b8b311562024c3118091154a2cac1ad8ebd1ae234b41f883fd155a0a3c553835305ae00849ee93849663087410b8b3127a22ab2598c09116563af410b821d154a0a3c553835315460d6c59883ad155209049f84b31890e08549dc93ef10a50246595835b043a085c1d88b31123e077404888530ce205ec00f93de9657086c10e821714f22cac598c3b1012e4f0c33981e29657087410b821b14f23af433183ed07d60f9432b821500662c549e88b1d051e2c5c1a983d505fa0b7416b8b130db609249f9838b075a2c64116826f1086322c72d891711ae0dd43d18da116621bbc59553f3842e086c58a8357006e2c649f8c22d1d0d3a061d383809bdf08b46f782bd1d014f0e04b88f8854f3af410d8217054e48be1478b1690b302649e142a79d7a216410e8217043629e417e8ee500f60a9a42cc21d042e086c53c850d07e20ff41d883a7076a042458a8b1d01320a3c58b82dd0de21b62153c66307da0f9c10d8215042e0d4c1ea82dd05ae1bc437a8b1307161b6c010922f16562c646d0822d11be216415353ef8c4a1b629f6c66703bd4f9e07c93e6a7d70f5c0cc864311d6083a9f4c06306b24f3a9f3c3d72562007c4754c41988224229f2c62503c90a0e1ab8282a7c70f5c19e53c18a324f029f0c35b0832017c03080591b4a4f7e0a2800ea7bb05146d253db8cb60d6c0ef86710c3205ec0a2853ca7b308b487653d7875a0c72402c7ef10094f3e1d8838b06024f3a9eac4a3082d4f4e0cb93d1874e4a5a9e7c30300c5371e78b8ca51b8d4f361d8809103b94b1e10d8217258e2c629e5c3ad03c94cb61d68eb6a30f0f1c0fc517f802e1f1a697c3571a5d457615f824c96f71e4435e92a90efe190430985f285a70b4c19b4b7396f62dca8acc6130c82103a13dc2cd04f6097a876d15921ea43bc2e390eca2b345742e685cb22b143f687e918721fe17348bf50fda65a172c2e390fca65b4cb488253af99064eba9e4c61508e217da431cb4110c54f1e2588d368b0b16142c185a308714f1630f8852a787188c0f153c1861604229dfc71b000a4e4429f53bd8e3615029ddd1f50b314ee61ea82ff071504b60b2801302594ede016857502fe055a9dac70d27671b5436883b30c3a1e729d8c71b0aae14fa9d7c5a11a2d4eb630985a10c7a103a9d0d3a10e714e469c88418a757142c35853a98e6210629d3c5110a1e2dc20bac17302ea4e9635b93a38d620c2443053a1875e0c729cfc3d706754e7695581d109094e6e1ab835d0e754e66192838307a206d29cbc22922c54e563ff84990caa12129c9c6470f094e4620d87ff0a814e3e254841aa71b18fc207538b8c8a13aa9c4c9eb13de107c4f94d1b8d12346a9c3c2bd058646129c2c229080d4e0e15e82c7232123f62b188fc8d4f1a9c0fc434987860d2257fc69915fd07263dd81c8983300b460c41478d2e051a027c013009d31e63628c78996300846584ecd9d9a106a1b7c4f706dd2fc635f8bf09173007445c52e180ee4b82787c0771e1d321634b8c84892f1b0c24b53818d2e202256ec02900ea2b72668cb4b19a14dfe2b4858aa6fb0d8418f537b8bca12129bcc7190d7a1cda9bbc3a507014dd63c8877c8257201c0954add95ba30c29b9c4d50a914dc613c84fea59f1afc967536f8d3208a49b6c6c51b7531be34c827f18dd4dae2588b9aa6d3089c9575367850e0912618c07509ae00a46184b9384522e4a967c075259d4b363c892cca6cb1c3435853638b92159490353618d26464a9a2c69926894d7e19082449beb47d48f684251bea09323b9c4850ee61be299ec71926794b8636292e09e1f1b14787527d866632da1bdd27d06f544ae86d810f22551d3e3a7843f0ea61ada9aed113021e431a12ec5c7097209722a6c5650a993c2e34c8f0a9b7f1a646df51cf8b9617248e7535b8b96473a9acc83d10ed4d5e3c886d0a6ab1af435f91bca6a7172423753518c8e1eaa9a7c7a1109d4d3615a88369beb099c6fa4cb3890e32ca9a5c35906754d261ef87b0a68f003467e4c0f8e1a303a9a2c00d26871af46dd534185321b5299fcadb24594cf63c8873ea6770ad45cd482582ca04fa22bc6ad0db1051e22b8809050e051c4124dbf800a36fa99cc5f301d9340e0f48190996717246818cb2a66f0b0c14b53358abe162a999c5c917154cc60c0811498670fdc33b83ff070a30ca997c5c7254d4cb62e491829c8f391c12348198d8220620a0c14108614cae194815a986310e4618843c828349bc0a05329858620da629c61f18a54c9e3628484a64b0b0c23b505fa16a043c87b4c3191b2135c618905ea6430afc1498c950499115e143845726422092991c5cd08d94c863ed86b6a63f135c4584f0b9abe09e41228f0b04854c76199824e806b48bc01a531b87a61ec2607c4e105aa303c7574c9f8d86327a98cc6c510314c5e1d881dca3d349948f446f787ba1bdc747530d87460c82257c3a703b9129e25384aea6170fec0bd52f395b621da976c4df099e103a3c4c78900cd2b8e14c8ae2a5c317bc2414ed58fa63b5296fc2c31add4b7640f8190a5b712c405c52d99152239a96bc3d505ad4b3e46c905f09ae391461888bca583453408890aaa577) (q (ReplayFast.packedGroup 6 0x54404e93e7270a251c96b819a833f3af4028809127a6022c04b80530436067c0c9809d001e2ee40ce419f82020f5c75e821b2562054419a92d7013a4f9c0cec94703370a3c4a4409d929e003a048c05300a20f5c75e821b042a08749f4806314fa0d4c53f828f27a62a0a029c05107ae008400f85f900a2007c1eb801d2562084c3348d1f03b2065c0c0864d0c86395c43680211d7a19741f286570436087496b920d06ae0d640298a8b150e2a0c5478a7f0ece1b8c14787a314fa245404e88b5150a11a42e840538046086c04b809900aa0904075819b00a62d8c5b28b6916d602445b0419b84362d645aa8b5716a62d44048c469083e3bc2029c21b051e2e5459d8b7517322e5c116819e80a33af410d8215043a085c048805114f2066c0ec809701f2040458a819d00424b5c58b828f163a34bc029821704362c6458a8b13048237ba0cec21b00a2085c10e8a79033602645908097162a03e40488943033a0cb45948b1d054e2c8c07581a188d23b6a0cdc217043601440cd8b15076211fa0cdc21d042e086c0288a791286024475e819b00a60cb458e84af245d066e14c8243042e086c028894301223af40cd81a1162a11fc1d383ad163a2c641478b17095e4fc458944af86a6241c43a447f83ca3aec30f841a83430ec4159419f883e3a2a0cdc21d042e086c0288a791d7a0fd4201830305fa2c5458b828f163a02440cf819b042e086c0288943065a4e145a4405786020aca028c057182e06840288057012211fc257835b042e16b430f817b03ca05141fe83b1191201cc28fc1092782144c36c44af8342017c20c448b86060aca23fc1a100be015c23f83ad095e4f2a23fc2990342017c02e805100ae196c1ad80911d7a085c01982410a3e0e9c23f8c7318ee31c41478c5d1dca31d421b848a8a3f068402f805703ca12be75d8c6288ff0a64120821708fe4fc4627447f874e0a64120821708fe4fc4622447f87e20a64120865d07da0fac1f3828f08fe1e344848843095e08b41378249067512be10b8c47187e312c77284371892122e20f8dcf05423a2a23fc2990482085c3b28e87045a260c0ce8c4c8343015c32d835b0122087410b8033156e122c23f8aa7095e0ff41d883a7076a0eb45568abb034216b40bd8217043a2aa455283d5123e19741f683eb07ce06744838ab906a60b5c3b28aa3049208b41378faf0f19068610b821d15522aec48f81810cba0f9c55a872b033a2ae43b2851f110e1e2a0cec1a1033a003a28fc65d0cae1d9428f85ce895f0f5410a81e51d764ee41c5862505f21b6223fc48b00ae024475e821d042e12bc3118aaf00c211fa311c1e50c3e3aec68244af87620e9c552828f155911fe10b821d0cb62adc48f835b030219741f38657065a36945568145051e11fc55281a107622ae40f2861f0c4a2ad455d851f0eca173c45989030f19122e1ad801f00b2033e0bd80938b5a106202bc35b01223af410a821d042e076404980cf0916008400f805900ae01443ed86b927722a9c1478aad079a0d02245c09106b6024c0678ebd043a085c245891f12220cb46d28aad10ea0a3c553448b81220d6c04980cf03b2085402f810101322d7c1c583d5042e3af4037835b082a2cc42d6817b028a38f44c6828f130d10562a28414819f087410b8aa5130a017c04c8e3d1ae1024e048835b043a085c04e8097123e38f40bd85b10b5a1052048c21d042e024400e8093019e122c25780f901b22a9415a82f9076231aa257c091003a024c067848b06b6085c0ee81df076219c44c28bfa8917033c10d821d042e29e458a8097262d033e0488299019e0eb442981dd0c462f1a067c0930122007410d821d042e033c07c891f14f211fc1ad81451ace4f82067c0cf03bd11fe10e82170915033e311861f0ce2033c1ad80930122007410e821702f6051423f848b923e003a23fc05f0829033e04980911d7a086c10e821714f22c6407e84af163a0a3c58b83d51dca033c0ef861f0c462c94590821704360ed459781e1121622640ef821704362c8c331865d0c322ca4234848a819f085c10d8b23043a29e410a885925a2078c1c58b2108fe2ca430f862506ba11a43a092c71e19024e0488ebd0436087410b806d1656024c53c80bd162e0a3c2578b1c812702440368093019d318e30f8414966332041478c66819f0244036821d042e033c91f8ab0819f085c10e809116563af403681dd074e2ab41478aa7019e2acc03a865b03be2adc30f8619156a4f6c55c851f08d23c12595c09100da087410b8b2b262e2a92595d3cd012201b410d8217162a024e02f923f082d0246595809300be0174028809106b63af410b8b3100f6022c080809916be318c63f83f110a619c40bd8145131a0a3c644c985001d26364c6800e98ff0d6c5af866307da085410b838b076a0eb4645828f18fe31146448da118e1322e1ad82171915318e0498b31013204040458b2b00be0144048835b042e31ac1d68c63191726146454d719ace1052631c09316622cac028808b0202318c635c35b042a085c429838b0ce20f540bd898727bd318e595809300ba2cc404c8101011601ec02f80510cc60fb410b83f1076a35c46318c3f18ba31ac6d0c22d25f135c61ad82d70452322e20a85ad17f74f7c0bd4b3183ba077c1fe86730211024e0488b2b06b63af410e8217154a) (ReplayFast.packedGroup 6 0x6bc5a78d6c8483007470c41eb8b5a05e20f1c61b0ab907763228582839f06740bd41ab8b561d720d4c07501c506962d5853e83431af4699419d8b4e16b429f419b860e04320cad023204e12e4810419386ea43a20a7c5a10c3a103a080c06f00e217da067c3f307e20c72065c3d702ba0832046c20f042200940ae408b803e055a02ac055223e4d6c8e5405580aa474c2e6912080ab17242e3912680a711a43008871116a1742028c05300a2052c1ad93e280a3015400e805306b6014410c821d042e2a444b1808b07aa02f400781450679022e10c8051042e014c10e8a9100ba2f3c02a80f900be258c5ed801d06b63af4331866107da0fac32b803317a6023444f80cb01162f7c05f800f028a033a065c96301520d6c22288890fc609c41398249057e08ac2628bdf017e003c0a2834107e20f342458bd9051e2f42046c0510066014c5ed88830cc61984223408b86b6107c5f1814f0181015602980511d7a198c1f68219043a085c0198055011a2a445ed805d27822f3c5f3808b17be1dd4772830317a62f44065884311ae1c2a065c3ed07d609c413982bd054236d2045c21d042e086454886630cc20fb41f5808b17da0f64065836f17e62f4c36d82fd05b9032e1ec835b11ba237c43387e3088a09c420f824917c6053c1a0408b8cc619841f686dd108e1c2202ac05300aa022c1eb814b0c9a084a045c21900a2085c029821d15220174080805f17b63af4019808b04924b5c5e982bd057e383405dc70d0d2a1ad2048c071001d022e10c8217179e198c33083ed07d609c44228867088d015602a8219042e0144029808b0cb62f8a02ac55f00aa014c0288219042e02345ed8bdf083e3b5a046c05301170f5c0a5809104250156029835b00a2008c21b88bd087e2f6c1eb814b0681014e0288ebd0436086410e821715ee29dc1eb80531cae2c2c045821310da4ac433586430c9a2c34584808d01762bec04d8b0701d611a472880551de222f419f4055843608644a0821d14ee107c2b38b051e0a015424640bb8436014410c821715ee014c1eb808b25623af472b8b0b10da084c335864d011a01bc10e8a7702022c243218b0d16220fb41f583e50cae02ec57e82d705ba09249c286db034a2c0c3b387a3122e210c1a9803304e22be205dc21b0432250410e8a77042e2bdc1478b03034a003c9c2802300aa2c1420f8e01057a3a9a046c21904362c24588821d14ee4f0408488f9161e0c1c17e8afb0dba1bfc6ed82a104863a52045c05100a6086410d821715ee395c58583d71282087453b801f02a2003c0458afb0606023408487750fc219ac2898b09086e2c141088b07083e01dc0d58ef108d22c32045c01f043608640288941042e2bdc0a88ebd00a6003c10e8a770116145c05d810907fa0bf457e828f160606a494b40bb8432086c10e805114ee007c4a0821715ee0544029800f07ae38f4047807104222c1c321864d161a0684584408b803e086c10c80511282085c57b81511d7a014c72b8b0b001e087453b8b0500d20c1c1a98afd051e2c0c0e7866b0c8619340848b0d161210dc0478071083e2c1c2348ef080a7086410d80511282087453b821715ee007405d88eb0432086c028821715ee0f5c19e82190436014410e8a77042e2bdc0628afd1d7a014c57d828f160602ec00e894107f64a5c0d2800e80a7086410d821d00a229dc07c805307f60a0a029c2190436014410b93e315ed014602883d700a6022c0a881930481022e045805300a20f5c75e821b042a032c1ab83ad07164f4c0ee830301fa078c0ca819d003e066a0f1c2110cce078a0eecebd00a24f4c1eb83ad042a0d5c1c5808b043608740ee93cf00c60bec19a41dd80422d22065c08b00a23af432e83ed07d60f9c10d821d00660cb420381dd049208a42fc83a7076a0f0412984af150229f4541833514f62a34065822d27d609bc54588410eca07aa257c3c10bf20e9c2574253878217e41d381dd080e0cb404580511d7a086c10e8253066a02ec23f43c18bf20e9c1fe832d080e022c029805107ae3af410d821d07820d4c19a81090cd611fc0ca82108783022c02991f283bb014c02883d70b9e147c31183c103b9188e28f8407065a022c0288ebd043608741d384af12360cd4065800e895f101c196808b00a212bc75e451f865a022c0298ebd043608742fc83fd074e0ed496b851f066917e602885cf080e0cb4045805307ae3af410d82150bf207741c58195033b02740ce82fd05f6018a2e7c407065a022c02980511d7a100c1fd835923e6173c2fcc19703b9173e03184af818a02ec10d847f813a06760ce800e880f0cb4045805300a20f5c75e821b043a008400f801d04264ac433581970682100c96b8109066b29fc53e828f15050cb6045805300a20f5c10a83b105060cb45a493ce865b00849e742a78d0a1b42141c40305060aca045c05101160a9c0ca83d706b6052c0cf840706810a9e028805307ae052c120d3ed041d066e10986672795014e02883d700a60d6c0a5819b033f08a419c419b80a2014c045814b07ae066c8fc8212833701440298091829619a468f408b82960f5c0c98b670cd2083a029c05300a20f5c10d821d011603e4036806312360d6400781510326083c32693132431022e029805107ae3af410d82150122025c045810127a6067c1c581d92562)))) (q (q (ReplayFast.packedGroup 6 0x45e112821f0cde1a04272840907ee0b6406f8003052217e42e781170d8e0af41618eb28d8f000c112821f04460a4c5b28ad518ca21248fa8425085210fc021813500ca365208bc40907ee0b6411082231df213a47178c0916ca045c96f45f98d8e3bcc2fc8ef88d8f12ec2608f088b9f10241fb82d90cde1a04272821f0442088c7638ecf1d86392471384bb095e30245b28c65022e14de09a8b46880f087c111815702b20ca42af84071d9e181c7614407992e47bc65b4291844a087c337868109ca10241fb82d901be37cc70785cf1bed09c623785f91c1d07b60f68ea084df131412d862283db01e476c8271080e07b413780050a6e0a4475f821f044206cc1b685b7088a0a64112885f052a121c426920b08de1aec25880df0ee21b44375825b0d8d1dc61ff83f70ee20e0a148c26f0a6e07b43378677098a17cc360871d052114de002821f04420ffc1fb884085231a5429b426f84e2101c0f68225043e08841ff83f701b2036c15a86f509621bcc1378291108303b43e0c1b507010a463378677052213142f987798e3a14da148c5b7043e08840d9836d24c63afa137c271044a087c06c81ed01b61bcc25886f5056a101c222866f080a0ffc33b853704de0a4407685b70be2236c190824504ce4a22148c40507fe09c4112821f01b207b406d86f30dea14dc13784b1056a111414c836d0c46236c190824504ce093441e883910fe212c21482910aca3b2a203c27100f2089410f8ef31d5a101c3bc82b501be0364258801d1b4e394c7198c3b11020cc23bcc2711d5a3b1c9018849109a47b412682671c6608941118c0d1b4e007403144079d8e0a64112821f0a02101c15a84b10e8221241494775821e06d23a0c21f044647d48f6842904a2157c99542b9808e011453f4283843e088460480ab17bd09c603c866f0d02139c1fb854b173607b20f7c01f00c907b603c8445053219bc202822504420ffc340840907ee088c27282d924d60abc0f68ec71d9e4a747618df71b9217e41638c0915aa039c0408d9f0506492c15c41ed888a0abc337868100f21394935840907ee0b6414c8225044207b40f782711df23acc7078ddd09760af43a0427183de10241fb82d9044a08842fc82711be636dc15f87419812020456a427188120fdc16c82250442088c257829318122d9456a8849010247d48f68dc51ba209343e0923c83db19bc34084e503da3c220f7c2711c0607bc77c428388120fdc16c866f0d021394202822507fe088c7638ecf253a3b0c6fb85f905060b1c15c801f16ca2b540218d9e8e6f04442e841ed8442088c7798ead1c0e13041638ed518122d9408b8e3280f307b42628079088a123438e93690d363b8a37fc6bb1af907b603c81ed1dc5198e6718acf015a317a0f6c3f703da02a42a584450cde1a6c33186bb1afa1c7497d46638cfa19bc3318003001249b42c18cc88cc71a6c222867d0cde1b1c002810f0b06490a311c66f07fe19dc1fb83830be203b20f6c6ff00f207b46fd8225043e138493d41ed844a087c20483f705b2383c03981ec891b19bc1ff867707ee123203cc69700f2198c31186ff04b5188e33180790c461bfe0398dfa8c47111414c86230d8f19bc10f82210cee06d42f8833526d1188e20483f70db60b64112821f000a188a12dc21f04420ffc1fb8113169e096a331c3f7088a19bc1ff8677070203b42fb85f30cc31c749b446578d7a1a5c6be462381b237dc6f985cf9bc60afc149884923da21341128223181a45747308d8c80df0024337867700de173a29bcd7d088901e633786810db602a427584450cfa10141ff862300f21a5c3638d7d0a6e1c6438e8583086a1ab49af45378cde087c11083ff0cee0fdc1c180ed0be217dc137853723fe06ca311c8af24da174633783ff0cee0fdc087848c80f30fdc33786db0f6212bc34080a909d6102416c8405043e088c1a0807916ca319467181331c9912be20283ff08120fdc39b4445844a08841ff8409056612bc3118ceb0142000c005806f00da13142e8865b089a111203cc40507ee0d04112821f097a01e490e8ce8888b102420286bd0d221a6414692ef0cde1a0427386a325d20a9c3c884450cae3c247678dad1df23acc25d82bd0dfd195e222866f0d02139c32b8660888b11146f846618cc2101410f83f704463554331473785860b1c94e46ff844a088c5b28ad5008232a2331c67d0cde10141fb85870682197472186931cb119760f4865c8cc339ec72e465d843e497463d465b88c233aa32bc4c10bf23bca311c2250442002405045f9897212f470145d1898a19bc33b871d0b9f17cc19644bf897e0a4a29cc28d0d69147e29580ec898b19bc33b85f707cd12be20483ff095a0aca246c3812671111e9038ed8888b1a4c7094407844a087c92b43ed8ace162a1f5c28700d50f9e07683ff07ee0e0a1f2d26507c50f063378225043e1a0401380d901b60b5427243538b6e0db407643358cde087c11086770be617c43bc81b2865b19f4337821f07fe1a041fb80ed03b60e02137c3ff07ee09ba141c2831df2380c0f78ec28507101410f83ff08120fdc11182711d9e4a746fb8e49097a0b1c63e8b65026a3192138c2711c1e37cc15f84b9168509c625d81ef16860af4759426f822614e4129c38101d906be3bc867d0cde087c11083ff07ee088c01587370702) (q (ReplayFast.packedGroup 6 0xdd475c48238cde087c110867701da2eac0d94801867a38523f8c8fd0f951dd600d858a8e83149c21285451a091976089865c8e6f0a8414946eb870603b21c2c5f7070a03b2363c5572779198e01882428cbb087c11085eb00ee06d2223c3330cba111c1638e768cbb089410f83330cba07a422380af15550c9e0438405043e0ffc11183271c9a3b9c7448e2b06262dca330c71d255d17e60438e4c8a3f021c2b2856f1ca91406043856f1c8112362a28c20865b2b6c12642c589362d320b5c487186d021e04385010e6e05ac1968dcc82d7140439b808701da0ffc1fb816b0702087c110866083df0064162416b8a3e021c076836d03de05ac6c68df11bee0044162c2a11b5505ae0f7851f0a0200c40438131080a089410f821504420ffc20483f704461b1c16b828d091a361494e8d9f1d0a09b40738ac3152629ec5518abf157a18141ce81850c620b94162882303ee05ac65e448d8812147c20281ef0d8e0a341fb82d70cc61404018808701da0db41128223091a3a0c6cc85f9057a039c7468abf14fe011c2268ad0891b089410f822105420a5442687f1091a366c15e8ac518a22fdc0408aee891b0a843378225043e1a0411180e7091a2fac5528a7d157a02c42438079008e139c22688448d8f07bc33185010a3e00c404380ed06da19bc11283ff0d020fdc1148ebf07063a246d182a101ce0a545668849109a496c3f88beb090e11a403c80b709d60ad498046638a023b720f7c46103dd147e11385010062090c13c8c690a3d188e7358e2f038237422fcc4bb057a49a43a088488a3f140439b808701da19bc11283ff0d0210241fb8ebf07023b741968ea124da368c4838dcd09ce3b646fd82d709760af40738ad4895f329c55f804316690a4625782908a03021c076821f04420ffc1fb838110861dd2246c0e705422b12223c225043e198a12dca9f1596021457641af844a087c11081af15a6096c662807f180d096e05580af1919071e2db846d08de12c40d7415b9aa611b2043c5b7043e088c0e3810f091a3b74043884704b637ec001844702b1021e0e3810f091a3b7401885b7043e088c7708623010e089c12182470a0211b444892370a3e10642a285210abe0564015802d02b5147e35e840507fe0c8438c8b1a8a03090c24384170d7a4bf2043c1c7021e12343118edd00623afc744867d044a088433b8b811b9a00641508087090e1af420d86d70f221572043c5b7044a087c236888b112a1fb43ec808705260ad428085b708da22543ec829311161fb4112821f044637ec5f58aef1b4602bc62b88cd10023162246c5eb0bde1baa223c55f115e111a0e3c2250442147c246929b1b9a147c33786770bea123475f81c70d8a0a641508e8909364bfa0e3c6c71d12089c24686c507fe0fdc1c0849b08364c0c2fc87190f22071c3bf46c79b9a123436283ff07ee0e04204822b056608ac7328405044a08841ff82231c560c740e08bf9152a259c57d83131dce1c643638da3008601044438b1b17dd1b1e1128223003e018c58d81ee8a3f0fdc75f85b7080a087c1118111115e3b643638dcd10ea3b747158017252a37ec012815902ae157c19d83c10a3e220e21f88e290eb39942f48eed06ea39942db92671c551b1e4578ed90b6e21d474488831c56004c3638da2910f087c1108ccf18aa060c5fe4875915e3b6443a8da3002a16dc441c22504424a6c0188edd1a8e4a540368dfa90eb22bc76c8111043e088c00f815903de157c21f8e2b0036238a433c3ff07ee17a407683811086096a423c07304b5101e2038eac83df089411181ee908b08941108a9b184e2b9c03f8cd290870ffc1fb807707011de63bc8d9090830ffc1fb80ed0a821c741c1451f87fe0fdc03983810a3e10623e6c49b082d1de60088db88ee308a494c46ff8f9a02da363c2250446007c64e450180e614020adc67d0cde101410f83f7044615fc19d815a8bf31b1c2fc46f38b6e162a375c5f9043e08841ff83f70c460e0c03b81b28d8f36ec362848c8bf319bc61944c584ce01aa222c013002e3622141c66f044a087c34084e70de603620e5c0170fad06be112821f035e072c1418085154a02c45624283844a087c1108a9701622a420e5c21f0442020c056808117a106be03c8081050501e611282211592021454e4031888a01e41138031004e06bc0e5820b0989072e0d7871d00f2072c22241af80f200c40138445080a0fdc2468073078206bc34f85f88cc301cc0da45d1897a0b0c57945cf9b4e059471941ed8d3a1bfa08bcde7022e3632018c44500f2173c1378031035e1c740e5c69926d106be03c826f043e08841fb85d1091a06cc0da81cb035d00c62228079080a0fdc19e8031007700bc0f6403187ee173c13782990cfa19bc340840909ce161c33082b505ba4bbc36087791db200c46f38e531c92395425d82930aca2ef2018c44500f20b7c76e8da31bf612ec2b7803b00622d1a330c3f7080a0cf4222807904bf09e434c825e8bf30cf493945cf8006111403c8d5f05be368c75f8299056a0a4c4268c0d1c5507b634f9272822f31846f14079822e01e4337868107ee1a540f6854b09ce2e6a0f6c1ed088a01cc26286610919101e25d8df2822f07b403c8299022d0a4615e8ece822f000c1488009043e088c08b8159080e157c7568e9b1d663aa446084af1775) (ReplayFast.packedGroup 6 0x3b61f5858b1ded01be7158101022e0fac043867d0cde01bc2c58ef70b0e35fa037cdfb1d7e088c11288cd0062045c0a1836d01da062c2f6806f1a8d050e1f587d7112a045c112821f0286044c2f681db038e11bc23b80af1571076e2fc85cf03b5050e1f585f90f8e4b9c0a18165027a071c2c58f06838f1f5c44a888708dd062e1f585f90446089446687c70fd21f5c44a8031022e10241fb80ed0bda050c0b28c610652062c7838dd7038e039c97782d70092099c33f418b87d6162a0a1c3eb0b1636a2080c2911db20ffc1fb86eb028638cc6f1803108120fdc0808db9070e0fac90f81c6820319bc33b8100828700c41118225119a045c0c581130bf219bc33b83271c0e173c0ed81431baa04060808d468287088c11288cd1b4e17e42e783eb010e039c54487c702861fa46a8804a83b7045c33e866f044a087c11086810446076c5868a8b16b201fc6ea432787fe0fdc37585f907d61f5c44a803103160c9c0b2803107d608943eb8895044211b423784870962029c1a98385844a08841118b0b15122d5c5db807f1b6d0d4e043814319b90c9e1118225119a088420483f71b1a11b42378487096212f40538dad1b121a6c0e382d7045222f435d87ce8523062c4238116831719bc33b85f10bf2021c33e866f080a087c1fb82230b062f0c64c8133067a34c208bc66f07fe19dc1fb811703160e12129c5c70b15062e110822525360a441f587cb1096094c0c58075022e19bc33b849b0292343c2fa425384a6045c1488f01064e0ffc33b879d0d7e126c36b829907c63b0a148c5f907d615bc148432784a639ac28083eb0523238c21f87cc822f0c9c1298e6b0bf2045c1f588671ce60a44218843f246e328c78b4327822e0c9c03a85f907d60d4c1298117064e219c03a85f91dee15a477b83eb0b1616dc0a44327822e0884112929b064e062c2fc83eb06a715bc9e38b46864f045c11082252536062c33e80870cde094c2c380030bf20c9c0f48225043e088c2b78291164e2adc21f804300ca368a193c5f9022e19f4043866f04a6161c1f58e030ade1f1c2188b4723ea48dc25883271c1614942a285f9068315bc69543278d8a39c42f480090909045e222811684e312ec235411784a60fac2fc8225043e111c38e81171cd639bc2b78b470f8e12c425d84b923ea37ac73b847505aa037a08bc253010e111c1f585f906821f1c8fa84050cfa09c42ab875d0cde161c1fb81170b3210fc56c833d064d045e1f5844706821f1c8fa87d3107a1c7408b85f91b92371493e84751b6d045e1a08087088e0fac2fc87c723ea1f2c40e87d3107a1c7411282230ade16641988475087e101c1a98333263a2304262811688eb17e4112821f08120fdc19884b125e2037c6c582d88683101433e8271088e155c3ae80870a8a094c2fc821f04420fdc1118dd10c463bf40188ec308ea148c1a08ea906662c02291c2531c5e0fac75292251d1911d6129867d010e19bc2c385f9080a089410f822107ee088c6008b5d153e020c1508c1518563a341a0841115b1111e138854504a60fac2fc84471dee39ac77985690a45111e2fc856f0cde19dc2f980ed06da0fac3e987c7086221348fa9237088e14941f58225043e2d1c25888c11c16037c69e8eca888f1494783427184e203b41ff83f707010a461f582910bf10cbe38e853a85234eec3e3418b84a60fac73586230316380a138c67d010e19bc12985870cee0cbc00685f30e3a16dc1f585f90d021f4c3e586bd25d220f4915877109ca09c419988b284a70ffc1fb82530cde19dc22382910bee17cc38e808700b620440a1891285231a5c148866f010e19f42f4858308ea1c64226925308e210d223ac447052219bc043867d0bd2160c66480070d210a4646c844707ee19bc20487ad05221a6c26a8703070f29ec16b42918cde0fdc3d688d90442089494d8087080a0cf411188cd0bf2102416e8e151bf60e1c1488333159e33a46e680e71a91111e1fb8087080a0cf41118225119a17e4110868515024a6c46c84790d8a1b0c23a8e11083638540a18dfb088e0e1a540c66f0cee1af42fb4a7b810e33bc0a1805a94ef00a42754271844a087c20483f705b2037c4598251052209c470348b3844a087c20483f705b2037c4598df2930b0ad423b496389722db2421c3eb1e2217e23e1c81f031d0e1e1fb83ff070e17e420282210812088c6e28e251b361f0c42181651605253e24d86bf0da1245e494824b1249244e0038cc891fb38cc25e8e38916717e4202821f07fe10241fb8ead1cbe4a7475984bd03d20b0c63243eb844208941f58779a536111625688b287d70fac22280170032387a222c3eb1b82006c6dc43eb87d611143bc43eb844a088c23083ea825305946848807025123e6150891291d722d446b808111b7021453e48d7844a088411188b515f6020c53b418b8bf210c440f818a916708941108031014d22264598888916b08841118b07044a088c5a9807f15090d4e2fc8e331c0e07040c5c1e903160d4c0c648b3844a087c11088b317ba01fc55848b3844a087c110808501062a42457c5cd2441227e03a8f189117089410f87d708ee225415a846f0962037a444c225043e088462b8bd101022a92443c0b108ed21d6112822115d6335403f8c28908b089410f8223016202bc53c418d83d20632421ce9b1cbe))) (q (ReplayFast.packedGroup 6 0x126c66e421f89ae34da10acd630cf633020a2cc6f196205141ad8d66838701d497a41b78486091420b84190d9a1ae42d5873506c61d720b4c8cb1096130416192d305261c149a0416780ea2fc20a1c7dd08ad04ee03982051bbd045e25d887881db07f40d880df82b2021e1ad817e80f300c4088844f0af610dc21d8687031610645ea8c5b0a0e153c9c6406f864627a2018c221044a1de408b806f00e601dc0188dcd07d617e4112822301be01e47638e07010e3bcc4668da70b9e039c53e87c705421fa4748804904ce198a043c3eb022e01bc03987d7110201dc3378681083a139c06f80790062000c2fc80870cfa089411185870ade16641c2843f00ca173a03cc0ed022e01bc0398df707d61f5c44a80790012000c24380870cfa19bc236846b0b6e12c425e84bb1d9e3b0c6b98549082221042c140ed87d6045c03780730fae22543e9884d00f201dc01880031b9a121c2fc8225043e0884111846d08d616dc0db836d052a0a5c15182a1053a03b46f882470cc60c3c133813b1b1a233416f80651c06101c21f81f282770fac3e387e90862201c6e685f902ca210c03f804881db18b42fc8225043e08541108223096a12ec16080b1015e2114548816702ca05a430288731b0e23346c040df80f2045c037807700e6002c24383eb043e08847138e331bc61f5c3e98895109a11b423585b7096212ec47e81b71c5e1aec1b6869b052e1a4415a81c30e0501be03785f90276159c03c80ed07d61f5c44a8487022e087c1108edd08da486c2db80df1bf504ee08b821f044204ec5a78ee0827703b4137406f80de01e40768ed90b6e121c1128223119a0fac08b821f044206d43eb8895000a06dc1b685f9044a3b7471583351b4611ac15a816501b221146fd40ed893601e206fc143036901e606f8dfb0276037c1f585f900f2374419380ed1bae159c141921b1ba903b66e88dc91b06045c1f585f90cde089410f82210d02088c32e84e71baa36e425d80ed0fa61f5c2db884d112a06dc235836d08ee0a540558a87153a096c0b4839d09f6206a193c13b00f237446e48d8301be045c0c083eb0bf219bc112821f042a08843408223064e197401884e71baa36e425d8c8d18b203b45598bdf0f960bbc1ce86010ac6075405c8b2310560b040b383ee864f04ec03c8dd101be17e4043867d0cde087c3408dd70b02159c14184e71baa12ec6494283827637442fc856707d61bcc14140798276037c08b80870cfa19bc112821f044201e403b865d050616042db806f1a6e12c4193851f191e2f8c0408ab6864f105c21f82250446096c28f8a890442088c58580811765096e1f585f9026a06be3eb8881084501e6043867d0cde1a0401884e7111201e405685870bf222241e08135044a088412d413b822e0fac10f8221083a01bc2db81b706da0d4c09d81af064e107403785b7050600c444483eb0bf21f5c44a87d3109a02ac05883c1026a3afc10f8221022e107403785b7036e0db41118225119a17e414a85cf0a3a021c33e866f044a088423580850b062a7a0d7c3eb0fa6213410f8221022e107403785b7036e0db4043840507ee372423b9269056a20046e2413b86a6107403785b7043e088408b81b706da088c11288cd07d617e40d78dd71b9236240898db9036a059468480030f8e11dc93787e9056a0b0c15e8ddd1b8a1a6c70a82610652099c73f813a835f0d4c20e806f0b6e087c1108117036e0db41118225119a037c1f58087080a0fdc1c381af1b3e11dc15a82bd1002366a0d7c41d00de16dc141803106a6087c1108117036e0db41f585f901ce0f040b28e27035e11da1e0c225044622d446d88d6835f0d4c20e806f0b6e0a0c01882b5035e087c1108117036e037c1ff83f70706087c110841d00de16dc08b8113036a19bc34084eb00161c749424387883a01bc2db82830062222410f8221022e06dc1b68223044a23341f585f90cde1a047658da901ce221c91a807908ee13ac15a82bd0d363ac4017826104ce01240b28e3686a7037c6fd4283822e4b841f340df822e0fac112821f044201cc06f81b7036a0db4002811301b20ad414184771d950a0e08b8073043e088406f81b502860a0a19ac3eb064f11dc75f42839a4a3b620a1c11700e6089410f800501b612c41f584730bf1037e19385b700de0a0c0a1801d06da0fac112821f066a12c406f82b506a637544458dc886a701bc141836d00620894111888911d617e403783eb0fa620f408b8073083a0f042e7813304a2222c74d43358062089411180ed111223ac1f5806f0a6e17e203cc22110ea01e4041808117fd050e2db806f022e01cc112821f01b612c40a185f88507107408b80730cfa19bc112821f04421a0433b81b310460034002811301b6036420d84e50aba1bd41418dba864f045c97083e70b6e227c2fc806f022e01cc93584b102870fac59f406f80de050c76c40ed87d6487c07641438286157c0018cc88287157c337868102860c9c6648a7703b5050e2af8142864f045c10f82211992001c002805b036a4ba429883348523157c0edc6971015062e21684168287332408b82210abe087c00281b50d2e113421a8471082d04060148cc881db11bc6ea406f822e01bc32e83eb0b163b82037c101022e0fac112821f044201bc0398b4f0fae2254076802901b612c42c5846f1e0d) (q (ReplayFast.packedGroup 6 0x108c24f830105660e943c181bb21260e243118a251436287c39587fe80c31ae42aa81d30d061a3c005830903c205c41b2806110c228dc02e86ab127a29c439d859b04aa0c4c0928a570c3628fc050878c84ab0d3c49e83990bfa0fa43aa88ed24ee0c5412a8a3f0d9a272a1f4c93d00161ca452b861b147e02840408fb482e31ae42aa81e103a60c244af834d02320fa443080330d5629c42cf8171173e23d4349875487d31ae40f0855512be046434181d30d1e0d9c39d83718d2642420f0c7b703a60c2435c83990aaa1a0c2fe868f0d561ab439d83e9146a16540f0890912162434219889910560dc451e861b14aa1b3409289c90542075a1b8c82b0732086433985fd09f6230c1b8848f03aa14bc2e18a550c2629921b8c07b010224ec0cd803300ba25741a68d1c83c31a340f087b314aa1d7c30d861314ca1d941b88a228b2b1ae42aa81d30ce617f432f858f0b2a167452e8a5512ba111430d836514ca28f4430805d1276165c3d9875f0eca288c42083a50465165e040870087d317f4005872507d2166c2cf859712a228b41b2861b10c228a402e80a1125a1e360408fe68d73074c34185fd12d61ae42aa89810d561ab44bf89710b360fa61a783e90e4a310235cc68312d6074c33886670d1e1a34113855513021b44369861b0c2a108c180873f12ee25ec159872b074a1e0c4b787652391074e2aa81d28c470e2450f85cd0b96427a310c313024a46ec8e4911b0b9a29422aac61d0c42106a1b8c84304650c661c08181108d074e0e986230c26186c34686d70d1e0034005868d074a08cc3be83d3070206d434686d10cce1c349a44233801a002c9cc41d38c46184c422868f001a002c34687830376074c4da896513461c1c4d741d38d1a186c36b826b04d2184c34185fd0aaa08cc4fd896b13d20e84005800d03761a34347878306e20c643db81d30f1a25ea0e9c7b704324b2c45392770f660dd40e943199302299c10c81870632399c95145558c36184c134826b0f92002c00681bb0d1a1a3c3c18c830d061ae44fd8981144a299c1898187222a447440085c70aaa445a35cc00b001a184c0dd861b0d0617f443a821907421ae44f489f50e0f061c3b2911c8d731edc135826904520c4c3c789031216243c44e8b41179a0aec1b88a1f142e274c444854b05f21b6c054870714421ae450c862d111713cc23484c286e30dc41b9911c90eb002c006861303761a34641868312d625bc4bd83130eca46f488e91c90b9215548e147c98d1a1a3c3c186830bfa0edc1f8877900f61f2443a87b7111625ac4b7897b07360c4c3b28eeb1b5e1e3a445c7b70d0617f410c83a12596229c93b878f0f660754443c31306ea27a243ac00b001a06ec34185fd13f626045128a67073208640c38e67254607523e4c00b001a06ec346868f0f061a0c43a89fb130228945338399030e399c3e448758d0617f43db88b712d625bc4bd839b0f1b1d943c6890f1dd62f32311c693108a1a0c43a8623133e259409289aa8c471a0c134826b0c46221c4fd812514ad221e10c86830bfa1edc1d0878f1216243c5a08bcd076e0aec44582290d1a221c16c88891dbd222e4e7812513b1222611482f905b1221e36d870d0e0e27dc0928a528c4709b4341868f0e7e25ac676862290eb1a0c347873f2121219e1d2838107ea0aca427c22920f521163498844908f1a0c4f689fb074217f43af837d17d21ecc4dd890d0ef220ac03d81d4908b19cc3338229271e0ffc8ba4843874a1b5a388c7110df91a0e25486828f33003400583a327311a0e3cc868310831a3436b48239fd20dd47e2480b844e4f5a400c18722351ffe894912f0b8e44d23ccc2270f320c8a030c06110c11bd603f808113851a0e37a879907561a0c34782270e720d8c18e47cf8d121ad23bcc68d044e1b4418282b28deb089c19146f387060272375c0c70dda13aa029c62d09e6014a35cc2290de20b62341c6730cce089c1ff8322862f089c18b40f585ee03d2340c69f117a4afc33ec63f053919ee00592848cef18fc309854f08120a7416087d4831b005c0e0818c810f05640b085ad010d19be01281fd02b103b601280ec8cc700b46a545d7836a0e9c1c143858d2e00b412c8bd50af60e14642863f0b9e4afc2eb829c8cbb1e841ba82bf109d189631283b510a519567b686239f220c4c7a4460588b2105a2fcc645082e141c1bf45d5802a1f5a2e7c53f1aae150a2c1c7990e7d152638d8557006114de011822718d20a1c0a38b6f0199148e252837e8a3f252442b89e08a031b146184031806214fa1fcc41b0832121c1fc44c5a4be093224bc4970bb20a72018c031272100d60188034829f00c40a744b580624eba253c031273911d60188d1688af00c49df444780624562222c031275910d60189394885b00c49e744238062129a207c0311e15102601892ec880f00c463c44058062327a158c03105610ffe01892c287ef00c460843ef8062478a1f5c03124250f9e01887fe878300c4766439d8062388a1c5c03118150e1e0188c02870b00c460c437f80622f5a1a9c03117950cd601885d4864f00c41bf42df80621952160c03116f9074601881d0854700c4341429d8062103a141c03107150896018826f0ada076c001822484df112412dc493082d08969d684848447126c0018007000a34dc95b84168443) (ReplayFast.packedGroup 6 0x249c4fb82f3101e205e49389ef000e08a400589cf01ba092c0578f34901f08a420183f317720b6405486db102d16f600380630a2e01a2244c45909120d9c27ac6890e261ad2261c94900822492244c36906ce022c20183f304520b641ae84c30912001c005868d0b7a10fc28b850f08a2037424084f51dde242227ac2290082254c27a89488b7b001c114800b0d1a1a2435a84390a32144447580dd0902254c4a4891b09eb02bc0ca44c3929a22cc020851712511226414824b008e01044ea8517124910ce34686890e261bf21c9c759044e1952045c75900c2001c114836706c60d741b4840307e6267c261889d114226a4045866b09120e4c1f582d90f6226744db86e31f1d022e1b388a113521d6444e84c306d2251410d8363133e0d744d08061001a001c005868d068a0a7431488c30d5226c43dd84f709ea022c0ae89ad10ea164c0b78749101e10cc4db8b83117619043278485135e260c86485bd078607da045c9b1135225144d0800d0d1a1a243238649136e1be404589830dba04cc86644f5936226a44a289a1001a001c346868909ea191c32489b70df2055c4c186dd02663d82461c007044e01a432a48a1913a0d9c344835d10de244a44ec4c306ce001c1ae83690b4a16bc03484f490df142428586b489eb2514006800702ba21d47ad44c386ce0da44a284f5121a1d6c1b1899f06ba1d64114868908060fcc1c982d909861ad44d2851911e9130e4d4800700161a3428b850f08a203742408eee8727122433589450436268400680070d1a1a241fd83f30db62a6438986fd0b0e26c468d8bb902ae1eec28b81fd12420e0417b921113462d041c94489935219ac278894504362684346868907e626b431985930e9226dc3d886db0e261bf44d88d1b17721eec28b850f015224844d382f72422234c46e889d0ff6230c261848901e513d63ad836706d225141ae89a100c21a3c00680070d120a7448984f5087a05744d688750e9226dc2ddc6410a8616768638565219513d63ad836706d20d7448989a900c20a74314894513420034003868d0d12100c1f986490c8e18f40ab8983136e26bc09983c309ea269435489b10df21b7486644f58f6a260c4d480330436001c114800b0d1210fc2ce804309ea1ad449088150152038c0fd82d910662e0c41a86db114221bc48c81c50b76130a489c9a100c20a740e88645136e1d244d6490d8a1a1424490890b80862692484ca2b0a2e24c247ec04512a123d6021892091db26a44d2841f135923ae02080471259236e7b18f5f1eb20fa47aa48d98c8e1df246bc183215123364ce822d137122d620f8054916726840238a00913319242bf4875934204dc4d64847908e28240998992908f04d409b898a908b047c08c8976908703245dc4841844e268441093d9141520fe85c8565217520a64a2824b129120864de809712d91e3611483590f19200603085a70e260a723ffc229269518ee31b863b14c11f26113831c8baf00340058325079e175a3d9cc2d0df11ae6347800d0d71033e18b8229044e033c16c478f86b61e361ec833a8eab282420f8a008e0f0bec16b47018b4a4d92375c76d0da11ae62d485a30a7d1a0e03080070d1210ec6b986450cbf133414e4627895a106a311c00d000e08a40ac8ded02c11886347800d0a7e18f42a0461f8d1e003400386890aee10f431f85428c3b09b400a832c8bfb0a8400c8d6e8bcf010c02089eb0d5e267a2ecc125023e25022e1ca7114ae1ca44fd45558d1e089c1918361274113ee00680070016287c0c2898c891f1a242d8836527450c5618088608467292420f8a348197032c10841d5801a001c0058205036a038c0d985e7079e0ea41c140618d1a4e3c30d861d00c2075436b4061a71e184c030822704660c5424784f387d244fa247d38f0d1a002c6418554862b4e3c309868f0d1a18743c1806109f508ce006938f0c26002c30f81bb00c2089c87441d58d1a002c9c78c830c3e187430d8613062a19cc33385fd0d1e00341d282330da21de43af877d00f602841e98381030206d42e186eb03aa25d44c0897308d218b41cd8fb683ab170c9c7861d0c360c542fe839903aa20a44158899121a1ecc51f8a4b08d213cc24745c3a71e187c30e8613062a17f4533897b073620fa2cdd13f0b2f089c2cb455580c2089c8a543158aaa0c549828315262a12a43134597832613ee1139152862b1a0c309861f09f61a0c30f896b0c36184c34683148b2b1bb47474583a70640fa27dc9e912d627ec347800d00161a344fa81bb0f061c1a1f4c5cd06330dd450f42558bb2120a030c31900c20954339866720fe0c4c1ff91928633018412a8319069f464c189907e86331a0c347858284ab4e3c341868d0c36187430f861312d6095418ac3150dad09564fa896b13f61a3c006800b0d1a27a43c181bb030e1d948884061a60e01820e9c84d1042063a030c0610d7215540e986830d1e1a349c7861b0c261b4436b831504aa1aac39d43158d1e1a341d282330efa0f4c18c42558d06018435c938f0c2627d4005800d13d206ec349880082e3089c180817083c3089c0b8c3a50565018635c855503a61a0c33886670d1e0034005868d044e018436886d30c361854211849f06020acc39f83a502e21e0c0dd862082e319c4333868f001a002c34682270da21b4c30d8c5b0c2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc25087cd0c1a106c2d493150539257e1ab833b07e20c7a4a9c49b113d25462318064927f06d441681ba922f00b421c44558aea115461a491381f60282486c4b50a81242621e92bf03a120ae2f485408cb30f7c41540e98c4a214c30c80e88ca34da415942558d8a095201cc0ab078e194432c803891fb031c43648f586ca0a32475c3c30c7207ea46fc2fd0211131e016844d0ada33246428645098e0ffc14e84990825236e1ee87ac91a7154c20d48c38da24acc36a48bba48a2e1490848b7a29219ee34991b2880b1a6c348867b000e101245ac5a3053922a61d48282914319042f8489d8102046478f486b9152148207ad21110d603d21d0c367050503be1d080ee90eb1d5c14e486f88222d32421c7310eb921060bf829d06b619140b0436986d216cc948482d87a2084a415c64f041d20a630d88218a1e0a7240dc5b306d21d7207ac50501e905be09a816e902f40949c391688cff193474b4035805e1a7c130867f048a090c1ea8034901f1c343ef47e389ba20b23b4cd3702920b043e646ff8a9e0a72379d241088a2e8a36ec2c1090518a625c82bf24c504fe199856f027d115e2ab8456833714340cd42f389820b1c37f408b8ed20a5c3cf82b50ca501161b3835d06d20034347808b008a0bcc33586690c7e1934325864509ee150c31486f3129a22cc35486dc8de71bcc42389430272255a379c6f30fc601044b0874912ad1f8e49f874912691bce42186f304961d6e4f287598e92276a379c229216d1b76019868900c208a43468227080625345098a09141a211c02089291086042c6e989d108121b7c41f826d216118a6179835d008a19141b484f70c9a001c1b386dd0c1f08a4307836f86de3dd2307c94d108e3d6a244c5af0793142414e42f3808a018434483670eb621bc14e41d791d623f448d4045808a0bcc3ac8061000e089c1b3836306ba0da43ad829d09ee12240eb86a900d20dbc139c65513cd075e244836906ba0bcc030875b053a13dc022875904e6075c1b7c3331eb5075e20182f307920da41ae83630eb2022c022875b04e6042c0868061053a0d141fd894d13ce281450681d7018a18a2139c4611a35075e11389e7141a274417a836f11ba237c41587e304e608b44de82b3013601ec4108a030732046430781d689130114003836706d2122436ec46100d1179e4eb8a470dbe293223fc00d000e002c23f44f7801a001c0ab864902b912261148f7487930114003822906ce0da40318f7506d2001c1b3806305e601843ad829d008a1a3c006800b0d1a1a241ae83fb07e60f2406d84f70c92193c10482050c861aa421e8381090a150c3c288db066628145008a09116a282a1e4c08b06ba2ee448b835d01162ee41e4836906ce001c03180450eb20d8c24489d1015e3ce2244c2270caa205a1e4ca050496275a1c9c82912990116179808b00c20d9c1ae83690eb60a741e48393129a254c48d804512a21aa44ad84f7177220a424444f7800e08a4005868d0d12100c1f980dd01b60b6432786f8891308a4346868917721bf426186e1015e409a1c9c2f300c21d6c14e83c90116003400382290d1a1a241ae8369008223ac49489310d5224e424486470c920e4c37c893f02ae247c5dc86dd0266130c12590bc89130104494868f001a001c114800b0d1210f40ae8935026e1d2449f86410c9e150c06d883f1772092c26143c988060bcc019810b0912022c00680070452002c346868906ce0d741b4834507f60fcc2f38705079225344a984f7101e038c4a182d9042e1b6c37c881b0f4a1bca40dc2f507720e3c93a480f8c9e22721e4c40305e600cc08585e70e0a0e4c04582f5021a12243ac80610d1e0034114800b0d1a089c1b3835d068a0fec1f986290c9e081432180c5070212142a187850f3a0f244078a590e9229a2407d0fd04da43b21e4c07b1426274450888410792046445b46298e0a0e4c04582f50f7618a4054807b0eb20184347800d000e08a4005868d0d120d9c1ae834507f6100c1f980e305b21b6c37c87a50c821e741c184850a8606f44078875140a28244c58a0b108213dc2c9881a90eb086c3dd800d000e002c1a48991131a13dc1dc9274901f0e3c1cd8a248bcf100c17980330216001c114800b06ce0d741b483fb07e6179c4a6895b101e227443a80e2913b1a3c006822900161a3432482050c8603141c084850a862564414878521f9179e20182f30066042c045836706ba0da402385e70d5222cc44e8137026628bc324898e913b1a2400384390d1e0034114800b113a038c4ea86490412190c1258a2f0a8620fa44ec22908060fcc43ac70d05b1203e00382290016100c1f9864f01c61c2637782d88bcf1a3c00680070452089c3448a0d072610f40ae8a5b026e1d2453786410a8620fc13690aa891300cc179808b00c20d8c1ae83690806252c2f38047124e27ac08585af053a122435489f6891318a44f7894b13ce003400382290d1a1a2420183f30e0a0bd427b839302ba27cc09b8489139e1bf412586e121791226054822905b2031436d89890e120f0c5c281fa8727001c114800b0d1a1a2420183f30c8e192437c82d901c50bce24483670d120bcc1c985190d690e4e1b4836306ce16f41c982f306ba279c045822908060fcc40b84f505b10bce1b4836306ce16f41c9835d13ce13c404585170a2a) (ReplayFast.packedGroup 6 0x462c8b6828f057e271457691b086872984030868f000e08a434682270d120cfc5048745046e297421d843d038a01142d786a909121df4421840914b64e0426e8733149e0b6c94889f313b6255c36f8133023e415211bc229218e0ccc8b641c5800e1a2421d85af0cf903be4cc8a61079618ec030868f001a001c114868d044e1a243af80ef1ce2071411b81310c4605840ac89db06b62af419d877f0f0a28741f883f50b6e178c14e8343138a1b2c15986fb14b638c436f84cb0b0645ca1a1c391051e0ddc8c78865249a20d455c423794c208a419f8a090e8a2974022875d068629843a28a5d001a39c4347868d044e04cc85590c121960d8c2a287310e6a1dfc3be89f306da16dc29088a511561f5c42582370529071611481c5001a001c24840ef94c2003400380ef073212464bf8158873308a40e2c33f14121d147698a5c82ef16bc20c40ef845203bc0bb8623067e28240e282291af6407a0e2c75f1332298411480ef02ee0b6c36d81c5123220d431183cb0c761a3c3468399219207dc90381810b6e2bdc3c24399845205dc311833f141203bc5dc899902660d0e0bd895682ef03bc53089990c761d7c4ed8177079608a4816901f057e071448c883503f604c4199834282ef266407789db083a02c45218b7f05c103be0bb8007001603bc57a80e281df266453083cb0f6a18ec10b868f04521a343af8623067e28243a28a5d008a1d7438f879106c62a043bf8a5f15861cd456a89f312f20d1c1cc80ef1206243c9758bcd0f460b8c36d82d882ef29844cc80610d1e0034114868d044e2c1414e8b07148610a4271863f10f61df43c2854314b248ac1d4817713b6124452d86cb0f22271427e85b922720afc89f45b9846e08bc4f989ad06be2b4a27ec2270476453a248c2270ebe1b7c8a791b9237e071423585b9122a13f444b849082ef02a411480c9079e24d41c0888905b206044e282ff248a01f452d8833171205da583ca61000e08a400584b101c6036c31182fd067e28243a28a5d008a1d7434782290d1a1a243c8880f15860b62582c0070016295c58184b1145a036a581c0070016295c3ea8a429603146437c4afd80c234b257dc0070d1210ec2d8867c9337266c0b04af9866a343257bc229079e25c41c0467d80c2001c34492bf0cfa10f2576c6cb0df526665768998933732ac55e49999336264c347868d0efe26640228abd0e92262a55ec229157926664cc899295db264c4cd8aed13331d0c4cc4aed93360034003899304521d24576898a95df4e041b44aed867e0564575c79110352b9e11484c909960b6a4e6c6cf13992b66136902695ab068c74045e78bce1fae3f586e30dc229ba569c2271a752b362318ac69597134414e44fb89f6061c0c1899495931eec3dc8a6a958b002c34684ed25020b82561c3dd079e1dfa559c64307a206b410846a18c8e4c6a1b1c7910d7a1c6439c83630d221a9420c43638f221c6439c933d0d420eac1b1868915652afe3c186410efd2af61e6833a9577086c3198135085d21c631988a710e12ae605881fa956f079c2af8847027225323c3c8a70f0d21c610e858f10e12ad638687b0950f185431e829c94ff15a453cc3331411182e3058a8714f202c453f4717958e16cc3ed92050c860a72350d2cd0d7a1e4436985110e321ce499e83630e2e185455a829d0c821dfc1d186a115652ad63c887190eae1ce2559cccb06391c5e1b18a8125520f4c1d1871705052ac62f0829c955f00b495f4aad8b924a9a555c6c50bd211f2554c49b255a1f32553c4bd1a5239a20e9c3e306ea074a552cb4d19da11846349367050e026c035cd6900d52a8e25c8878953f00a46b94129802604a254ec28708c206da54dd15d23de48c254cc697089a1ac42d5805a8c0f15bc19986068dcb130443b82c71072232c3724a49889a29220b4c4c10d7e1f3424d843f02d23c0a54bc0db1bc2037254ac0090a91095e334867104ad21c62818870913b010c44e4a938626433a399c3af0e652a4608c811b13e11f463da87d0951f0afc16390028e670d8c399831e8a470f9c31e85228e03168c3804a8d8c8e2a02545c51105392a26362847c950b124c14e408f8d8a38b490092410a12023a541c63f0c86038a540c7190d7a4dd253ec695101d29ee0b3807507fe132c69b4a778aee29c62a9829c94cb02846f280a294af142428b80da94a7132c2404a49887628fe2fc843883bb10ec0ee8438947b14441bf4a35874e0792516c513082d28ae015840e945300948fb465f89ba197a50dc54500b5280e26b856c92c314344b045258aca14924fbc7c725ce04f24ecc5b7240d0cde1688336814f029c36b83c50c49272e40a810b1393144c36a440d919210340d842818502090a4dac71d1b1526c619e83f1064126ae33c92f684ff21fc90588fa804309fc01046f3887a339437949a38c86268c2fa85bf00ea035c30a8480934b0be471882b29347190c704498f8a7e260621e92bf0c7e184c8fe829c92ff16c404949778c7e141c14e49758b5e1d7246fc64506fd05169c08ced10ba22c42d0861b0c8a183414e40bd8a8a32ca047c6c507fe10442f1848280431a64714802108c233b45a6814500ce144c9c280bd011e237a4b8c3f107fa0b5a4b6c24704860c3c133812d194a013a4b2c1bd036a0e9c75d496181923402250d2e31c62)) (q (ReplayFast.packedGroup 6 0xaf48034195845208cc19f80070016431486981951402107c5028e1d0a1a274406c82bd201106564c580070016295c28b8509032a40220dcc98b0d12001c0b692bf030a002c53f856f0946105c52b85170a1241140cac929015a28120b6c16d032a024c0dc42f58aaa1cf20dcc0070d12065421d800d05ea05840c280ef00c21a3c114829d0c82150c0dc8233907e15a42b791788373003434780ef00c20a74320854303a2001c344819508760bd40b0818503f606e450241fb866616720dcc00b00c203bc0e88007053a1ea43d2836101c61a3432084a70d12065421d8eee832b05b4006800705ea05840c280ef00c208a4005868d0d1216c41a58909053a074432087a90f4a129c1b080e30372262c50289d1016206541ca8a7f0ade41120dcc59d02723bbc4c8416d81de0184003868902da10ec229890882db06140b68747071a1a241cd86b101de0bd40c2832b001a001c0b090c70b3a08cc73886ed1b6105b61c6818505ea0cac006800702c203bc3478227129a283c0b68d0d0a7e1db419a8a110aa20c8c4f390ab0e4a2a4c42b416d85ea25341c68a0f06aa06142c9898b0c6e0e6c50086890d6e1ac418480ef0656003400381610452089c41f83950cd216d42478a051c3a1bb44e887b109da0f1c1f980a9037207ec019816d1061123e113841f215a1a4c2ac90d6872b018414e81d107290e6e0c282f5065600340038161069616721caca051316001c00587a90f4a0d844e880e301622a3c8054361800e08a40058360871b03bc17a818506560034003816100c21a3c3448ed3121216ec14e436185b20b6c17e80da8697003468686b906690cae55b884712850bd6006800704520bd41ad8159067d0bd607783d905cf08a419d42b78b6205d214dc48f0d6d0616077800d000e08a40c2826982c21e3c0ac41f78d121adc28a8cfe838b07dc11481c5203d07de11482bd058645ca0fad397270640b20e2c2bf207d06160c281f714ba03bc17a876d056e287452f83950f6e07142db8229067e28244c983bd042e1a3411390c1215642dc863832b03ea06040c1897906960b9c5c18869053609a44e289ad118e1aac368434b845202a415e89db07ba387416b82fd148602b449a42e784520cfc504899300c21a3c006900511d6290c9268b0303a2069486541f58b6e0ef43af90a906f217bc43290c9106a481c0fa42b784520cfc33e41f784520cfc50482e7030a03bc1a582b70eda07da15bc75304520cfc504868f14be0d844f9873b0e4a0ada1b0ca5f132608a419f8a090266255c3a98a1d0d1e00340058d691016293c39c81b312f21c8c0c1911a86970b9c0c28a1d132603bc006800b05ea1db41a5880b0366235c4bc434b94be1d4c347836113e50bd6114833f03ee2822173c993030a28741de821701de1a241f98403068a011452e834b12ae0e344f9835f135a0b9c1cd8391072a271452f86cb0d650b9e11482e705ea276c3848a5a8737167c3dc8227179a23dc6438322871b08a419f830f0696255c0228a5d030a03bc3478a09108e07dc3b68a5f06c31cec77a434b808a29740c280ef0d1e08a41ad8361141227cc0fb876d14be1cec39290cf056f0ccc8ba41f7943a264c0068229001629640de818921520ccc87c418581de1dbc52f81f7030a16e44238957056e01141b085de856f07dc077876f14be06142dc884712ae1c7c56989f30e56359c52741858c76264c07783d30eee29640c286310ede297c301875f06962974022819f14120f0c1c689f307360d1c15b438d87461f221a5c63b03ee264c07783d30eee29640c286310ede297c301875f0b72282442383c30696255c3a182b7071a0e6c3e489f2856f1edc10b82290f16240c4878b83179a07e417180a9056e14823a1c7b7042e08a41b0836513e626b41cd878b1206243c5c18bcd03f20b9c17680a913b6152c4e2473586664e5a33ec8470fb6255a31dd39703ee16e453c45df94ba1c944f941f7932603bc1e9877714b206143b78a5f0b72177c504871f03ed06160c0818507020e9c4bc41f7878618c4301875f03ee1e1c41745df844e42ac34990ce8b7308a419f4521850625c44ed449193ca1d0c4f043cb944e1d0c511437ba2121594885434386f621a211bc5650ad2430a077c999001a001c114822701de08dc2b2834302c205641ad8abd079612444af8521229a470484683130b0727f43a189f88a430034003899901de08dc1a1816102b20d6c346868f157a1e140ce83350d1e001c006853f010e13f622d93d48923266407782370686001c006815902c20d6c55e868d0d1e3c6a1e5c68d0d1e2bac3bf43438aca15bc030868f001a08a4005868d044e0cfc85590c121960e646bf8e711a1a14fc2ef8377215243242db85ab008a0cd4421877f20a6398c1b6801b24ce071c7df90050846244a11bc0ef13321a3c00382290d1a1a241a1833f046e10ec1cc8377008a07149ba897487331d0c3a38a1286ef29cc3a48a0e846f08a419f90c7046e2adc50987430fb6283a1a1c0ef0d1e0034003868d0c4605840ac835b157a1dfc3c285b715f60d0c4f2874315d627821a1c22922da462c030868d0d120afc15e91b120721c0c27184d10962136c14e91ad02e611bc8448cdb1f1103be4cc868f001a001c114868d0d1203bc1a1862302c205644ed835b157a1dfc3c28a1d15f6) (q (ReplayFast.packedGroup 6 0x3bc1c683df011a18c414182e3032e06641d58d7f030208a43af81fd018e035c19c87b117921bb42dd8ac9043603fc10e895681ff0d5423f80ff138a28744ed839107720a3c1a1447f941226f44ff89d1141a282c4948a0707220eec31585ff0a0a307a10ec94d08fe1cd42ce421b843a086a2c4c0ef071a0eac042806103ae0a742c483df0d1216ac3d1c7b10b6b1bb43584589810a01840eb829d0b1216d23c3c6ed0f61086e10d891a8e230234077800d000e21b4384c78f02b918c61da821887570eac2c4c08500c2075c31d43ab81de16241d5879115810eae1d585890d1e03bc3848203011a021403081d7053a1ec416782830f261cec39c85a918350eae2c4868f01de1c24101808d03ae18c43d882cf05060ecc1d5873a8c631a2407787090406023431885d90d65162611480ef0e12080c04681fd067216241bb45d98d1e1a343658305064e1dfa2c4c227064616222ddc22914ba199450745898b12075c344808500c20a742dd85b10d6116ee38480ef03ae080c3448229011a07f419c87b10b760864003843d1afe0214030829d0f0e0c6e18d87a28b1303bc384820303ae1ec42c48b9a86371ea42ec42cf800e002c3468689059e0c6a2ddc68d0d1216ec1da8283059e1c42384c08500c2075c14e80ef0e1221b442b814b105d215e077870910da0f7c046800d108b001c114883f8676057241ac2c705864e5a418c6f51522252a417c689000e00343ddc15d1a6a16cc0ba478f84524e7a384c0ef010a075c0468229273e19f61bb80610c773b4c14e41d7811a03bc34782290d1a19a4321864f0e121df41e883a90702080419c863706ed023604280ef00c20114046835b03ae16c414e864f06ed075e04683650cf9057e0eb892112162512046c63b01de0fcc00683fb1b1e1c240468359010a01840af46b98d2641d231dc08501de01843dd86b90f220d8c31d85a90c9e0a7235cc22706461e3c022808501de01841b586b902bf057c14e480b8d9233fa3ddc0450e861e3e02283590f1e0dda394c6c90d61176652e8a4f13e61ca42ec90908f1f0034003835902ba01141af8d7f07e6021407780610c9e1ec4436829d17921e3c2d483630f461ea452e8a4f13e61ca408f90908f5303fc50789e7140e1ca408f909b0ade415a3d1c95712ba1d1c4a6478f81de193c1f98689008a4d943d8478b8d12001c21e82290cc91e1e2d486b08e871a2435b47098d1e1a34321864f0f091bd62ec884512a91ae61148201067d19f634480450d6d19d62d486b682bf0114344815e8ccb07ec119463b87f60fcc347868d0efe1df40d68380810b1c540424633844e4df207ac68f0d1a1dfc1e880f482db0e3431240f58d1e001c114800b0d1a1dfc3be81ad1566363c06e83fd05b1021607780f502da011433c868d010a18cc36986378f221d72319c68f0d1a1b3c3bf877d07a206b49bb46318d1e1a341ce83010efe0ecc141408582da011433c86030eb9020e04180851385184618a86b48c071a349ab4601862625aa1c6c68f0d1a06640cb878482db03d4077816d071a0dda1ccc2a115350e3611483d71bd10dde1cc837714b905b6344838d01ea03bc006800719fe177c0ae89510cd608a434682270d121ac428486f9046e05b410983f307ea0a321ccc39914c21d1450445df87ae1ffa11bc22907b608da0b6c00700161a240b680dc80a726cc4908945134e26bc2cf80528b830c5436a45bb801a002c3b6876f037514864b389bb0232251a042c083010a259a1c6c5170d61020e041807f0719020e48e808312e5014e10e8052894f002c1e3c6790cd6108c05142198d1e1a340cc8218871b24bc042c6f5010a248a1a5c3010f9d0bf64918043128d01761148227060e017414642f9808a1a241fe88610d6909a643081f68433065c3c1413786ca07da07ac66b01de4d2438780f481ff04dc2ce40f581ea011434484590d6103d633580ef26921b6c1ef800d04521d7c19d871305fa123c38f82691df6023405484d101fe0a0c1a58793094e1a242788229044e143c35a828d006603d4463868d0da503d61c680f51272247449e8931125a1eec10c861117ca18cc2c7867481eb03d44be8a6d148e28cc3088be50f6e21c2134c66b01de4d241ef871305fa08a4344868d05f2141c28793a70dfa1ad417d82d703fa09a217cc66b01de4d2424783df0e261a341e382f905061e4c36842f985f20c04219850909e9129e566851a878f19ac07783c72691123e38986790d1a1a243ae8d1b176a0d2c28482fb0df90f1e389839b8d1a1b5217ec68d0d12143417e80c50df90bf6114868d0d12143417e86fc872b222c300866481ff1344003800b059e03fc06e438d94b624d452f921112f223544538be486971c4c11482270d122ed43588463051909a60038229044e1a2435a828d0fb6019209cc9d10272261a11bc2fb05b102b60568987015e247a056c0b1015a24920dcc229044e42f4858826d1ec1061628c80070b8105b628486b081df03bc0068007045209a40b680ef001a0614686876d09461a3438a86d0832b1a34283850b0da10616114833f0d12001c0b692bf030a03bc005868d044e08cc0fd898b037206542b28237069628141c680db01c6144c28c80fb11850e361149007057a02b44e8892907ba0bf617e82d6869708a419f80070016387428689d101b2) (ReplayFast.packedGroup 6 0x1b2c344806106aa0b7c10686b086ab027c114800b000e036c16d80ad060a1b2c1aa83b98bce40fa1aac3050d9602140308647053a0d54367851a86ab018404283050c8e0a7436584630a1e0d541f987b086ab021418a835519fd0e4606d84e315950c1603082b3053a1c54159830502e10d2e347868d0efa2b543bf43058d1a108c3684171813e018434780070452002c3468689060a1b3436782b302e20e441a5829d032a036c37e8ac30a950e461a58390871b02142d1838c85670214347868d0c7a23620b8c34b060a1b3c1c681710d121b3435a4171844e0c14367868f0d1a05c41808abf0efe0acc1f887b087230c1436780610d1e1a34181851303c22afc14e436b86d62dc21c6c08500c21a3c346850f07ce236414e434b860a1b341c68084860b0d2c36583050ef207841f88390875741ec54d907e87231a34347877f157e2ad21a5c09f010a1a3c006800b0d1a1a2436883b30ca20fd41a5863d0c8e1e141c081b51826106a056c0ad132224c405589d68433001c006815700160364114822703720e4410c901a872302b43058991026628121a5c08500c20d2c14e838d8b4a168c5b8434b8c061a3c344868d0da20ecc32880850602100c65781f684d34144349901a84332b6479f40ff81fe1b4204fc09f010a19240308219053a144c28b851907562dc210ccec9010903fe11383b3091503be11386b92145027e10c80850c92018404f85a7053a0534077800700161a2435881f70a161c4c21c82370b02037407f4219810a027c0a687da813f027c07780850c9201843448269071a08646fc834b07220a74380864926910d2e1ef86490b4a1ec434188988433086407780850c92053c1a58391072b011465743918d121c54358434b810a027c3248219029e0ed407780610e620794005834b274e028a1a5c6890d961ac2134c09f0c4a086604f80ef04320214030868f0d1a077c69687830a46105a04fc0ef001609a4050809f0d9a0aae1a582aa86d7011430843398d1e089c39c832284b7096c07042ab800e0ce2134c2ab04d2001c077833980ca08a4113868916e2011429c42ab81de021432480610556168414e8511082d0aae077841884d30214324840304d20a6407782f7010a32bc00380650d124e92134c0ef0d120aac1348301060a1ad2155c0ef010a192417b822706460aaa17bc08500c21a343c88363259a1b4c2d08a8a8557270417e800700ca14847a44269800e03bc03280850c921a3c114868d044e1a2432881e107e20fec3cb828d0efe1e0c1348caf0e8509a604283630f6213d4222420d8b4a011431b41d7862a1b4a07ac2271f6a41b4150907e81df02143248061001a002c34685a3053a1454287839101de03d40eb820d03761b540b881f6841b03d407780850c9201842d1829d0a2a0e44346800b05be143c3478007044e08346c787851df6230c06e420d8c9201842d1829d07fa0fec106826883af03bc03081df0c62079207ac0850d1a018432485a3053a143c28a86eb01e905b6295928e81eb021432480610b460a7428785150d1a1b54030808505be1a3434486490b460a7428a86f901ea03bc1c8868f0766194418081f681df0214346800b00c219242d1829d0a1e145405086d102da002c042864900c2168c14e850f01460aac28a868d0da202841d8807b07222b2419c81d7029a086c27882df01de001c1ef876d05060dac17b82110152037411b86db077211442e28a6b12b6291c1ca8a3a88a3086c49d891b126224bc1cac59f0c5a0e521dcc9370b8a298a17bc3df0d1a1924114868903fa152c37e87b085d70bac17b8924875701141aa80848723011404280610c92168c14e850f0a2a0d563018cae8673021403086490b460a742878515044e180c191431b8dea20c44b5420d8b46118c14e41d7810a192403085a3053a11442c340ff810a1924347868d041a21b44168d7881df02141148155067d014e4d48cbf00a502360038689099e10e2042c08500c2075c14e808d01de083c07f417da36605f48a442b78d124e8a107c00d000e1a243c787ba81ff03bc07f865903ae083c1eb80850cf9087650289d10dc6284a07fc1d701de08741c683df0f6203bc10e838d07be023407f83b105060c0410c86cb010a01840eb829d0d120adc2d786b4856f03bc10e838d07be023407f83b105060c0410c86cb17690876042806103ae0a7404680ef001a001c10e82b70b5e0c6c3c7815d10da0dda18dc08500c2075c14e82b70b5216bc04680ff044e087495c80ef0452080c0fe833906362f243d88376856f001c10e808d01de003411482b703fe20fa15bc0ff011a001c10e83ab01de1a2421d8391018e019418a820303ae1ad43c385d8843b021403081d7053a16c410e41758d1205d207fc08500c2075c14e868901fe0d542d982b686ab003407780ff03fe023442240ff810a01840eb829d000e1a2407f8453087503fe07f808500c2075c14e808d0d1e089c1aa85b10b5e16a418d8323063a1e4c39c431b84520234077839104060ce46bf868f0e7a0c6a1aac08500c2075c14e8ed106a90e461d581d7010a003400584e70bde24fa1aac0ef06aa02343c7837686ab075c07783ab0d120f7c3d143438b661a2414d421d810a01840eb8093053903fe042806103ae0a744bf80ef071a1c44042806103ae0a742c485a90b5e)))) (q (q (ReplayFast.packedGroup 6 0x1be20fcc6fb0a161c0a0fbc05302e21a34344870f0df207d628386d481eb027c042800d001618f407a40ef879e1c0a074c2b307520832053c0bb00a501fe2858b7080a70214030868900fe2144053835901d2014c159829d0b461ada029c0e9014e100c11483f305b201fc1ad835907f602144288171013e0184003800b0d1a1a2402980ef0d6e0b7c0718b4d139505b64f786e3139d03be11482d902e2027c0428061001a001c005868d01de038c4e5810925920fac04c83e701eb1f0410640ef80c203ba029c0a700fe0d6404288511016027c00380a7080608a41f982d90016036403f835906b6018c07483fb010a478442880610d121d7c35b82df0b4602b414e863d041a0e040c0805301ea07d426140f5844e3ccc3498f4081d3029c03f8359010a21440fb40a7810a01fc8f08229014e0fd419d40a781ea0184346868f00fe0a0c1e6877f0f0a08341ea808510a205c404f868902da03a40f285ef03f21b54053851906061adc43080f909d622c421141f98d1207e20b6c85100c200340058689036605b420d81f987ce1ca20b6c16d04b6111207ac07f04520fc419d40e18452032416d407f80c2021403f82df01c2105a079c229044e0bec14683f305b103be16f874281c3021403f806105be141c46f407f82e2027c04280610d1e0034003822900161a34113868900fe0b6c1b080db07e20fcc1fa83cf07ba2b0c18f820d0f0a0c0c041829d088a169413485ed10a61ca4030829d0b4e0c6c003800b014a043407783eb04ce08a407a83aa810714644e4407f82e2027c003800b01c6020c0c080e105160b944dc898713ae27444928217078618e427c82ef03f220cc5c18b8901e601fc4b482ed0592273c1cb83471bfa21a2176c9d1130e0034003815712920c2c09982a120050b96070809f0016001c07181f485930eb4319428b81063c3c005809f000e038c04280610d120a2c1068303080d07d60fa82f08517002c04f800701c6020c070818106fa0bb41a2804505ca0b24319830b051607d634981f48517002c04f800701c600340ab830b02e226e44c389d713a20a2c4f089490c721ee40998349053e400a185c22720290b9617680450016027c00380e301c2089c172901d05e21c9c4f042e585da011407080830016027c00380e302e207144dc898713ae274414589e1119a0e5c31c87b906ca0d244a442c98016027c00380e302e2273c4f7898913ce26ec4fc82f1042e0f0c31c82e50f72461c4198b8310b621a41cf829f13f60b243b786e313f90bb607080830016027c00380e302e22b4c193830705d90bc6114822706aa406a0fac22903ea4142176c227202a071446689ce81c3020c787800b013e001c0718171010a018434480ad092e0714211898713ae10e41e183030c8e0834145835305da2b4c193834b06160d1c3f580e085db002c04f800701c607140428061015a0c0c32389e5008a1d144f0428b82e226e417182ed05e20c9c4ce89df051620521a9c9b9044e0e5c191834a81c3027c4c38639042e02143af87d10d422792041c00b013e001c071808500c21a24041820d071a038405693c1060638c420340e1871a020c106800b013e001c0718171010a018400682270d1240540e2900d205a26e44c389d303120a844ee8fa31c62108c07085f3087214541a9438d8106002c04f800701c60e341dc800b013e001c07181710d1a40fc0e2900d0a0a261c0c489dd0eda1b4a282ca2113a61b8450c438d810a0e543448061010a020c106809f015a1ac4181c5a30a2e0a72106c0850d1e1a3431e93928107027c0b8868d041a1b54005800701c6089c57e80a5278202b40418fa90d263e82106c20d010a0c0c32382b30d92179a181c20d0606002c04f800701c602140308689071a0a742d184078872108a1c6c5112636179a181c09f010a0034003800b0d1a1a242038481090a178c3bb82690bce144454342698b4e055c2c2420d841a001c181800b013e038c0428269015a144c1c682b306fd0e36005800701c609a405683a907020fd467581088697273c4f780b113110836003800b013e038c0b8868d0daa2bf405293c104190c0e0b8809f06960ff41d483a7071a0c0a1a5c085013e05c41c083f307ea2b4c1a54269844e09a227ac69320a10d2e2d1800b000e038c2af80610d1a214c18184870a1e0f9c208829d08ea18841a580ad0216017c18d908e8697403c8258b39209d0c0e005800701c602943f0820d815a020c7d34171813e0214030868f001a001c005868d02e20834181809b012e0d2c16f85a30a2e0a7431e864705661e140da83b307020f3c0718b4d0215125e4c58a0501622742211ceef038a275a1a5c171041a026c20b420d82e20214003800b0d12083433485a50b4e168c03284230d6e1ac418a86cb0d9a0fcc05087b1069511461148f37057e3cd2211c085041a0c163448700841b05c414c809f010a157c030868f000e08a4005868d0d120c14365820d0722108c15a854b07ba2d2c1e7879109620b7c32287850d061ad42db849704ce114427a84c50a0a12fc349919c8a0b1a4c8e644f584524e5c25f847f8d264602228c229044e11442629397097e44f2228c22722aa12fc8a04423810a018434686890dfa1bec16f81d11a36141c3014355a0260afc80841f5a06e0afc81441c5838a07d2106c085060a) (q (ReplayFast.packedGroup 6 0x15e40128209010d1c3e28c80dc8e0f044492c470180e21da237fc6670cd2157237ac55308460a74241862d0012150a375c6c30902120c26484228d17014c4da467da70e413a225c54f0896104a30cc68b04de19f426986188d171a04342868b0836153c2a9841708921b8414e854309a6001421e40df81be058230dc1130dd6143c208844b156214f219ac61b0dfd0cbe19a832e8de700943df46eb8c2a186c29e46e18a9e108a36ed18b22260dd48da41d38382074a365c5570e3614ea35cc0c701a60192356c2471d6a4c32341c5a114e11a062bb85710be61a0422484168d0315dc2b885f314ee106a33ec26f084611f2337c2df240103ae07580908cb3185c39c44ab8aa612aa328c6730cf2157431cc44908310f262f9855315560f2420b4637889a349a1aac2bf06a918ce54a8d0f086a349a24fca97021a37641fa8d76892b014c34b8dba88eb1afc24f8495150e11d2318c0530d2e1982215c6bf0442126c137844508fa10ac3e6462d8c7a191423e462b80ea294a30cc8d30539184638d8b5a8c17155c1b146078952234a302cbe10c06128c30246038e3a0a7419a85790a8508fe5ea857b0d0e08fa229c697257e114c21d40f1802e00640088f4481ab172c1ba80d501e222943cf884b269a1c0a2ffc7ad05ae1c0a211c5dd084517ce24f8a8486ab0ccc1aa8cc089ab41a400c8fb086ab35943a842af89aa1b0c34b8b9b14fa1c342f988db06aa1dac15786d10006125424f8d4308a7114c14e45f389aa1b0c10b864126e6000c94345ef89360fda2f1c44d05dd176603a849b1552052420d931514f61572179c0e705e50e8620c81e3082d0c0618083a08ba721ec4528dc68b8b01d444f81c309b618544648581041217d22ddc565118116d664185a905390d2e017834a8b3f004c2cec5650a8e33c22c4c4bb09dd14a62b285288b0f4ec4363855f13b116161e788a88b030094071409b813635622a5c07301c511e6289810687ef1aec61742a5857a0cb20c5c8ad036606f430c88a081d70014004849d2482480415280eb10ba062c8fe844909ae134c629829c854b00141fb868508f21bca0b1c68500120a940b19201093a38b429c86dc82c709a40b187cd20da4524230843f0d0a00242b285290a9630ec791454b802e238a223c4c110f1058e3428269000a0024960906d22920a9434a8699229e44e4303856f0666405429c8fcb1942005c4718c4318c220f421f8163088e3db229cc009248248047168523990616a4290c4d9053914162258571087513fe24e889e89f3005400c8f2689a3006c84544c3895e470c2e691b6895f17242e591bc892f12c4058448f8b924aea223cadf263904b6684880702590ae6257804185722b440208b608847174c14e440580a61a6c67e43eb805a4edc0b043db8b52111a1d6c3d70e410eae4118fda873f1aec14e84a30e1e1b421a5c61323fa0d2a1cbc02f0d3e0e56404844f147d0e463068ce4871b2dec1b1438585c2108a047c071011d0e061ab89b081db043c076413b8cd604ea1bec6bb27690abe34382ae8287050c123425b8a8a096a1aac6c508090d4e0888384869700bc340416f8b2605ba1a4c027181d0d1e34a870084af095c17643458e3a20aa18fc5ab10850c2e087866e843f01d410f4079804601e2181c69526c90bde31f93c884f71a6413d42ef89c22a7a176c61512ed0b962d4882885a71a6473642b38d3a0b4a157c6c30ee50a2e0878158848733ac25682af09fe2cdc35692c50287090c20d8143082d09a6002820d8d2e292209ec0050012038c06d813d145a37620fcc5a5053900f6455803d0fad04f6002800914ae377a058c00500120b54071403d802a004c836803d007f0014207403d9146159c009907b002647b497391f5000a00242138429007e00f4258824d027a0ad40f380b101c63fea0fbc6150c7e11c42f88113279105c61ed83d502ad03d6003868900ca038437886b081d308a4074409f99da118404f40e9879e30b2053c31d0e79027e39886b6810b1914323870280a7014c042809f0c7a2a3204fc05302e20bda029c0e9014e014c04f80850d1a1a2407a81f703f21c3410b40f5841a0212074c0e9014e014c04f808500c20034003822900161a3434486470f4e1e341ca80f508060fec1b2828b02ae0a7413485a110a637e417640f5810a014c32386890e0203d212dc25b0b861c8c4fc40f580c2123c14e40e9814e014c04f80850d1e0034003868905ca03d407486470eee0acc3c685a10b4a168c0ab854105db16d42c240e9814e021404f805305ca03a418281f980c2001c005868d0d120a7417681f901df08a407742ed89a22c041c840f585ca029c029809f010a0184003822900161a3434485a706ca0acc749839101d2200437d80ef879e1c1a074c0850d1a1a2432280e901de03d2159c0a700a6027c04280610c8e1e9c159829c85cb021417281f7041b0c1402941f7841a01840fb829c85cb02141068061013e014c05387a705660c1414e42c98a821612159c28b0806123a145c6790ffe018400680070452002c346848f06ca055c13486830b0d09a616f85a306060a742c380db0a2a0b5c76040a780a602140308689014e0b7c1348647101d09a60308085014e168c14e868d00160b7c28a80070d12014c04f8a570dfa2ee4247425b8e56170a10bc6450c8e) (ReplayFast.packedGroup 6 0x120c242860100a608a42cd87670eca0dd487c8391077a192c37b831909b6403415e89e30d9e26e21dec9cd14e90e4602982a125c60eaa1bfc601220e172c8c7431980a61eaa116c68d00161214029800d000e08a456e937309a6071416d89dd13a61d9c3d589e483071a34030800b00de121416f864525560dfa092c06f011a1804029832522261b748d785cb143d0236347800d00161a34486854280df180402983250d1e0034037822d024a060c04685cf0632444c1f4918a86331a3c00685410b42014c03082290812197c9a881c505b627944ee876713a502360378183024a08b43008053064a01841148797143e1b741de82df07220234266831887231804092879700de01841de82df07220dfa1dec22d00a60c940378183143e1b741c88061000e114a1c8c06f03060494116860100a60c94347800d045219142a18797143e1b7426f84dd0633071416d89dc8307014c030863f0bed0496116805300c246b4092861f0bee060a116c06f00a60184347800d045a173c32282df0bee15042d087d5053908b603784b10c02014c19285bf024a1e5c11683e908de463c446889123ea48dc2938ca5084908b6300812500de12c42779116824b014c2df8325222a04942618a1e8307014c192868f045245bc8d6812517aa432419f833313fd0496300911506ea463208fc053064a289451b841f0db9046650c8a4d0ec6292a037c05300c20034113831900de452c3c185bf0bee18f433493b10ca901be18c806f0c02014c1928061000e1a2423485bf0f2e1de450f8a45002a046452c843d0dba12ec259841f1462116422e829d023e299c312897b024a26540c18209205a0fa48064183845208cc19f81fb14150496006800703ce060c06f9117249242a208fc7770c021e5c52c8053064a287c00680070f6e1d8c534864f132a037c1de817912b2164c0b28abb219642a43048e3a8237018420c841b0b46208208cc6010f2e01843d18777023627d408f811912f6214c1fe83fb076221844e3822d135d04660298325045204644ac8e3f029a4b5427d836521f209b44d7411f93ea1a3c528873d0e7e047c0928ac70c4a250208dc053064a287c3008061044e0e4420c841b14a2168c287829d0c8e29a43b18a670c4a1ccc4bd8555023625621c8c05300c2001c34485590fba299c3b18a690c8e0a741c8888488d30c64300868f001a089c018854f0aae0c8c32a87790a861ddc3c6878713ea27bc3b3846913fa27b432384a30d05195611383230c02014c1928061001a001c2fb86430c7a037c0bc8597069e26244f9894b026a42a41ba90c0869f166c300834f06ea1e141c4459b80a6089c2cd4597844e0c8c0068007001627a44c68a1d013a04d4279d053152642aa037c60100a60c94030800d044e3da47be8f8b07d20dd42df85f70c7a4ec432a806e863318040298325063213cc2cb87830f261e5c50f831909e6165c3c187930c02014c1928797148a1ea41f4918f266a014c3448a5910121e9c36e47a9948a1e4c34491170b16157c40491130f4f107c2308a308f47180411383230f1a27d43cbc5c70b9a445a3c9c6010d1e003411380310d8e150c3bb83230f0e1e344fa89ef0ece11a44fe89ed0c8e13f419a478d8eee180402983250626464c1f4911a8f0f18040298325143e27a42e687858626446a3c1c60100a60c940068227222a46341ba8a1f09861b1c84583230f0646ea2cbc31909e61804029832500c2003411385bf0bee190c31e861f27620c8c3be8597222a4634845888723751e0e18989e88efb089c1918053064a1b740be89e88b2f4d843008053064a165c1ba876f8d26446a2cbc2270646001c0058a1913d212ec65d898501c513ce300805300c208a4113868921d244fc8a591390b2e1de42e685bf0bee187c8a487d70c521f4c480914f109a022a18cc053064a01840068227063213cc2df863d0c3e4ec43b7877d227e41b48a48597002e28647e584bb202a1dfe2568e048efb006c1b847798c02014c192822721d244fc1f4914a89e718040298325044e1dbc3bb801b09e643a23bbc60100a60c9483083e920fd1dbe11384d12295116e34686890e060e1218cc05300c21a3c00685f7063200c436385430a9e1a0c22d84170a22346a18cc06100a617dc30083250ede44548c684c306311dbe113876f21d2006c830476f8c02014c192822707d244fc3b6c01b20fd1806029822722a6180400d90928ae71a3c0068007033a15cc3b5c0cb02b1180602986011fd21dac8e184ad083612842a291bd00a638ec88e476b80a6089c8a9868f001a00c42ab876c8c03014c88e822722a6018403d876b2126077c0e0876f1a1e472419186008edf002c3b787738bb21da23b7c053098616fc4bd476d8d2647223b5c0530ed6447424387cb0fde47ec849476b844e465415091528c231a741148610835f12ec0d742158ad2001400491f525ce47b421484b104291cd602d8449890e1514236928b03e110de100829c847f00b4088857b04b210dc11f86870892190c538853e8e5715ec088802d01bd1c1e0bf817906b61c1a394c07114c91c9e089929f08011c8e28a87cc8b231afc4a781490b221b52290c6bf2765132e26585208a7314e48fb45918766164230cc619058e0b0c8b34619a0460afc818444b88961862390c6db102e0b1c64847118222))) (q (ReplayFast.packedGroup 6 0x17e43d6809d062e05ba04ec00700ca003400581f506de14ac04e800700ca0dbc10d82fd051e4e5c8c78a7f2181086e51c8749145d07d610d89d1140225344ff8a1312522834281834d07760e3c36f9274834b03242fc805307e601141ac84530ae21eb41bb416f800e01944f389eb1296249c021836e81a31a240d293ab0d121a3c2fc80c902de0d641af81f5001a150c03785eb0a7e0674003843b00c2089c273829d0aa203441b7827281a3114c1fd806f00c2003400580d082df069400685f90d1e150c03785eb033a0324344800708760adc03286b10a1a05ba0d2c0c9000e17e434680450d560694283850d00ca17020fac5f901921a3401982bb008a1aac0d2831503e90aee00685f90d1e150c03785eb033a1a24003843b0d62142c0b7c70d09c90326114833f0bf215cc2c980c701921434054800700d21a2421d82290d6e05bc26681a50cca011e4d68957008e28ba0d2c0610d1e00340ce81a482df0c641148f5d1eae0e4c1148f571eb201bc0c0836f13422744504898b0ad60d4415d86a702dd164e2b9800700d217e4344815f0d6e1ad4307850b00de018411382050b2515ce00380690ae6057c34485f90f9e142c2dc86b70c1e0184113864d0b270a743ab836f064609ca2b9c689000e17e421d80530d1a14344b0810b102a0fd41fe83830ae213b43d686fa8ae301bc006800b0c7e19340de4555a45206f2259c06f001a002c0d983e1096514ae4ea89490086249227dd2290fcd1336459894c86df08a41b744b383b20a0a068c6b911720342238c33320a511a622983cd033d0386114822705f60384022828c881315c4204445380a60fcc1fd838287d34eac14e43af875e0ce20b6c16d13f90f2e0ae85df0e850ef637687aa80bb017435b4391800e002c285870e869f192c3d5431f801a001c1148cad067d0c66423832b12ad0bde18184ec85cb497c127423989120dda04ec09d142a010c495422d84521c8433e41df92fe0a720cec68f001a39e20c1c3e90dc604920b8c00d000e08a4346868905b605c43d941359b3a055a08cc5e7015a3cfa065c15f1e6102363aa8a0480df014c19280610d1e0034005868d0d1201bc0468119056a0e440ef81c50196120437e87030a22190477d829d0bea060c0ce85730a7e15442cb40cb8232077c0e28391011a01bc029832500c21a3c00680070452002c113863f05ee17d4375853f033a15442b980cb0646165c1a789f31296262409a90b721820af480241df82320ad4046806f00a60184347800d047217d417284cb033a089c1c8808d00c2014c08c82b5047217d403782e509960034347853f0aa20c8c11682f7064a001c00583190d72031c39481df063e285c50a809d125627a444e896e863f01841c8808d00a6046415a82390bea01bc17284cb05ee1ca40ef8227001a1a3c29f855106460d3c1d589ed12d60204493431987220234030805302320ad411c85f500de0b94265800d0d1e14fc2d584db0f56001c1148159023d0b961c8800d0d1e0234030805302320ad411c85f50a7e01bc3468add064a001c005848101ba060c1728513142a286450e829d083e15443be4239800e002c541411980a6023408c80610c7a17d4295868f001a00c208cc053064a04644e9808d00de0184347800d04720c6431f8ae70bea06960d2829c863301bc005868d166508e602983250232274c046806f00c21a3c006800b0d1a1a2411c86410dee335c37785f5090214fc17286b08473014c19281190796287208cc08d00de08a4005868d06320e441de84810306190c11c81190c46047e19f83768233002c037868d0902180418f86a90d92001c344843d00a60c9408c80530dba0fa43b1811f14bd0fa6530841f14710c7e046800b00de1a3424081830c8619ac00386890452089c37c82db06c2036c1f883d510b226943698045011a1804030800d044e1ccc18f871706360e2483f4239877a002c037868d09020c642cd8601044e27941f4876313c61b3c39989b90472273a1dec39106320234037860100a60184347800d0c7e0bdc2fa853f077a27943b189e307d216ac398829d0a1614821f4c39113b60c6424843bd80a60234037863f001a1a3c03085f50a7e08b4573829d033a16ac070c0070d121ac435b86f101e60384032439180c2023431e868f00a60e4218cc08d06321a3c03080530c820e462fa800d06ff14ac0184319811a018402986410bea01bc347800d00161a3429f81830902105c116c00b0d1a14242da418380a6023403085f5001a1a3c29f806f08e20b942f98053000e1a24046800d0d1e14fc4c086dd044e1544191834f271104964eb89db083e2752046c06f0c02014c192808d030608b4092837f143e296418c83750aca463a18cc053064a0dfc50f859b00de1a340058483090a1804114910721f20e444e386cf14ce1d8c534864b0dee0c644ee84db057a40321bfc053064a1804037808d0d1a002c2418485044e0dfc1de83e9056a1bdc5138761144a1b3c4df845321d20a842568fc488a708a411385cb106e45348b8884923da08c412643e9877a01bc046837f0d1a002c242860100a60c9411489d307d2172c8b882bf057a46fc26d903c87d30ef4029832513a6060c50e806f011a0dfc300822d024a08a488b90f90ace0af415f90a9201a171488c43bd80de02341bf868d0016) (q (ReplayFast.packedGroup 6 0x89c0a780a680ff018402983f10f3a0144037807f040e024c14e407f80c2014c1f8879d00a201bc006800b00fe024c14e809f018e06ca04fc3f3013e359c1f8806f001a001c00583cd02c218f40da80c78cb64f9204fc06100a60fc43ce868f05e9024e34785ad05e901fe1fa83f300c208a4113828d00fe0a742d880c880ff0fcc334817e80af01bc1008053001a001c114800b01a10146030807f0b5e0a74029805700a21cc4037800d0016024c3218207070606ec20d84ad27c9024e028873100ae0184029807f0d5e16bc14e80ab0c421aa4022803900de00340058689013e0e0c141818b03661f7c9f283610562024c186409f80fe01842d7829d0156014439886210d5200e411483f51696031c04f80a105b602b41dc409f813e018403f85af053a1aa401c806f0216043404981d4813f01fc02886af0d12027a068c383067606f431e8160818f01bc029800d00160f4c0c540ab807201bc005868d26f5028e3448007007210e41b7808d1eb9028601c806f000e002c10280da81271a3404c80970da901fe9d4805080af01440378061001a002c1da83a9036606ec321887480a301bc0298061001a002c3ce83b5075206cc0dd86430c7500e60378061001a001c049807f008a014401c80a102ae183414e85a500ad0286051800700a200e403080a10c8a01fc2d2829d0a1a019428582f88147001c028803900c20284322807f0b4a0a7428680650a0e142c005868903ca0dac05140a180a200e403f8045012601bc006800700af1c24145405180fe018416f8051091100e62fc807f0b66018401c829d00a315c406383a702ad00e602b800702ea143403385070a1613c4049803300fe04c40378181001a1a340ca86d501a20ed460b830100f60edc0ff862302c20f6402880a114b629bc519899713be24e42c787b50c6a02ac01c842e81430bac38588dd0ff6226c07b892d126614bc4974057800e05d428680670a0e142c005868d044e02840ca86d50766015a0bacac700fd055e049806f001a002c100863f03690346283850b00fe014c34681950e624eca063c09300de014c0068007040215c40b083cd070501fe0ba807f01261a24063845501a219a433c806f02ae07f417b40f584b603d44f8416f8452147c80082bd20f9055e04980d100de001c2fc828a818f06740b780d1012600340038815018e055c3a18359056d067603f86690cf20344049806f001a001c0ce85a70aea01940d282b706b2055c0fe830509d906960688742833b0344049806f001a001c0ba83cb051505d603f80d102ea024a0b7c0d116e101fe049868901a20184037807f04020fa203fc0d100c205bc229857100fe0a720b7c0d100c21a240b7857107d105be06880610d1205bc32283e882f70fd41fe838282df024c0068007157a0582068c09300de0184006800705be1424068829d0402266c2b840d180c20b7c049806f001a001c2d88d35051607fc3ff8093000e003469a85a9044e03441ab83af063904e602983a30705034603082df001a001c0498d3500de16c4185828b03fe03441148bb9067503462d4868f0e7a024c037806105be001c2d8828b03fe003469a830b00a633fc2ca878f07f61e7404ec09d01a203d612d85c30e4a2952068c68f0e7a464c068849113b503461149175057a410204ec58313e5024e2dc809300c20b7c029868901a2099c04e86690b5e0ddc1de86b2813b0274049850900c20b7c029800700161a3434481d1053a0ddc31f864d033a15c402286a90bae1bec07a856f0ad20cac09c929300be2bbc06c822d233103d603080930a120744344868d05be0ddc354829d0ae21934029863f0bae1bec0ce80d1013a03d45068a1313a21b7c0dc90dd2702159486a40f58ae21934029863f0bae0674114874913ca29a41258233217e42ec85e84d309be171c30c40d18126018416f80f513421abc1bb850900a6018432581d101a21eb207ac09d00c2024c16f80f50c960ddc3a486af136d03d604e80930a12018416f805309120a741bb87470f5a26cc068c229044e0fcc1fa80f4813b024c284806105be014c1148227013a298432581d109121eb41de87ab07e60fd406889ad01eb119414640d184ce2ed204ec06101260b7c504805304521a34344879f013a03444d6837709121aa4326857114b6175c4ed86fb04961b7c8b940d180c2024c16f879f0d5e0dda04ec06101260b7c3cf863f0471024e04e80d106ca05ec049809c81a31d0c3ed809c819316cc3a1409d81a2027432583d301c102760688227045203240d2809d060e0a340378061001a002c07a863f0c9a06d41d3816f117207920b7c0d108d217e407a864d00a618fc2eb800b00de00340da8689013a1434064800708761a349078099158a1bec355837681eb02742868061053a034423485f91da20dda068c229034a0324113809d060e0a34068806f00a60034003800b0d1a05bc19f80f5050607d435c81bd0366095c21683b50dad07d62b883070452084c90782d7096503d60b7809d0a1a15c411481a50192089c183828d0d12001c2fc843b00de0cfc0fa80f50d620f84101821b8e1a13b20fac061013a14342b88ed1053905be04e80d100de014c006800b11fa06f412b841681c3014c3d6409d834a0324003806510c20fd402983fd070615c411485fb06120b8c18a80e101a2) (ReplayFast.packedGroup 6 0x1ad404c80e9102a057c1b78a051252274405784511e763cfc042808c8133025c03f8045157a13dc003806300d21a2401c843900de014c0308229040a152c2eb810d0bc20c6405180470cca1332031c09700fe01842d7829d0d52018c01c806f00a6001c005868d0d12081406d854b079e175c1b086411ba5018e0318098818b025c01c868d0d120f4c1e787030189018e03f80630d5201842d7829d012e00e40378053001a001c114800b0d1a1a2421e857d0c9218f43238217067e175c0da85e701c60e9c1c183f5021602b410c900b13062684099894480c7001c031806100fe16bc14e8097007201bc029800704521a3434488b10d520264102854b01fa0f3c2eb8bb105b1026603f86a900c216bc14e80ab012e00e4029868d0d1202641c183d3079e1be41c240c581560e1204cc0510d1a0e94369409780fe00e40378061001a001c005868d0d12025c24281bd01323b4c14e82050c9e192421e80c700d21aa406240c780fe025c04c8ed3008a0034037800b037a018414e8205040e06ec00386af0512019414181d9021102660058097007201fc022800701321abc355886105f60c1c06e868900721a3437e800b090a001c2034099801a01bc0058097037a1a3401c848500fe01140298061000e1a2404c829d0402081c102864f0c92067c21e80c50d5220540af836f1426282c4ff808d0ece3e6a062c03904521a3434486f905b6116a04cced300fd025e03f804500c2043404b8643053a083c0378097033201fc0308643053a16ac2d7809300a2001c06580c71a160314067823700ca057c04c40c780a201fc0498061012e01bc0cc8643053a032c2d585af0072014c0038227018e01a43ab86ab064622b418d85e72145031e028807f01260184086809700de0664321829d0d1a011406386ab03ad031e2d585af044e031c068c68f0452089c39f831b013203dc83e826d20ed032e01c868900a61a3406588ad0e05032e2d585af008a00e40038229044e342c06282cf00ca0a340af8099018f1d5c19140998d1e1cfc18d8f50812f018403f810d008a00e4037800d000e002c346868903660a2c04b819f0132031c32087030df21aac17f86a900d20a0c06881d90275031e030863b00fd0266030807f0c76025c030807f021a02ac32080070d1200e41b0843d0016038c22d409780de001c005800d036600e4028868d07e2031c06d80970132489a063c3f500de001c030807f021a0a2c01c80530d1a1a24063864107b20f7414e83190b5e1eac37e86ab259201a405680ca818f0fd4037800700c201fc086828b00721a2421e82290d1a031c1ea82db01a21be2086c63d03f1034603f86ab000e0c6435492c900d2057c05140c787ea002c006806f0366014401c868d018e02b49e181090133026436b40c78072024c03f806f00c2410422d85e510e9029e01c822720360bc480c90170972275a049c07f0e3e024c03f804502ee1d7204ec06f00c21a3c00685410bc207e429f4093808a06aa03fc22900fe0cfc030806f014e080414e807f02aa07f4028803900a61a2445685df0f1e05c41ab8675013901fe0538051007201bc0298061001a001c005868d00fe04c410081fd02ba0a742d08575115a05c40498199090a116a049c2270d1e1ce419180f5063605bc843407f8126029c03f806f0332385c0288053115a0ddc222831b01a1024e053807f0c860144113832307fe0ce203fc0a70126193c03f4093814e018414e8053115a024c1bb4097844e0ec404b848a814f01bc029800d0016031c0da81bd0bae0e9c1c183d3079a00e4344868d0e06001c00580e3014d031e06384450781034634782270e720c8c029884f08e2283c50889ff1426279c39287632149031e03780070516031c06885b906ee01bc029800d00161f1432081b30f5a0fc475b40d180de001c1458229067e034207bc227064600e40038689087a267c476817c81a301bc006800b01ee1a24347831900a2031c0378007051600e421e8053044e07641bb864107b61eb41f9831d0e76431c01c822709e64e22063c06f000e0a2c347800d0a7e031c2dc810d01a201bc0d18053001a002c920818a818f01bc003828b04520cfc029810d244e0fc4063410d80de003400580f783661f141bb40c79cea0dda04fc63d1169024e01c868f001a001c34485a1059101fe324837680a301fc02880e10c9e19040494051813e03dc02886490235014602880c706ed03de0638051013e03dc1bb40c7813e01fc028806f00c208a41738359018e0cfc100829d0b521d0a07bc649029d031e02980610d1e0fec1ab873d0f39027e03f8051018e027c0a7811b013d031e03f809300a218f404fc31f06ed024e0378053001a002c0da81bd076a0e0a03fc05100c201fc049809f053a032406340d180de001c114828b023d0326037800d001619041e981bc818f0fd41f9806f001a001c114800b018e0f340de863d05160cfa063c03900de0034003800b0d120ddc31e81bd0b0a038c32980a7838a27944f0874513a1027e049806100a60fc43ce8051007201bc006800b0cd2027c2d08551018e38c42f880a70379031e049806f013e168403083f100a2003400581e50366029e1e683d306ed027e030805307e21e741f980510d1e089c053409387ae01441ef837700c201bc103805307e21e741f980510d1e))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c45885371542033405f93c080c7001c408406188ae103a02fc165027d017638d8111005a263c3fe4057881210e2029c30314fa1d4c3a54051800e0242023c5571a1e1064243843f02a500e621f8d26801b1dec032400b8b5a16a40324007800e002c02380390a1e144c032800d0cf21dea01cc05d00721a34005804708c6014428d400b808e002c389805f0015011600889f68017011c01c806f000e08a4005868d0d12017402286b50a2e143c02982db01b6080c44486d480a7002c01c868d008e017434480450d6a143c240851700d2001c06e8384808b0174030804701e6014c28b804480a7015c4ef800d008e19ac01c806f0302014c003800b00c6249406e82130f5e261c05685e71176279202bc07f008e002c15a8039000e03741c8805680ff0ad4023803908660712022c0470d12146418386b1008a2182034c0470072001c3448ce480c30034023867925220da409b400d808e1c5400680578d1a011c34485170452089c35a86b1060e011414680518206020c02385130d1a03fa006c057008e003422c82aa801b00e402f822900de1bcc16d800d0bce015c030800700a201947c74051808e1a340284063808e001c1f983f512a22182006c0470cd6014c3d783df00190186113822900be00e403786f305b6015c02385e700c240d480d80631f4e0a8417e84591381018e253804680c300e402f822900de1bcc16d85e7044e018c0198057008e002c1cd93a7008a0a341fe83c700fe014c030868d044e1b4c399879d0e620794034831b057a421203fc22905b6011c34680510a55018e02b80470d1a018c028815e80c7015c02385bd00be08a401c806f0de60b6c03181ff001a0462031c22905b6011c335803900a61ebc2f38f8e801b015c0378053001a001c09a828a80af011c27e805700bb011c2888515082d015e02b8047011a19e4287805d00de00340058063037a11d403f40638452089c344806311ea1ad2046c057008e19e401c806f001a002c346848100fe06f4229817e80ff011c02e866b00a60184347800d06fe17c202fc0470cd600e4029868d0d12334202ec00d00ae001c023867901bd015e023867900ae0174201817e80bb01bc0ff81fd04520b5c01c80070d12053421e814b008e014c456805f00ba01fc813902b20421e842f38a4d0a2a060a03fc06f03fa052c0a6822903fe0b5c02988ad00be017403f8068810b159467b405d80ba4e0c4f2875913a101fe01c821d106a1d6a02ec039000e1a2421e804700161a3481f85e70a22120422d40578072053403781ff029607f4023822900ae017416b805f06ee061423185e700d240fc01c80070d1210f48d8803927060492034c22922e501760238105000e0a2469c4057808e19ac07040518a1e1b52023c06f00c20034023805100ae01a402e920502e610da02ec05d008e0184042886d03be19a4985807e810b014403480470fb60dda03fc06f00a6003400580c90c821632034c229067e011c02b806f00c20034005814b00d20fc41e681b30cb60792034c04706b60b9a02bc04700ae01a49489293068501a6023805706d208a419f805107e6114c034837680af0144006804700de018400380570b620a7410080de80af1a24023806100fe0fd41fe840300ae0a742d9829a80ff011c114822711ea2b1c3a1405f807201bc02982290d1a1a2410081ff0bfd01460288061008e169c14e863d0c920034037800b037a06d41d38ceb03c9014603080470b4e0a7431e864900a60034037800b037a175c031805d0072014445f80ac80a3018402385a7053a18f4324800d00de002c0de845302fe017403080470b4e0a7402f857d00721a2434686470c7a1924029800d00de002c0de85d70e0602ac053886f001a01bc03080470b4e0a74324800b0c7a06f422981b5074e1f2401c86890d1a191c02985d70e060174028868f0e7e206c65d80f502da414202fc047001a01bc03085a7053a1924005863d037a114c060405d808e00e4037805300c20034003800b00ba169c14e86490c7a152c2eb81bc80bb011c0378061001a001c02e85b1053a0814050805f01be05e202ec047007201bc030800700ba16cc14e82050a96188c3ed405d807201bc003800b00ba01fc10180e280ff01741ea83dd06ed017602e804700d20ddc1ad878f063d01a60378053001a002c45687ad0c8206f202ec04700de018402e820503bd017601c868900d2114c00380470016017406d406988a6011c01c806f00a6018400385b3053a08142a585d7157a0184023800d0e2d011e02882290d1a089c03f8045012e011c3558063051a1abc03488b903c21b4a034c227045201fc0228047012e018c146803911621aac030800b0d1a1a2407786fd00d20434242838480d301a401c80070d1210f403f80470d561a3404b80ef0dfa024c037806107a60f441e680c50bce0a2c18c829d0eae437a034c09700fe011402386ab0d1a01441ce86d280c7014c0bd4047812e024c03f805100720184003800b00c6021414e85a50b56023403480e3008d01a6046800700d201bc02983cf0bae04e40d180d0811b001c034806f00a6065c0d6879901a1011e003800d00fe0184042829d0b4a025c0228abd02ba16ac04e806300d200e441683190146011c3c584cc810b001c03180690d1200e421c809700fe01143468abd09ee) (q (ReplayFast.packedGroup 6 0x5ba0c5c205057a18740c582c51e4d062e0c5820581260904102871d231d081616286c502ba08742f48205045909067ed8093003203f2103c6c5040d08767c1826d043908e600c801b1f6508de00d8f1e846722ac44082299ac23294292421d9fba0bcc8d4416f830640fa049c09302de1b1434b8501041d05be049816f002a006c00c81451e3d05be049821d0a0205bc1578183207e1b1408f82bd0d2617f47fb416f8126087428082af045205bc116c6931f0a40dc0ef91aa84530514049421d8d2e024a0c5c0190315024e04986c5023e19ea103c49b030f1c34461814e8127081c0498019002a0b1479440938126081c0c3418b85423b520c3c69523363fb4150818b00ea061a0c5c69523360a840c58d3709360954265869308ba475453d841283171a548cd81879daa411a044c1870111024e10e818b00ea34dc24d814904aa16dc265845d0125089e3498f98843b060c817849b03be2d347bf42078d8a081c10cc6c5041d084e76a82310549083e900849d1c5a0b04984420ba072077c7c4420780e248049208e2d0c1a148a0c5c18b0d2e07fc8d742058c661b2a100c419086a14ea0ffc5e903fe00240a441ff8d8a39c41a281998b4206620fcc69323a9066624d862d0791062e3628199023e05540c58501207a05140ef8f8c83cb1a4c8e041df84da331c9ac41998d8a047c0aa8199055e1a4c8ee41998d8a047c0c5c69323a103de0888006819f044430140c5803e003a055d3b1018a1b1a04fc0430d2e1a5434c9115013e02ac0ef80cf220243ec87f80e92209033e34a8697019e062c0cc9133225a171c2b2877501ed06660ca8565222d062e886910b01d24442067c69722121a540c540ab813e445402186950d2e1a6434280ab019e43ec87f81990aca1a4c88181e199ee0d8a067d11500861a1434c86950d2e027c05580cf03c2079489685650d2644c41b1854520ca07d600d8cf083cb0afc88a84b90d0e1a4c0ca8565225e0e341b68629052e16dc4248a81111e3b120f0d10d22160dec8f5887d246e1a4c88780f386c6151429240cfa22a010c34286990d2a1a5c04f80ab22121a5c07986970d2a448c15f8687071a418c1b6801b08ed02ae87290e721de43ac878856509720afc68391eb174e121c43d87050daa212c14c9230813f445402186990d2a1a5c87480ab220243ec82e84b900362cfc8538111013e033a055c0430d2a43a48839119222a1a5c88984b9057e1a4c88d8d27013e10fc08880ab1749027e34385571a4e1b1c9d884590d4a196404f41dfa1ea43bc87580e921e1076638a82a681ef419c07b906283af159490d41b98b6e1b2a063c4b9171e15142104043818e445402181d721d206e40ec41d78372075c87480430042445c88990a91ed215bc00a876f1106349a0ebc1d70ede43a20ebc0c70372010c88a90e903ae0766010851d223a3da43cb9113002a046a0ebd11700861ef438d81112762155c69393bd08b2027c1f386170e721cfc35492b90db10756243841483a3009c08641c591e249220ddc3130259031e02180c7037202443b790eb012243cc82d80210b3e3d920dcc043036700bc10640c78182031c87741ad804e0b2c67a41ab87ee2b8c0a741a5827644620d1cb471a462e2a0cfc4b1087e014a0cec89308dd066600c80151f86196c7b34197805208320cac2bf0972060c11a84c48317448c831801b03050616014856c83071f1c70d91ed046245720bdc56103e105de3eb927e800f001c5144175800e102a0b9c007103105c6003853881d7001c075416f800e4db20b6c0071849057e0038cfc812b001c04a415d800e493a0abc007048105560039318829f001c980414d800e1e220a5c00723f104ee00392e88273001c6e54137800e38f209ac007041504ce0038812824b001c483411f800e36ea08cc0071221043600391f6801f001c00740f5800e1a42021c043222a03d47b3814508c233b487d8545023243fc2b2810d220a43f427780e910d612c488088e700a5046602180f51ece11848728d27019d03d602190e5222a03d487f810d220a43f400a811921f6046e2b2858a823311342b08e990abe15a461a90a6821b43943498091220503d602190e5002a03d487d8007222a1a4c881871b1a4e2d6c21f8aa3220103d602190e50c6e033e3499102812712342094043819e43a407a851d0b7e4454021911d2226159404982530032006c7d6410b8aca094a021c145223a3da42e3844d19d611340a2805b041a01fc69281eb005202ac19f847915c22e340218d20820b121c5a640ff99da11245a640fd8aca01a207bc0e920c903d687480f50ede445c88a871b0aae33b4693843f1ed209b400392e92232444c88384b924aa457207ac76f0c6e445a079c693224903be93c923315323462074c4b909dd03860038b5a81bb008c1ca40cf819e43a2068cadb22b9033e048876e819702ec68a83028193159404940c781221a4c89740c58b6e157c90440c1800e198205fc7a106a902be2af8252815b0ad41338b7f0c5e1e7c3a9874c81570ccc854405d8af60172053cb3d1071015e01480570875020e24380828147157c68340a196fe35d45cd409d87de391a04cc2790069025e2b38093895a31b2048c00726850236254841281070a641fb407f805a0832037c56906662094938931c80d333c465288e280cb) (ReplayFast.packedGroup 6 0x33340f48299090e4b1411887050dc90a368c785ed1afe024c9b041fb897607ec15e85bb0aca21ec262884b04620a4a0fdd19104920b1c0fd9360841709b47c841fb89760b6c2b2920719f616dc049d2a90d422a02031c0a300c6024c05cc6932389024e25e809280c71af438c80631dde024c8d840a38d7a462c24a9360810b01c4029809f010a35fc2af918d20761c743af82bd0c6246b481d813b23723bbc0518428810b01c481d808500e2014c8db80b9020704e416040cd96fe2e6c0a787a50a0e139a05cd18d057a10748dc8eef0ebe36cc051c87b0ac6212c46584c1266e333496980b70dd20efc14f8b2d10c60de2042c071207601c404291b902720a5a042c071235a463416386db0bfa0a9414681031fc1014e042807100a6044434580a30172033400d8015083a3bbc7fd9053211e3d242308417058e121c58f87f51b85033605c80a3010a014c03880cc83bf12e40bb816b91e221e2066c41d0d16044477782cb167e401205cc0a3010a014c03880b9003600141069088817302e4318903881731a2c088871d017218c48d840b98f96158c16384bd03be4bcc58f80b704ce0b9486380e50199028e03884d100e2021402980a320761a2c28e92a1148246e2051d03b0146006c134909481471a2c28e87cb0ac646b414692a1014646e2029c08500e205ac0fd820b05d6006400a80b9003617242b2924d2412231425888a323ea2384213843f00a63ffa175c20b03f64c4481e42e789724d4a105d03b03f7082c17393630976006c0fd928285cf1344105c20b05971f5c11ac895110223ea105c0fd236d05ae0428071039205ac13480150fae22ac01991af041604e48d9848f211105ae0428071039209a40b5801b059608d47cb42cb803602f47a542019f1202f48d7416b84d205aa0f4c4bd08d505ae7c491af02d62d320e4c005041a46b2051c8b103d20b1c96d40858596028c00a82010392021417382e305d50b9e3058084814708040e4808500e20b9c00c801b1e5e3ff47cf8b4d17c21a2c24384a51ffe028c57c42e78392080404282e705950bae34584f4819f1c7427e86070062153c06742e785c61a2c81f42e38972068a165c1c900e240ea100c085039208043188693209200cc09c820a8403072404282cb0c623cea0e4c2e30402005400d81c9010a01c47a686930b0e3d42172cf5b06a63e2216cd31d2181080604282e305b202140e4868b00e208040388f8a85c7021431880850d160724105c20b23610b7e2af93b083f707a416f41c985960214038871d0392006c83f908b03f616dc2a1855f020a31f20e4c71d05b246340e4813b23710b7e2b7833310190b6625d81a2859f4c7486642cb810a051467685570cf502e67d2865b1e79021605c808500363fea05cc0850172006c8464235828a425a05cc0b926c608d20fdc4bb057a07ea11ac071010a006c841822f847608d441341fb897e11bc117888d23da2ea205ecb4d017a33b205cc0b9010a07ec145cd25017a016a0fdc01500323f7c32d8f888173021400a801900e202e46928145095a3caa081c267020502e67f5865b1f29021604280b9207902ee20e80bb0606099c1b3875d03f60932128c4bb23ea094421f92a481730a2c0388085236e02e408b843f0f8e12ec09d871904a31a5420e80bb06061c341b3875d1bea07ee4d5933a81731f1c8f6925b243612ec05c82c7237d02e62af841d0c3a094405c832903f6079c9028f8c82bb1b040ae42c9858e12ec8fa91ed111e23045e0922c810b0a2c042807126221594678854506c641342ce8ffc810b01c414582b7010a0b068dd859d21150aee3eb8881098236ca042c08506c50ade2e49294856312ec9a9410391624e040668645020613aa145c28b0d7a46bc24a81e4855738ec2a2816b08350a3e09c8ff4851701c4145828f05360664153c69320990a3e81c828b80e20a2c147829b943638ea14bc69323750a3e35e81450d2e1254077870d051b08047c5428ba35a0a2671d854506c619ea116c36d0e320e32100c1df2371066634b809082c723940294071840201c438e85e90d8a058c2a181990a8101c610080712299080611680750d8a08042ec822c840317a438e8ae9090a4aac26c8335040109ae24d844a80e312840384253858248020e4c4c101270afc76a82530fae0a943e3933f053e0f0c468826b24b64b4c0e480b680e3096c049807121d109ce13684c4818b043c062425b89364b8212ac333267d094e15e87f680e3147403842198fae220403a88ab031502ce001820c80e3176410c8071229a02cc038824b9f9608cc3eb801720d9058e0b18d1084233f2400b906a816701c4108824b01664532125c2af229108460b88145031303c47e541719f9a005c83740b380e21b143e3843124b648dc8a48495028a44fc80a8fcb20da453c8a88f6d27064c9495d80e7031202ca0b7c3330ade0b92061c3f3042101c60b780710d8a060424e8e2d0c1a4c24532822d018605c2116c21902dd062e24d81491a6e16dc258874082df05bc116809300ea062c7f14093812605bc03a8241829234dc2db84b1249908b612082a102de08b403a818b211a32844268207246246fa120c16f045a01d40c5918e845b05bc04980190d8a01d43eb8528843b006c7da4205a37e04e40f2418b89362ba20b7c18b1f46062c8168019040e))) (q (ReplayFast.packedGroup 6 0xaf67ba82a380223f4a12ccd250d9a03ba0a9c457000a000c233829b00b608540778d2503b61b3433b867f0d5a06f2053c147014e42ac00d9052814f051c102815304b2453c8a984bd058e029c6604153840a119c151815322710a8e0a38259803600540a28f48847f1a6c1514179907a21349904159805a04442bd80790063030c3438543047e00c2061c079005a04442bd8aaf04b2030c28291f10c9a05e40ac42a38af600b43f180c2853f1c3407741f99daa3254152417f81264052056c333198202b498e40c384b2198c01681110af601e428281f90ed61c1c061817e853703bc02d82010e26093a100c0ef0e26080211fc6770a9e08fc06f405d80ca09e401d829b005e1a5c1308ce70f7a096402e872b0eba393c37886b2853700bc01d869704f209841ea8aff067a0d7431782dc851f12c45b64147889a105c02d820d08ae121c0778c3d0a2212c412781da80cb051c0118065001d0a362a786f48513044430242158d020852139c49b0b21033e08880ce81df1a5c07742518926106a127c54f14ed08ee2f58726844f126420d421d8d3e0d2a029c22b00a505e64208178842b1a5c0f080ef0aee08520f0c45703c108562268a3d1a49081638686970c6e03ba100c1db1a4a137419a805a83f300b42bd80790a0a186c395864d03f1054e017869f02a507e646982a283eb17446a78ccc83c333242b685570aee18e42754199858617446a7873682a733bc2b685771d2e13ac2858d0f01dd04c696c88c48207133c67240f380263db2024c165009102263498fe680c721fc90581e080a7018c081808900a606640798153026207943458be103ea006400d80151f6a07e47a441f58fae220444a81e10171054e07980710112040c03181990272054c04f8113237e423425c801b167d054e09c81312662343c2ab8be1090e1064676843f08b2054c197908f1f1e157c6ad40f3811207d407941f988c238d20fac063011209a430591ae8333066434992b483334a0c00d813903321f5c44088951b26078625c8dc311e210920ccc199037746bc08890c6830b006c9bf417d80360aaa031c06302fa06142b381bb06e106160be8063020602240c28693244506162e483710036046a0bec063011203ce134867a80c70224029817d01e605f42b4808904d204e4031801b03c1018e199908121320afc031818282fb040c044817d0aca06140ddc01b00d1061647f8e9c82fb0224134871f0206014c8c5935d211202f400d818481e7085445180f2820701c40be8103236d05f603881bb039203f40be41c9803600547a641bb99da15140be80710aca07d4845417d811201c40e440a380e60072044c089014617b4029807303f218c400e86c70d1604940388089052e37e42a28d7f0abe05f4102801b043a09b410091c50376433210ec2e31f1d08167a4908f04da080615f84b9098905f66fc8545040205f47c4812d218d0806318908883f3022405185ed0d8e4d82068c56700d1028e029808900e60074051801b002a3d22051c053011201cc00e80a303f21a4c7c691c104da04e406891be83f3014c0448073003a1a4c0c287d70fa62204455883d03f209b430e915d049e0ad4194840d059e04e4848806f219d07e60798f90830b061413687d3107a45740fc85e3027246ca0fcd1b1033247120c2cf8903323e42051c0a30112014c039801d1efa09b43e987d7107a220430e824f056a0ca420682d882ef00a4007412f89720afc3f240cd8d263d42044c089002a006c00c80cd00a604bc38e80310aae08743498fba825f005400d80191f1a052c7dc41038d26182c8dd408980e2014c0448103025e1a2c17186930c164712097c68b025e46e415f861d0bfa08ea097c6930c164692081c0890d1618c48c5810302ee0afc305822704da0cb2081c071013e18c40298b4d19da052c24385450aae05f40818185054204bc40291fa830b1a4c7f741778c1607e2081c6932135022608180cd00e2027c02980890fa620f48c78185040902265a6814b090e1f5c3e98001112a21343f691b702ee463c23680891fe61a4c14740898542022414a410380a603340818201235e178c8df42018fa620f48c78185a2ba09b47c64103828a46ba00ec01d001d033628e8071013e014c0668019002a08ec0cb8201017a13e400382511eb50336038809f019a06149888183020646e20c2c0cd00e2014c04f8273030a1a540af829b0cf506162e48183171646c4258818484e746b422682ef030646e2128c56711fd08c65cd8ae307ed033602980cd0032006c00a823084773f840a58f8a84633ed410ec14b1e9107ee9bf90c6819b01c404f80cd0b920a6c08d8288832b1a5c60240cd80e24632042c0190439014e02980150036006404240bb8d263e42042cfb50cb63d22031c23b1969014e042807100a6027c031868b032a02ec81e918f010712ec3868695057a37d4424888d010502ee34a80bb02be024a05dc6950976057c1288849111a02ec15e80838526020c23540bb897610742dd85651102498405d8461019a3df415a8272832b01c4029809f010a018c3868695032a101407741958d2a057c33d406380c640fc0fd9039046240f46bf855f032908c681f8565032b065481641fb8d7a1254049c6932081018e031841d05c207ec11891bf0bda35fc04980b884630a341648849111a) (q (ReplayFast.packedGroup 6 0x2e4c06790ef21da457c1ba9073004e003c03692671f9d04160108b93019e041404f810d031a08542e4856516f212e43ba9084831b469c88a81c904d504165c980cf021a041416a869d00860b4c111818c820b087412a809f0aca041459c4255a22a12bc8dc82c92379087610e809f044703cc988421da22a06360e4811b895e046a086c0cf1726016487682d505a6009c086807902350506074919081db15bc59f8cb90281037e0fe8b93004e037c07681d10319085616a80a11d5d074e15081d284070a841f141e98ade1d3c2cc41ad8d3206b20dec5590825035e10180d7187106d60de8b5f0369073e1c184fa826f17d403a866b09b2377a076c1370be219a4076418d83fa01cc5e28a350369037e33386710afe037a005c6db0015030e2e38b8b0186162a0b8c8cf15e50406111825880170164062800b028a0032005c10101e6003400590151eda453489f82c30fae1f1c3e5889524b6212c666829902e22ab425e81e921d20be405b848704aa3f2a0b8d14b00e206cc89c4109a51e106a080c197001903ae22682150201002e02c800b018b00c48a440af80ea0b92005c00d028a003400580af229a41b48a980f3018a4054874914b0b961f5c45587f9257615148a892411f96063426390aa815f00340059153229a03cc057914b01e6008a057d14d21d2172c26b913f032647a489c9335117900b601682588017016405780f3001502be0a291488017002c05780c5a29a454c9979014815f0034005914d22a6008e0578100801b01648a4400b80b2003406280eb0046002c084402380f21274692802282132e740b840eb81e64c7c8a440c5a2aa41c40a280131ee1008e83780131edd003602c81cf2296452410e800b804601dc13780c5089e03ac20c84170016003408483a1060e16b4479421d80b208748a482db227e3db489c9015057e0a9413392790d2e113440a86b7158e0ae212cc42b1991087602c914900ee10ac0a4821d0441087e2158cee839f452c02c821f2291071612c88c88247224409187c2833b12e499941698a8a0fe209bc63d0be219c42bf40b583ce02d2097c7a10b9a0672060c6990181049e25a85428243144c17686f2823b004c155404d8ace171c0e2804c80b301648a740cf804e01cc0074059a27e05a409b851d00b24b048a584b902d603cc010812f227101660b48059026e027c184841d229612e40109139057e02ac3c0906d0646454c0ef871d002e3f2c0a582e105b6337c0908127023a302467c8b65278a0fec06781ce80b310740b48137061205d4170914b1dde40541618587064641b401082db19be077c00b811d1f962d94099805919d504de1808169061245340108137013e0b9c2e4888d23da223c25c9139057e479c5e09208826f0c2c09b8fcb20da0bf625c82fc825f15bc199812e833b0dd40ce430986120c02185c2f521550c2683684b901e205aa182c01301a10c060b4914a85ff0b0c5a242fd802e05aa17dc027026906e600b92670372238a17cc0110fe10bde05e809e85eb159c06342f38ac6496c43d888d11f505ae0b58c3c85e3159406342eb8e324af20b4d14f093644fc0b482eb15d20b92175c241229905a603a816920290b96153849b029209cc39184230dc2117420941b98abe06e216cc01101f90b3e08985eb0d8d0b261ba854c817f15bc05f42c780121dca160c84b0ba50a9e24d8d0e8537005c2ce4069802e01a2148c5cb24cd09ae2e5811a84b33764379425581ca0f12127c1f1047f171c0adc54502b508de02d85451a4a121c3eb8cf1112a157c23584b103b508562b681d58abe12c43eb8cf1112a0754235414d858617f203ec44d19d5002e005814c801b113c0118559001a144c03e4129838204a2102c5cd06ea499a100c5cd03c30dd491c406586ea1f5c480806480af2e6c46d8a7c806300c4014869700ba113402b8cc883134d441a7843c82070a644b6408d8bd24c9a032c7a115e1015e02b824f011901760148102806309ac02e803120750176018806521920814018863100ba0ccc0c488391076232c4729383237a46e457992e5018712c4148405d8062030c02e916e831348b465b91a2818709ac0618031203218dc15340c384d6062411b80310d2e05140618f71215e41c4199801302ca18dc0f082010abe310a0f0c031031205147b8907100261a5c06190af046e0ccc99f915a831309ac1028031028a072434b80c3046e014c124821503c2076c07784b10e0a06243eb91b90f42234416386e6846f08dc11f86810896095489c423f846e00c40d9913c818708fc061423784d608da12ac23d117a134c1c54237806218dc0d9847e8313476486d82552305054e12c815282b3416400d90b2828f051c00980171e4d051e5d08f4881e703c47a4801520d903c600d80f2806318c4018407d8212100c1838d6711e501e60c480f1002a08da032c23f02b100c6018807900c900c6032802d022215ec233823f0061019614d8065053601f40a3824305823c740098f9e8583005c0088f2e8537051403e8147014f029c799801b1e5d029e00a80131ff101f60a380a700fa01947ad801320a5096600980171e41054e7a180111f5501f60538065014e090c160814704920cfc053820d1a4a115c0a9847904b20a6c192938305b60ccc6708acf198601f41d542c1814e090c0a3846700ba) (ReplayFast.packedGroup 6 0x1b740f7415fa31640e40a691b082b7462c88986dd02bd054606c81b3235e46d4844815b030a46b42e3801b02a1061603b876882e71b0c107415b8366422400d80d9235e40e48da91130b96462c36e815b235a057e21881c725b9056e2e581d30e023f7a0acc5c702a31f5c455889502b607c2093c71b024e4ef20a7c5572481050624e85eb047612ac3378ba2826309cc5f88d370e46086a097c70d1185036606c8119a29200c48a6802f072e087c8a5844d19de15b407981d481b3036434c80910cf50416015811881b34de40828467053e0362082c21f052d03e600d80151e9503c634e815e81b300bc0188cef0ada19449c540d7801238b424e82530905033e2e681d2815f01d48c640a5a31a0b3c8834065a38e3f941ba81ee8087003c06080af08ce003c06b8113013e044400480310a3a009c0529149231646d40dd90890b9a006c0e98fdf00ca46c416a869d1d5e010c61c8f8907ae2eb2052c02101b202bc233800f01ae044c04f8111001200c407984310fae1f4c40f8881112a213410a8105019e17341ba896326460f8c0c78905090e0a640df80a51fc9033e8e384b9019d03660578467001e035c089809f0222002428e802722a644fc960805920da064c2e682d50d3a3abc9338c3906523f2c1eb80ed01b203e40784105a32a258c8c840d7801e00c406b9149006203ae34985492365035e10a80eb01ae02bc00780590d2604bc0988021020904c6233809f12c622542ea8058825f15248e241058a923e42075c059001e1a4c2a491c881bf00547a940d785f6003a045c5cd011502be057800f0062147406b91ad22964a84845856f003600c48d688e30d2610fc69391ba81af003c057914b0d2615248dd40af801e0304057800e819f46d419890d08033016434e8172801f003c00c80cf229a4de40f240cf819e0064013814501e603aa067c0190d3e033c007850126f20a5a067c019069201b6005914e80ab006c00a8f4e80330064067914d03ca4d140074019819e003c02a869d268e22dc757832903120b5400c806d01be1a749a38189052d01b60c4869d05aa009c036809e80333abc19482d522962dfc0a782d30f3e12b400c406d821e30e43868ae480ab0034067800f00aa1a4c9a291b280ab0034067800f058e1a4c02a806d261e4d148e2406da68a46ea02ac69300aa01b417a80d10036423a04bc6bd0e320d8c3c88abf07fd015604f810f01ae015404b40d7821e015486c40cf819e035c8a6800f0d3a057c0f240d7819e035c00782eb03c9033e5c98105025e04c433d8131019e027c757832905aa037c14b40cf83a2028c06741318d3a057c007412f820a2e4c8a4914b1d5e0ca416a81d116fe00843cf8019819e006404f4105801a04bc082867a825f2e4c006812f020a04c404f930f017104c605181311f1e47142cf908e8263074405184f9097211cc3498125219d04be0068b93052e0416175800e81bf2dfc3cf8018812f0bc486f40558f221c6435e80270d3206b402a826504c60b4413e832711de4aa202ac7910e324e6c19381a0803315940988750801f003c1348019001e025c2ec809f00aa037c8d791b71d5e04548468151003602c4258816a81d3173499184870329037e004918f238646bc08284c306ea224444a881f0fb2063c1f18905037e0a647f184ad0149025e00c800f0012009c0878055012e0b547578329211a46bc865801b01d9025e2ec8055003242348d791b7237e006c0ef4055a29a006600c8269001d0136005916080873abc194805503ce125c5c54019842a01348c5804d0032010c0c08325001e17648e781810b7e46c48d68009022a0dd43d0934f025e353415a84b1115a1602021c04d00321764021800f235a42249ae85c70309013600c85d9009a05048c6404d8032013404b82ab01ab0084079409786ea172c2ec80de809b00642ec8043001e01342b3806d0b8e09743ba908e80db422c00d80d0809b4a340748e7c803346d42ec8043001e00648de806d2125006604f810f0032025c04f810f225643840ac81de80330064068912b1f82438417e90588087452400785d9001a454c021913f0bb203548a540438d3a010c087914b009a42aa0cac00906ea0f8c611818e8033006400d8fbc831b00640684189804e0b5434e8eaf0386136c36181a9034e392c1d64105a37e258c8db408b851e022a06fd1ad0a9a46e206acb790aca12c434e86bb01a9035e02c9156819f0b5434e80d703fa033a06bc02704ca30e41eb80cf80e6009c2a580d90336098202ac16516ed003e067908d001e0d2406791bf231e002c02a800f019e4b3c0e8809f236e470c7f1879703a5033e02a8b930b7e003c192809f0692009c06781952319033e25780270d3e062406780270329033e8dc91bd0f420dd46a6405d8d26429202acb93001e11340e88073001e1a7c0138e4509be01540ee867123fa17c420980d712c90156722823d0d3e01740e88073028a07f419b81cf1a260ff41f581b504ae1114209400f801e46bc007918b001e42240678b93001e452406f809f00aa074c0e88fde81bf2e4c00791490036033c8d685c70146037c0fd40cf801e46d2036c01b033a471a007c105231e2e4c0678105013e003c03682152386173408690a103a607447f9410d897204ba036d1d7213e006c3e9884d03a20f8c1508ff0801f)))) (q (q (ReplayFast.packedGroup 6 0x5e429391b10b6e0e7c3d28a8081b3051c06c8fe91fbe046428e82a70a92343c7f09247090e22ba08cc0fd1fc503660a380d90e360a9c3e9813b023246448c581df231904664268557083210fc2a481130e361c7c0bc81a50232471c8d88375037103660a380d9024f462c07e918e81c304848c640d9828e1f4c0bc80d9238e46fc8d881f901a240fc86685d9024a038206cc1470fa620f43eb88e911562204093822903f240f42ec91b702d612c4124828500ae02b453e90cb115a04f406c41278fae225445591af211235740fc90c72072176409291ad177e444a090c6bf09360e1a08cd0932122418464d871b0276423a05fc0bf219d041614c870d1c8d03fe1ba85cd10bd03d61f7828105ad03c609290c681d70ad465a406380c605e2070c0e102f2482c0758fe119b23e2a075c5c723c903867c78fe52372446400882aa81b3082401286bb0d2a1c3410b84e302c22d2c19d40d7a31a0abc8c840d58c0e0a22066c6790241031e35e93568093004c02440c58472084205dc0311a81010e021801880f3154c113400f801e0062036c71b0275014680a8051229a01e48a4806d01760abc8a540bb828a03cc11b40b5802208da053cc3b11564aea043c5c701fd020e2e387351a4901e6028914d0072452c02c817304950146062805103fe01640288077854e015624d80a480a3006489c914b227e020c02c4021854e1afc24d841b0a421c8c14640198042014406c901500aa03548a584bb187a121c00c805900cb343c052405581b2008480a8051229600e48a64051824e008403280d900b21b0c028805909360152032c12701b2008402c86c300a2081c02c40558d7604bc34e80ea807312ec2b28169171d00860108065014e00e402a811300ca005400d8549019901560328015003600e406c807707f2151403c810519d610fc02a92151e8501de0328039030a0722032c077010e01943088092815712b4052c37d083501de032903d010e01dc06c80a52086171c2b287751ff502960788092810f00e4043811300ee019481f80d90156024a043c065207a01dc06c8467083a3bbc04384ef2085021e032869305d6410203bc0652076021c01c807701b2107405280f50261029612d903a810f019406c80390d2602d4820406581b200e40328087023212ec0c080bb01e21aec05281d7211a2cfc92890cb00560acc0998fe3231e039c150870d029e1ef4141879b0da2121c13887f3170d02ee17584bb017646fc8c791c3167e07d415090cb020a3f8a05dc5890aca031c8e340a59f1a16247c9408780ca036401c8181083a021c08993b10aae0b3c2af8df9237a184477f91b905fe0292043c0d90072019404380f5029a46da043c087016b107403b86bf17e234dc27682510e46253c3978770810f46dc15d91b880cb035c06c803900ca02ec25d811302a21a740708155005604cc3498fe701ce0fe4179852d016a021a0a8c15101ae036401c80650226055401581330d2647248c991c503323f9a0aac4bb0d262cfc86741518182019206bc03900ca036420e80c101ae0a5a0a7c2cd014209ea032c1e501b2075c01c80d9083a1a4c03291ba829b159408dc7c7168e238c470819e8233044c2c341178226152207ac0771a6e126c0a48bf10992176c14e845d0379019603b806481af01dc098406584b604c201cc0f3023200e406c809f0ede40349b780f50e36019406b911881eb1f5c45588810452445a032d325029a068201cc0d902aa00e4032903b262240f438d80f502b5019601c815502320a9c81e87d711564dbc82183750ff207bc2a292411f4500e60aa80d9023600e43eb88811a4e10fc28e8599084e045c95082de8073046c06c815502321c6c0a7803901ae4dbc032411b81b2055408c8151023603c40af91b9056e46fa0afc22d264905460aa811901b2057c3e9884d26de054436d86c3041e06241ba83e303de0a640d34189a3860b647f4415182a20aec13591c682a305448df415f8fa621340ce8ccd07c63e3c0788f9282ab024c0af81550335061e38e815d211d057e0aa811901b2057c08dc4c3252a046c8db415f8fa621343eb815f1102061c2568ceb087e111c0d5818a830f1f5c44a88810312062c0c3848711f23f8415b8fe28317063c8df41878d7a061a0c4c7c724b60b0c992814d154e3f820aac18902321f4c426869902aa1a4c0c541a78bde3f920d0c7010755062e380818a833b0a843808f2683173f9c10191c88313024c0c481e482a31f4c4268467265205349aa8150831303643eb888111560aec34991c50d321c3435f87010936062c4618207000603aa08cd107023240b20adc1df207d046606c815b031246340ce87d7007222548c8811901e246520cec2b7231d06260ad8189033703640cd86930fae22548dd91c502321a2c8e4419b81b2065634981df237506260f280d90fae057c0c487d7110216ec2cf908a831f16ec8dc41898fae225415891ba82bf22047c585bb1f19056e06c936101fa463c38d80d7007246420a8c20f1fc503d634e80e081af1a7436180f4807300e4223405181ae0142093c0030ed1046625d8b6c81b3036408c40eb8142099206cc1b3024e40e406c815b0366054408980ea82b7422400d91ad236a444c2e6815a824f1c040d980d902a23f7c0af86c30312044c2f58077024e19ea0c4d18b1fbe) (q (ReplayFast.packedGroup 6 0xccc036888111d2099c0f4402580aa00b48a6914900b202b4038815709fe070c07980250b6e0fb485540ad805a01548a48059229a452c2b280ad01e6046a056c02d014623fc04f40a18e1a1aec34a8347042e15fa044c02d013d01b62b7931d03e605bc41d843f0962058a02fc32901d60282012c0250159015602a805f054e017c6878557022600b404f84ad017e01b402980cd01a9017e0168089015e017c006808501a5017e05781110226001400481c309b6227c29985dd0926017a044c113005a027c06c813b001a014c06680890956034c3bf80f281a700b4006818301a5036608985350832106c256871d005a027c06c846101d90366016906d1f96452c102915280ab152402a40bf805a41b47e5914b040a0d8c8a940ab8b9a0dd45b68837032212c415a81e70b0101560558075017e00b403886930d7e126c0a491c900aa10042db80d30cba446a05fc02d00e2015400640ab805a036402980ab0146052c04f808905422d342438693239203fc8dd40ab81b2014c07680f70d2602ac05f40ed80a600b434991c923763f9c8d990911f2235ac86780cf01da027a05fd1c9238a02fc8d940d9805a0034345802d22964524836915301b23db46b590ab01ee3f2c076809f0326053a076c02502690366016906d2296028c0a5809f0326053c7e540d78a9e104a06acfe51fc2011c7ef40d3805a02e400640cd805a00340f785fd06ea0afc8e34067802e365a02fc05f093d007e230828718d22d3400f809b00cd02be920854f028201e424e84cb17461b8407d8728813b46e42f191ac805b090c0164095954a31a45a6801f02220252020c041013a3d3a056c6c3019a070c44f85c50c2a268c09b40a78212105a052c0090241027602080171e59016e34b8197089a016c69283a10dfe3b4c6ff83031d2d022e68487c71b56201c3f4810280d7004c61d817b112a08fa031c12500e6432c1998cc1056a03b202fc41b0832117c2f94057850e31a49b38461169a33b404d806a805b2a74016814700ae3df40fc81971e71015e0168f7d028e3e2402b80fd1f1a07fc7c580630d163e3a02bc02d1efa051c7938f891f26017c7c68f490fae45fc3e981f911d247b442681791e723e3c03680ad1eb6015402b405f9e9203440fc8f5b1e7204947b483750521010600980111f7100b602f809d055e00c40208249011641fc7ed9193231e09bc2a38197205a0b6c08380e727060be456b802d09621b14112409d828e017c0188041011641fc8c9918f0fae22ac0cb8cf30abe00c402d8d2503b60a7c37f8e968117051c02f8041032e1f4c0bc81f9053e40fa02fc0410116017c0ff85d90139017e0a3808b0082017c8c6907f1fb6462c8c981df23220a6c345918e80bf051c04587d302f2029405387d302f2061c3e392e700be1f4c0bc868b01aa4332053c68b236102960a380a503f204ca052c1470116010408c80a5211203f484640a58f8e4b9c3e98179109a00043f687d711560294053829b236e46fc098812702d61b0434381250962445c386823114fa121c0b692172475029e11991c0814b46bc8d981551aba03c204ec49b1552106c2ae86ff0ce64c543ca8a890436253a045c041028e022c83f918b013a119c8c581210f9a0154057843f2322111c816409da31a1f5c3e3889525ce08d4816809d220e049402f90c0813b46549918963090e02948c8408b8082051c04587d302f2036402a81f9207d022e0a382490fae1f4c474883d02f207e404e808b014e02b484740a7828e09243e9817903f20274045884d0002200c23d896d05320a4c15a80a7236a471c07a91bc814f051c3e9817903f2000423d8249013a022c401896d0532213414982b5052a0db40b280a70f8e4b9c15680d701a604fc36e40d7827e46b2069c1650f8e4b9c3eb88ab01ae034c09f91b081a701cc0a88135022615540698b9a82a346bc07ad36b02d5029e1248041028e1f4c0bc81f9013a022c3e392e72366017c848409da07640fc81c816b09622e6c5a580f508060b5a045c041028e1f4c0bc884d0fae240444a8151013a04940539093211e41841c4808b2115027686690c721921c3435d816b09622e6c5a582b5013a0a4c14c8eb4814f051c3e981790fae22ac09280a7236a471c8de911d02d6123c25891c3173629f4088815b11b5029e02081470fa605e4092884d0fae240444a80a71fc23f947e283ab01171a5404540a7824a1f4c0bc8431103e21343eb88ab014e015c8dc82052231015e09286bb00ae445438683e30532391a02bc20502220494889816b0962015c53e815b8e2215e4320853c814f056c8db9115095e029a0adc0d70f2e078488b4155a35e46b4247911282a347248dd8fe72122433c09282052235053e2e69266819b136c44f81c3019a071206cc0750241035e2e392ba8083036402087190cad010606c814f005b00c48c7814704921f5c3e988ab112a20f40a88467055e09bc06b8197205a0b6c083938310ee113402d802d03d601020a8d195049e46320a7c0d9028e1f4c0bc814f055e07e40cb903e829f03640a381f9032e00c4821903d010640ea0a6c4bd05f104ce81c812f81fa40f208cc1191fbd049e846805f219503660a380d90c16049c1b185590ab6182c09781190c161c6466c817901fa04c60ae91be825f0d8c2a28791235e422461d87d31156) (ReplayFast.packedGroup 6 0x407c092810d21f1011e018916d008a45cc25c916305860bcc05b82431fa62a740738f74808b458c000803700ca121c00c91770d76011409290f9020a03fa022c03700ca12b47e9803122da407c83d81cb046900de83d8001022200c48b6868b22e612e454e8f750026068a000d163006245b4023800122ee1a2c83d9173006e0b8a000d163008e0004018916d20f630346508f751fa6052c13f901e800341ec000801700890006018916d216e1f5c44080010a8a0d02000c84d003245d4018916d000201161218fd280030004401847b0f9620743eb88951d3e3a8c10090f9008a3dd44b6808b025a032c14c8373071e0c3c18881cd05260914133804f0092110c22082e9010212dc4394047806245b408990f920f600dc3eb87cb03be225440e884b22e61a2c8bb80e904023f4a01bc013002e3dd45528fd28033115c2ab804b0ebe00641538d0f090e00dc01685490782044c192840f22de41ec8b190f906ea4c8c2e688af0246351201bc2a7008600dc03d916e806f010c6878487054e012c08b809f00e644e402f808480330a9c2ab841b0d961854025875f276207dc08984570bee190c023803700f645bc2078018806f4ec4089804b0aae106c243845700e600dc04f840f21f100de02593b10222044c2ab841b090e01cc02386cb0ebe18542fb86430b6e07dc54a84572646224444a881f0fb200dc049840f22c642dc0388375056a340c07180608127006489c4037806e1f5a00cc0b100310216021907a806f08ac079808500362ebc01b907a80e700b4011809f227e41fc02fc01b115d011e9d881130096155c20d84870062011c006809f00be01ec039932280f7008c8c64073912a1f5c011876c80bf011c02193b10226155c3138047013e00c4006841b090e012c8b7805f115d011e22b802d081e45bc016803122da011c8b94069a2de008c8cb404b8096115c026c40f0085012e025804d054e45ba026c04b0c1600c48be871b008e04ec8c44037803200dc13b82750135012e018802d0096014c345800c809700c48da804b0aae33b47c9404b809600cc2ab8093054e343c20c8487087e238c2af86cb0b6e48848de404b8e3604ec0264045802e1f1c8fa87cb245601a42b3807303be4614022804b169901ce0ba88fb203d01a600b87cb245601a40ba901f04e223c40d74069802e1f1c8fa91eb00d2461402284268097005c3e5922b090e09c480f817511c6159c8b84045802e012c8bc87cb245610fc20b848708d611b413884b1083e16dc80f8045153a3de2022c07300f600cc0b2804503ce04f44b2404b802e1a5406e8f7902ca3424000880708f61fb44b682990176012c4788b8681770394073901f017601cc5e484e10abe036c0f38044819705940958d08817f008c8b640af804644fa056c05300ed02863338613127d01e608086970a3a45bc02d8083012245aa03bc69322e901ae161814c804307fc03b86bf09360b141538031015e01e480f80210f9a2aa420d843f00d612c47ba801105f221e405640798d7e126c03c862b02ce0a7422e80a0815f02bc35f849b08020b141538fd71e4a3f0c7e882a31fb20dd46d586930532050c7e340af815e1c0204bc09701221e4425181d8815b13a48bd4061805a018480f40ab8242000c207406380c64592035c47d0a6201aa050c49b01ad026e04d8e20813b33b423083030b56032a037c279048a07b40db862f1dd21cb44ba405d801e44da014c1451f26113404e826d00ba1a5c0a29093016600a48de80930062470c03780ad21a100a6137802880bb113404e805d028a113404e80930062028413680ab23be02fc03790e2817f04048ed844d0062477c34b80ad986a075448b40ab889a1a4c04e40a1889a02740a286931f39024e00d8092813b00b402682ef00a1024e02980de80e345dc8b1883721f101ae2ae81e3262a11f2031c02d2282014c8cf405f8456006c26a402997e20ffc1104023800e01f4011805f010a018c02980070426410c0c18083207e0abc81d4023800e00a4501805f010a018c02f8053000e10740c1809d0bc6008c8e3406380be001c018908d0036018c109903c80c7065c003405f805a001c02ac0510016178c8a7404d805a0132012c5e300a1001e02a802d000e009202ac02d000e014481c8ffb00360154097802d00a20a9c0494055805a001c0288ffb003640e4029904320760154085903c80ab00b40288ffb0036015438d802d00a2060c09d903e80ab00b40bf402580a208bc1094007804a001c02a82c6804b017c012805300c642248da91ad00d6021c7c4406380be0094016805301fa03cc00d908b010e424a02fc02500a6001c0048055236e46bc8e1908d00361f4c3e5884d103a48ac02f81810156045202fd08d00361f4c41e800500c6445a02cc2ab00a6006c07c80872139009602a802d229241b48a6856501fa01a4079865b1f95001e02a8025000e46bc02c81571f1209b4250849b1fbe227c1cc91b080b3014c8da802d00b246b40438f8904da2e443e984b1107a060c126933b2361001e0168059000e055c4a98219237e3e34136839909423f8a003c02d00b2001c02f81832372014c0c1810b238d017e0168059030646fa003c007005a03f402cc0f302960212003c053236e42348e1801b014201640038fe30542033c02f81b1222d016634a90cb0fae))) (q (ReplayFast.packedGroup 6 0x1e001800b000e017a006c0fd22e1002e000800f10aa00ac0018001001e090c005803b001a018400980410582054a006c0030002002c00b800e8017000400780370002003c04c8001001e007c005802b002610c493780fd0002004c1948f8d211a432c2b788248017000400780078486051a001c001000e002c7c18019228a00b48b4840f000600bc01382430242004c8198fdd23420044165400b8002001c00c9145005a21548b440078002008400c80070016004c00d805d203e2a7412185d91ee63f4400680110556034400e401b80320122005c019004a00b4005801a804b065c80f40078032001c01680a9003e3dcc1218fd100f20044018401d803a43da005c01900150086000800f04f2103c01380030002003c01a8013205a00e4070401b804a451a00cc001003608ac0078015007a00640098021010601ea010c0010456003c00a80190026014c0144019800208ac00780150042006401e87d71156006c0298565232a3a6403d401b800208ac00780150042006400d803d8002463a010c001231e032403e8012803b049485a401b820200c200ac021008a45dc00d803d028a3dd400a801d018645ba01ec1010035008600091710042458c87c801b0b9601f47e981d320f500868bb803d22de08ac0108076807b08ac2338085013d00c607e80128043023c010401b8026007483d801b01f9008624d92e1012e219c966401d800245c2009c0010026003c02c4013803a3f7c02c885500023e240088013235e46b401082ab222500860008013235a46bc008804502b246d200ec02d26e2012a00bd26500c1004e00980ab017d004e01680ab22c900160108a9d0002008400b8013001e45bc00e800505ed008600980210002003c7ba4021802600dc7ba401d8002004c7c68001003a45c2009c0010046463c00b80230042004c0648f7e8043008c0168249003200c43af805300c63dac01091428063008c01680311efe3dac7c38f810aca171c3ba8f468063008c00c802d049200c403491a7000a09ac04f4031804600641248021010e018a010c02304924c440028020803b21540074017800201d400b8023003a3dfc1208f82802f00f400b8f748043022487b4019805a0312006c08b22dd000600680210046000400c93608043016c000400d80e2000600680010086006420782791d4a01bc12f82a9009d00360068001008600645fa8dbd008d00360158001800200c4010849b005a014444f800c800300c4024800122dd00ae015804c80c3097c5718ea480bf008c89c4059817e462a02bcfd5016a3dea00fc01f00ad001600280a2807f00140bb401d800a007201ec00502ad005e0028b92802700140a54009805a45ba003c0a900a100160048007000a004c0168023227e41fc106801b01a2462a009c009000e01848b18005041a02fc00b8f75007a004c89c80150fae22046e3401780c2004c89c9163000a083405f80170cb63f4a00bc007031a0022009c06100262a747ba401380c2458c002820d017e0024003830520f500260048023007e00c4024805f20fd0026003803f00b2044c030907b21f244e40048f750026090c7e9812903820c3c06582470a8a0a646a980668013458c00b811321f231a414c83e5001245da00bd07b002e02547e9405980e2017c83d4009806245b400380090fae2cfc44084b10d1645cc69f808d22dd00fe01f805880bf017c00d801900ca01b4052819480db08ac021801900ee019400c80b9000e0064349809d041601b2032c019006219ea02fc22b001e01668b88023231d001e003805900e601940889170800f0164032811100be001c8c7405f80fe019202cc06500fe024c02f805900e602048b79079017a04747b9409380be0164040808b231a05f483f408b805a44fa02fc05f00b201cc82f408582fa41ea02cc081004601cc032810f22de43e483d8059023a3dd202cc07300ca043c02c802321f245bc0429175010e45dc09c930f22e502160398065021e008c87c907b0b3e02f47ba405f805a0194087811100bd016602c8073017d02060328111058d0166032811100b20b1c032810f00e6022487d405980ca044416391970102021402c9140810b01cc8b2408180e600b48b2407380ca044401f40718456010a032c0710086019485b4071800a103c01690b680cb008c8604061800a013201fc03f001d017e163809e8097090c89d8ceb095a017c025807680bf45f4030805f048644ec00a9179094245bc313854502f50186121805b2275017e32d8f7680b7006403b4001800244e2027ceab009d01260168048809f009c12282dd07e60c82023c2790d32097c33683810489011602780470086016c02286bd22da125403b404f809e016e0298047015d0116022804700a61074024c007227d0116023804304b645bc02d91750e320d8c2a280490aca149445191f523d60112024c047008601248b8405b8d26013e0238043227101260238043008e0064018868b015a0032023c25b005a011c024800122dd012606080478092011c0168243009e2a748b882bd01f9013e016916c80971af408f86a3018d012634b825b0d7a047c02d404784864af438c8037081e3a9413c8a2b1b7e000c12281b7008e106c3668c1c808f104499680a1014d01160ae9172806f009c2074001806245b48b18001006e45dc0229173008e) (q (ReplayFast.packedGroup 2 0x34940028013000e00b4005803f203e121c004814501de00348bb800f0516000c016800b04861c3402280571ece01ac7e1400f800200b40059170801b0004016800b203e0024041870d230a205c25e8170800f00140598012800b001454e8006800b1074028800700660012003c0070002000c00580230019) (ReplayFast.packedGroup 1 0x2008c001400180160054002801300aa00140098101000a001c000800b005a004c8b8802d00161a5c0048083012245da003c0050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40743 : (runProg 6 (evenMask 217) (s40743,get4 s40743 0) p40743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h50 h59 h66 h74 h85 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40743 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3399,(R Z7050 u74 74),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z763,Z4474,Z763,Z763⟩,⟨(R u96 Z1651 96),Z5096,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),Z6133,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z262,Z3651,(R (R Z7229 u74 74) u85 85),Z262⟩,⟨(R u116 Z1028 116),Z4738,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1920 u97 97),Z5261,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u112 Z2485 112),Z6349,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z391,Z3872,Z7419,Z391⟩,⟨(R u96 Z1238 96),Z4909,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z5564,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2838,Z6598,Z2838,Z2838⟩⟩,⟨⟨Z618,Z4182,Z7609,Z618⟩,⟨(R (R Z1513 u85 85) u89 89),Z4991,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2237,Z5875,Z2237,Z2237⟩,⟨Z3155,(R Z6821 u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3447,Z7098,(R u65 Z117 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4538,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5145,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2388 112),(R Z6180 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3684,(R Z7274 u74 74),(R Z295 u66 66)⟩,⟨Z1101,Z4763,Z1101,Z1101⟩,⟨(R u118 Z1960 118),Z5306,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u116 Z2659 116),(R (R Z6406 u25 25) u89 89),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z476,Z3986,Z7454,Z476⟩,⟨(R (R Z1356 u74 74) u89 89),Z4928,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5667,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u50 Z2957 50),Z6715,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z653,Z4266,(R Z7660 u85 85),Z653⟩,⟨(R u32 Z1535 32),Z5011,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),(R Z5984 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u59 Z3222 59),Z6887,(R u59 Z3222 59),(R u59 Z3222 59)⟩⟩⟩,⟨⟨⟨Z158,Z3509,(R (R Z7125 u25 25) u89 89),Z158⟩,⟨(R Z931 u114 114),Z4618,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1825,Z5195,Z1825,Z1825⟩,⟨(R u112 Z2430 112),Z6234,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z332,Z3761,(R (R (R Z7332 u25 25) u85 85) u89 89),Z332⟩,⟨Z1162,Z4793,Z1162,Z1162⟩,⟨Z1996,Z5417,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R (R (R Z6452 u25 25) u85 85) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4050,(R Z7503 u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1411 u123 123),Z4944,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R Z2134 u97 97),Z5730,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2998 u114 114),Z6745,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z676,Z4330,(R (R Z7715 u25 25) u89 89),Z676⟩,⟨(R u32 Z1577 32),Z5036,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2306,Z6046,Z2306,Z2306⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6931,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3589,(R (R (R Z7191 u25 25) u74 74) u89 89),Z187⟩,⟨Z985,Z4690,Z985,Z985⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5225,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u48 Z2467 48),Z6300,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z351,Z3852,Z7394,Z351⟩,⟨(R Z1200 u85 85),Z4844,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2022,Z5521,Z2022,Z2022⟩,⟨Z2797,(R (R Z6506 u25 25) u89 89),Z2797,Z2797⟩⟩,⟨⟨Z564,Z4118,Z7563,Z564⟩,⟨(R u96 Z1451 96),Z4969,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2193,Z5827,Z2193,Z2193⟩,⟨Z3108,Z6775,Z3108,Z3108⟩⟩,⟨⟨(R Z720 u74 74),Z4410,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1624,Z5066,Z1624,Z1624⟩,⟨Z2334,Z6098,Z2334,Z2334⟩,⟨Z3337,(R (R Z6984 u25 25) u89 89),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3424,Z7061,(R u65 Z28 65)⟩,⟨Z768,Z4490,Z768,Z768⟩,⟨(R u96 Z1655 96),Z5107,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),Z6140,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R Z272 u5 5),Z3660,(R (R (R Z7239 u25 25) u74 74) u89 89),(R Z272 u5 5)⟩,⟨(R u116 Z1034 116),Z4745,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1933,Z5266,Z1933,Z1933⟩,⟨(R u113 Z2514 113),(R (R Z6358 u25 25) u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z403,Z3876,(R Z7425 u85 85),Z403⟩,⟨(R u96 Z1245 96),Z4913,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z5577,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2865 u52 52),Z6614,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z634,Z4202,Z7629,Z634⟩,⟨(R (R Z1517 u85 85) u89 89),Z4995,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2241 u123 123),Z5954,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3180 u54 54),(R (R Z6830 u25 25) u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,Z7104,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4554,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5157,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2401,(R (R Z6188 u74 74) u85 85),Z2401,Z2401⟩⟩,⟨⟨Z300,Z3704,(R (R Z7296 u25 25) u89 89),Z300⟩,⟨(R u118 Z1134 118),Z4771,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5332,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u116 Z2671 116),Z6414,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z480 u9 9),Z4002,Z7465,(R Z480 u9 9)⟩,⟨Z1360,Z4932,Z1360,Z1360⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5683,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2962,Z6722,Z2962,Z2962⟩⟩,⟨⟨Z658,Z4282,(R Z7669 u85 85),Z658⟩,⟨(R u96 Z1549 96),Z5016,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),Z6002,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3253,Z6898,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3519,Z7142,(R Z162 u3 3)⟩,⟨Z936,Z4638,Z936,Z936⟩,⟨(R u98 Z1845 98),Z5200,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2434 112),(R Z6246 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z336,Z3820,(R (R Z7345 u25 25) u89 89),Z336⟩,⟨Z1172,Z4805,Z1172,Z1172⟩,⟨Z2006,Z5427,Z2006,Z2006⟩,⟨(R u118 Z2774 118),(R Z6464 u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z543,Z4066,(R (R Z7513 u25 25) u89 89),Z543⟩,⟨(R u32 Z1419 32),Z4948,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2158 u34 34),Z5744,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u59 Z3018 59),(R (R (R Z6753 u25 25) u74 74) u89 89),(R u59 Z3018 59),(R u59 Z3018 59)⟩⟩,⟨⟨Z680,Z4358,(R (R Z7731 u25 25) u89 89),Z680⟩,⟨(R u32 Z1581 32),Z5053,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2313,(R Z6054 u85 85),Z2313,Z2313⟩,⟨Z3320,(R Z6947 u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3614,(R Z7202 u74 74),(R Z191 u66 66)⟩,⟨Z990,Z4706,Z990,Z990⟩,⟨Z1873,Z5231,Z1873,Z1873⟩,⟨(R u112 Z2473 112),(R (R Z6308 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z356,Z3857,(R (R Z7400 u25 25) u89 89),Z356⟩,⟨(R u32 Z1209 32),Z4863,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2026,Z5531,Z2026,Z2026⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6524 u25 25) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z569,Z4134,(R Z7571 u85 85),Z569⟩,⟨(R u96 Z1458 96),Z4973,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u59 Z2205 59),Z5834,(R u59 Z2205 59),(R u59 Z2205 59)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6782 u25 25) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z735,Z4426,Z735,Z735⟩,⟨(R u32 Z1636 32),Z5070,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2338,Z6108,Z2338,Z2338⟩,⟨Z3352,(R (R Z6991 u25 25) u89 89),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3433,Z7082,(R u1 Z36 1)⟩,⟨Z774,Z4506,Z774,Z774⟩,⟨(R u98 Z1749 98),Z5122,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2364 48),Z6156,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z281,Z3666,(R (R (R Z7245 u25 25) u74 74) u89 89),Z281⟩,⟨(R (R Z1063 u5 5) u17 17),Z4751,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5280,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6370,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R Z7433 u85 85),(R u65 Z447 65)⟩,⟨Z1323,Z4920,Z1323,Z1323⟩,⟨(R u112 Z2070 112),Z5586,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2870 118),Z6628,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4222,(R (R (R Z7639 u25 25) u85 85) u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5000,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),(R Z5962 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u118 Z3189 118),(R (R Z6836 u25 25) u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z139,Z3463,(R Z7110 u85 85),Z139⟩,⟨(R u50 Z896 50),Z4570,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1800,Z5173,Z1800,Z1800⟩,⟨(R u48 Z2405 48),(R Z6200 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z320,Z3715,Z7316,Z320⟩,⟨(R u118 Z1141 118),Z4775,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1977,Z5368,Z1977,Z1977⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6422,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z512,Z4018,Z7483,Z512⟩,⟨(R u59 Z1379 59),Z4936,(R u59 Z1379 59),(R u59 Z1379 59)⟩,⟨Z2115,Z5693,Z2115,Z2115⟩,⟨Z2984,Z6732,Z2984,Z2984⟩⟩,⟨⟨Z664,Z4298,(R (R Z7701 u25 25) u89 89),Z664⟩,⟨(R u96 Z1559 96),Z5020,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),Z6020,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3262 u123 123),(R Z6904 u74 74),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨Z172,Z3528,Z7167,Z172⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4654,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1850 116),Z5208,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2456 48),Z6261,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z343,Z3825,(R (R Z7352 u25 25) u89 89),Z343⟩,⟨Z1191,Z4816,Z1191,Z1191⟩,⟨Z2013,Z5459,Z2013,Z2013⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6480 u85 85),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z550,Z4082,(R (R Z7519 u25 25) u89 89),Z550⟩,⟨(R u32 Z1430 32),Z4956,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2165,Z5785,Z2165,Z2165⟩,⟨(R u59 (R (R Z3025 u51 51) u57 57) 59),(R Z6761 u74 74),(R u59 (R (R Z3025 u51 51) u57 57) 59),(R u59 (R (R Z3025 u51 51) u57 57) 59)⟩⟩,⟨⟨Z693,Z4374,Z7779,Z693⟩,⟨(R u96 Z1601 96),Z5058,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2319,Z6066,Z2319,Z2319⟩,⟨Z3324,(R Z6959 u85 85),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3618,(R Z7207 u74 74),(R u65 Z227 65)⟩,⟨(R Z1014 u52 52),Z4722,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1899,Z5236,Z1899,Z1899⟩,⟨(R u112 Z2477 112),Z6320,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z374,Z3861,Z7407,Z374⟩,⟨(R u32 Z1216 32),Z4877,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,Z5539,Z2030,Z2030⟩,⟨Z2823,Z6569,Z2823,Z2823⟩⟩,⟨⟨Z591,Z4150,(R (R Z7581 u25 25) u89 89),Z591⟩,⟨Z1480,Z4978,Z1480,Z1480⟩,⟨Z2217,Z5852,Z2217,Z2217⟩,⟨Z3141,Z6798,Z3141,Z3141⟩⟩,⟨⟨Z741,Z4442,Z741,Z741⟩,⟨(R u96 Z1643 96),Z5077,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2342,Z6114,Z2342,Z2342⟩,⟨Z3378,Z7009,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3439,Z7087,(R u1 Z41 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4522,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5139,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2378 112),(R Z6172 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z288,Z3675,(R Z7261 u74 74),Z288⟩,⟨Z1095,Z4757,Z1095,Z1095⟩,⟨(R u98 Z1955 98),Z5298,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6400,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z471,Z3885,(R (R Z7440 u25 25) u89 89),Z471⟩,⟨Z1333,Z4924,Z1333,Z1333⟩,⟨(R u112 Z2076 112),Z5624,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2924 113),Z6700,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z648,Z4242,(R Z7653 u85 85),Z648⟩,⟨(R u32 Z1531 32),Z5006,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),Z5974,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u118 Z3201 118),Z6853,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z154,Z3501,(R (R Z7119 u25 25) u89 89),Z154⟩,⟨(R u50 Z901 50),Z4586,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R Z1814 u97 97),Z5186,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u48 Z2410 48),(R Z6218 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3756,Z7323,(R (R Z326 u3 3) u5 5)⟩,⟨Z1155,Z4779,Z1155,Z1155⟩,⟨Z1989,Z5380,Z1989,Z1989⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6446,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z531,Z4034,(R (R Z7490 u25 25) u89 89),Z531⟩,⟨(R Z1407 u89 89),Z4940,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2128,Z5712,Z2128,Z2128⟩,⟨(R Z2993 u114 114),(R (R Z6737 u25 25) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z668,Z4314,(R (R Z7708 u25 25) u89 89),Z668⟩,⟨(R u32 Z1573 32),Z5031,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2300,(R Z6034 u74 74),Z2300,Z2300⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6910 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z176,Z3534,(R Z7187 u74 74),Z176⟩,⟨Z972,Z4674,Z972,Z972⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5214,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u48 Z2462 48),Z6282,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z347,Z3829,Z7374,Z347⟩,⟨(R Z1196 u85 85),Z4820,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2018,Z5487,Z2018,Z2018⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z6498 u25 25) u89 89),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z560,Z4102,Z7539,Z560⟩,⟨(R u96 Z1444 96),Z4961,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u98 Z2176 98),Z5813,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u116 Z3093 116),(R Z6767 u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z705,Z4394,Z7814,Z705⟩,⟨(R u96 Z1605 96),Z5062,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2329,Z6076,Z2329,Z2329⟩,⟨Z3328,Z6970,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3644,(R (R Z7215 u74 74) u85 85),(R Z244 u85 85)⟩,⟨(R u116 Z1019 116),Z4734,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1911,Z5242,Z1911,Z1911⟩,⟨(R u112 Z2481 112),Z6336,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z380,Z3866,(R (R Z7412 u25 25) u89 89),Z380⟩,⟨(R u96 Z1229 96),Z4905,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z5559,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2834,Z6586,Z2834,Z2834⟩⟩,⟨⟨(R Z613 u74 74),Z4166,Z7598,(R Z613 u74 74)⟩,⟨(R Z1489 u25 25),Z4983,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2228,Z5868,Z2228,Z2228⟩,⟨Z3150,Z6811,Z3150,Z3150⟩⟩,⟨⟨Z748,Z4458,Z748,Z748⟩,⟨(R u96 Z1647 96),Z5089,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2346,(R Z6124 u85 85),Z2346,Z2346⟩,⟨Z3393,(R Z7039 u74 74),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R Z7056 u85 85),(R u65 Z24 65)⟩,⟨Z764,Z4478,Z764,Z764⟩,⟨(R u96 Z1652 96),Z5097,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),Z6134,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z263,Z3654,(R (R Z7230 u74 74) u85 85),Z263⟩,⟨Z1029,Z4740,Z1029,Z1029⟩,⟨(R Z1922 u97 97),Z5263,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u112 Z2487 112),Z6350,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z392,Z3873,Z7420,Z392⟩,⟨(R u96 Z1241 96),Z4910,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z5565,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2839,Z6600,Z2839,Z2839⟩⟩,⟨⟨Z621,Z4190,Z7611,Z621⟩,⟨(R (R Z1514 u85 85) u89 89),Z4992,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2238 u123 123),Z5879,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3156,(R Z6822 u85 85),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,Z7099,(R u65 Z118 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4542,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5146,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2389 112),(R Z6182 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3699,(R Z7287 u74 74),(R Z296 u66 66)⟩,⟨Z1103,Z4768,Z1103,Z1103⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5309,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u116 Z2660 116),(R (R Z6407 u25 25) u89 89),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z477,Z3990,Z7457,Z477⟩,⟨(R (R Z1357 u74 74) u89 89),Z4929,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5671,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2958,Z6717,Z2958,Z2958⟩⟩,⟨⟨Z654,Z4270,(R Z7663 u85 85),Z654⟩,⟨(R u96 Z1546 96),Z5013,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),(R (R Z5986 u25 25) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3235,(R (R Z6890 u25 25) u89 89),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z159,Z3510,(R (R Z7127 u25 25) u89 89),Z159⟩,⟨(R (R Z932 u66 66) u114 114),Z4626,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1827,Z5196,Z1827,Z1827⟩,⟨(R u112 Z2431 112),Z6238,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z333,Z3762,(R Z7334 u85 85),Z333⟩,⟨Z1164,Z4794,Z1164,Z1164⟩,⟨Z2001,Z5419,Z2001,Z2001⟩,⟨(R u113 Z2719 113),(R Z6458 u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z539,Z4054,(R Z7504 u85 85),Z539⟩,⟨(R (R Z1412 u89 89) u123 123),Z4945,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R Z2135 u97 97),Z5731,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u59 Z3005 59),(R Z6748 u74 74),(R u59 Z3005 59),(R u59 Z3005 59)⟩⟩,⟨⟨Z677,Z4334,(R (R Z7717 u25 25) u89 89),Z677⟩,⟨(R u32 Z1578 32),Z5042,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6933,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3594,(R Z7193 u74 74),(R Z188 u66 66)⟩,⟨Z986,Z4694,Z986,Z986⟩,⟨(R u116 Z1863 116),Z5226,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2469 48),(R Z6304 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z352,Z3854,Z7396,Z352⟩,⟨Z1201,Z4848,Z1201,Z1201⟩,⟨Z2023,Z5524,Z2023,Z2023⟩,⟨Z2807,(R (R Z6518 u25 25) u89 89),Z2807,Z2807⟩⟩,⟨⟨Z565,Z4122,(R (R (R Z7567 u25 25) u85 85) u89 89),Z565⟩,⟨(R u96 Z1452 96),Z4970,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,Z5830,Z2202,Z2202⟩,⟨Z3109,Z6778,Z3109,Z3109⟩⟩,⟨⟨Z721,Z4414,Z721,Z721⟩,⟨(R u32 Z1629 32),Z5067,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2335,(R Z6102 u74 74),Z2335,Z2335⟩,⟨Z3339,(R (R Z6985 u25 25) u89 89),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3427,Z7064,(R u65 Z29 65)⟩,⟨Z771,Z4494,Z771,Z771⟩,⟨(R u96 Z1656 96),Z5111,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z6142,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z275,Z3661,(R (R (R Z7240 u25 25) u74 74) u89 89),Z275⟩,⟨(R u116 Z1035 116),Z4746,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5267,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u113 Z2515 113),Z6365,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z404,Z3877,(R Z7427 u85 85),Z404⟩,⟨(R u96 Z1247 96),Z4915,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z5580,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2866 u52 52) u54 54),Z6616,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4206,(R (R (R Z7634 u25 25) u85 85) u89 89),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z4996,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2242,Z5956,Z2242,Z2242⟩,⟨Z3181,(R (R Z6831 u25 25) u89 89),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,Z7106,(R u65 Z128 65)⟩,⟨Z883,Z4558,Z883,Z883⟩,⟨Z1796,Z5159,Z1796,Z1796⟩,⟨(R u48 Z2402 48),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z308,Z3706,(R (R Z7309 u25 25) u89 89),Z308⟩,⟨(R u118 Z1137 118),Z4772,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u98 Z1968 98),Z5342,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u116 Z2672 116),Z6416,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z481 u9 9),Z4006,Z7467,(R Z481 u9 9)⟩,⟨(R u59 Z1369 59),Z4933,(R u59 Z1369 59),(R u59 Z1369 59)⟩,⟨Z2110,Z5684,Z2110,Z2110⟩,⟨Z2965,Z6723,Z2965,Z2965⟩⟩,⟨⟨Z659,Z4286,(R Z7682 u85 85),Z659⟩,⟨(R u96 Z1556 96),Z5017,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),Z6004,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3258 u123 123),(R Z6901 u74 74),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3521,Z7148,(R Z163 u3 3)⟩,⟨Z941,Z4642,Z941,Z941⟩,⟨(R u98 Z1846 98),Z5202,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2435 112),(R Z6248 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z340,Z3821,(R (R Z7346 u25 25) u89 89),Z340⟩,⟨Z1180,Z4807,Z1180,Z1180⟩,⟨Z2007,Z5430,Z2007,Z2007⟩,⟨(R u118 Z2775 118),(R Z6466 u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z544,Z4070,(R (R Z7514 u25 25) u89 89),Z544⟩,⟨(R u32 Z1420 32),Z4949,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2159,Z5745,Z2159,Z2159⟩,⟨(R u59 (R (R Z3020 u51 51) u57 57) 59),(R Z6755 u74 74),(R u59 (R (R Z3020 u51 51) u57 57) 59),(R u59 (R (R Z3020 u51 51) u57 57) 59)⟩⟩,⟨⟨Z681,Z4362,Z7769,Z681⟩,⟨(R u32 Z1582 32),Z5055,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,(R Z6056 u85 85),Z2314,Z2314⟩,⟨Z3321,(R (R Z6948 u25 25) u89 89),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3615,(R (R Z7203 u74 74) u85 85),(R Z193 u66 66)⟩,⟨Z991,Z4710,Z991,Z991⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5233,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2474 112),Z6314,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z359,Z3858,Z7402,Z359⟩,⟨(R u32 Z1210 32),Z4868,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2027,Z5534,Z2027,Z2027⟩,⟨Z2820,(R (R Z6529 u25 25) u89 89),Z2820,Z2820⟩⟩,⟨⟨Z579,Z4138,(R Z7577 u85 85),Z579⟩,⟨Z1463,Z4974,Z1463,Z1463⟩,⟨(R u59 Z2206 59),Z5836,(R u59 Z2206 59),(R u59 Z2206 59)⟩,⟨Z3132,(R Z6794 u85 85),Z3132,Z3132⟩⟩,⟨⟨Z737,Z4430,Z737,Z737⟩,⟨(R u32 Z1637 32),Z5071,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2339,Z6110,Z2339,Z2339⟩,⟨Z3357,Z7001,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3434,(R Z7083 u85 85),(R u1 Z37 1)⟩,⟨Z775,Z4510,Z775,Z775⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5126,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2375 112),Z6158,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z282,Z3668,(R (R (R Z7247 u25 25) u74 74) u89 89),Z282⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4752,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1951 98),Z5286,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6372,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R (R Z7435 u25 25) u89 89),(R u65 Z450 65)⟩,⟨Z1327,Z4921,Z1327,Z1327⟩,⟨(R u112 Z2071 112),Z5592,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z2872 116),Z6641,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z645,Z4230,(R (R (R Z7640 u25 25) u85 85) u89 89),Z645⟩,⟨(R u32 Z1522 32),Z5001,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),(R Z5964 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3191,(R (R Z6838 u25 25) u89 89),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z141,Z3464,(R Z7111 u85 85),Z141⟩,⟨(R u50 Z898 50),Z4574,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1809,Z5183,Z1809,Z1809⟩,⟨(R u48 Z2406 48),(R Z6202 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3733,Z7319,(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1142 u85 85),Z4776,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1978,Z5375,Z1978,Z1978⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6434,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z518,Z4022,Z7485,Z518⟩,⟨(R u59 Z1380 59),Z4937,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨Z2116,Z5704,Z2116,Z2116⟩,⟨Z2985,Z6734,Z2985,Z2985⟩⟩,⟨⟨Z665,Z4302,(R (R Z7702 u25 25) u89 89),Z665⟩,⟨(R u96 Z1560 96),Z5023,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),Z6026,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,(R (R Z6905 u74 74) u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z173,Z3530,(R (R (R Z7177 u25 25) u74 74) u89 89),Z173⟩,⟨Z967,Z4658,Z967,Z967⟩,⟨(R u116 Z1852 116),Z5211,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2457 48),Z6262,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z344,Z3826,Z7363,Z344⟩,⟨Z1192,Z4817,Z1192,Z1192⟩,⟨Z2014,Z5464,Z2014,Z2014⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6484 u85 85),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z551,Z4090,(R (R Z7521 u25 25) u89 89),Z551⟩,⟨(R u32 Z1431 32),Z4957,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u98 Z2167 98),Z5788,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3052,(R Z6763 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z694,Z4378,Z7781,Z694⟩,⟨(R u96 Z1602 96),Z5059,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2326,Z6068,Z2326,Z2326⟩,⟨Z3325,(R (R Z6960 u25 25) u89 89),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3619,(R Z7208 u74 74),(R u65 Z231 65)⟩,⟨(R Z1015 u52 52),Z4726,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1901,Z5237,Z1901,Z1901⟩,⟨(R u112 Z2478 112),Z6322,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z377,Z3862,Z7408,Z377⟩,⟨(R u32 Z1218 32),Z4900,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z5540,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2829,Z6570,Z2829,Z2829⟩⟩,⟨⟨Z600,Z4154,(R (R Z7584 u25 25) u89 89),Z600⟩,⟨Z1481,Z4979,Z1481,Z1481⟩,⟨Z2219,Z5859,Z2219,Z2219⟩,⟨Z3143,(R Z6806 u85 85),Z3143,Z3143⟩⟩,⟨⟨Z742,Z4446,Z742,Z742⟩,⟨(R u96 Z1644 96),Z5078,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2343,Z6118,Z2343,Z2343⟩,⟨Z3380,Z7018,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3443,Z7091,(R u1 Z43 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4526,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5141,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2385 112),(R Z6174 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z289,Z3677,(R Z7262 u74 74),Z289⟩,⟨Z1096,Z4758,Z1096,Z1096⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5303,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u113 Z2613 113),(R Z6402 u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z472,Z3974,(R (R Z7441 u25 25) u89 89),Z472⟩,⟨Z1348,Z4925,Z1348,Z1348⟩,⟨Z2079,Z5649,Z2079,Z2079⟩,⟨(R u113 Z2927 113),Z6708,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z650,Z4250,(R Z7656 u85 85),Z650⟩,⟨(R u32 Z1532 32),Z5007,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z5978,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u118 Z3202 118),Z6855,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z155,Z3503,(R (R Z7120 u25 25) u89 89),Z155⟩,⟨(R u50 Z902 50),Z4606,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R Z1815 u97 97),Z5189,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u48 Z2411 48),(R Z6220 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z328,Z3758,Z7325,Z328⟩,⟨Z1159,Z4782,Z1159,Z1159⟩,⟨Z1990,Z5391,Z1990,Z1990⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6448,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4038,Z7492,(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1408 u89 89) u123 123),Z4941,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R Z2130 u97 97),Z5720,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2994 u114 114),Z6739,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z669,Z4318,(R (R Z7709 u25 25) u89 89),Z669⟩,⟨(R u32 Z1574 32),Z5033,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2303,(R Z6035 u74 74),Z2303,Z2303⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6914 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z177,Z3540,(R Z7188 u74 74),Z177⟩,⟨Z979,Z4678,Z979,Z979⟩,⟨(R u98 Z1857 98),Z5217,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u48 Z2463 48),Z6293,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z348,Z3830,Z7376,Z348⟩,⟨(R Z1197 u85 85),Z4822,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2019,Z5505,Z2019,Z2019⟩,⟨Z2787,(R (R Z6501 u25 25) u89 89),Z2787,Z2787⟩⟩,⟨⟨Z561,Z4106,Z7542,Z561⟩,⟨(R u96 Z1445 96),Z4966,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u98 Z2179 98),Z5815,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u116 Z3098 116),(R (R Z6768 u25 25) u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z706,Z4398,Z7816,Z706⟩,⟨(R u96 Z1606 96),Z5063,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2330,Z6085,Z2330,Z2330⟩,⟨Z3331,(R (R (R Z6971 u25 25) u85 85) u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z247,Z3645,(R (R (R Z7216 u25 25) u74 74) u89 89),Z247⟩,⟨(R u116 Z1022 116),Z4735,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1912,Z5250,Z1912,Z1912⟩,⟨(R u112 Z2482 112),Z6338,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z383,Z3868,Z7414,Z383⟩,⟨(R u96 Z1232 96),Z4906,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),Z5560,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2835,Z6588,Z2835,Z2835⟩⟩,⟨⟨(R Z614 u74 74),Z4170,Z7601,(R Z614 u74 74)⟩,⟨Z1490,Z4985,Z1490,Z1490⟩,⟨Z2230,Z5870,Z2230,Z2230⟩,⟨Z3151,Z6814,Z3151,Z3151⟩⟩,⟨⟨Z749,Z4462,Z749,Z749⟩,⟨(R u96 Z1648 96),Z5091,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2347,(R (R Z6126 u25 25) u89 89),Z2347,Z2347⟩,⟨Z3394,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R (R Z7057 u25 25) u89 89),(R u65 Z25 65)⟩,⟨Z765,Z4482,Z765,Z765⟩,⟨(R u96 Z1653 96),Z5100,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),Z6136,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z267,Z3656,(R (R Z7234 u74 74) u85 85),Z267⟩,⟨(R u116 Z1030 116),Z4742,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1923 u97 97),Z5264,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2511 113),(R Z6354 u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z398,Z3874,Z7422,Z398⟩,⟨(R u96 Z1242 96),Z4911,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z5574,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2840,Z6601,Z2840,Z2840⟩⟩,⟨⟨Z622,Z4194,Z7614,Z622⟩,⟨(R Z1515 u89 89),Z4993,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2239 u123 123),(R Z5907 u85 85),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3157,(R Z6826 u85 85),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,Z7100,(R u65 Z125 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4546,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5147,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2390 112),(R Z6184 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3701,(R Z7291 u74 74),(R Z298 u66 66)⟩,⟨(R Z1119 u54 54),Z4769,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u98 Z1963 98),Z5312,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u116 Z2662 116),(R (R Z6408 u25 25) u89 89),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z478,Z3994,Z7458,Z478⟩,⟨(R (R Z1358 u74 74) u89 89),Z4930,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5679,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2959,Z6718,Z2959,Z2959⟩⟩,⟨⟨Z656,Z4274,(R Z7664 u85 85),Z656⟩,⟨(R u96 Z1547 96),Z5014,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),Z5996,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3251,Z6894,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z160,Z3514,Z7138,Z160⟩,⟨(R (R Z933 u66 66) u114 114),Z4630,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R Z1843 u52 52),Z5197,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2432 112),Z6240,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z334,Z3763,(R Z7336 u85 85),Z334⟩,⟨Z1165,Z4799,Z1165,Z1165⟩,⟨Z2002,Z5422,Z2002,Z2002⟩,⟨(R u113 Z2724 113),(R Z6460 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z541,Z4058,(R Z7505 u85 85),Z541⟩,⟨Z1413,Z4946,Z1413,Z1413⟩,⟨Z2136,Z5733,Z2136,Z2136⟩,⟨(R u59 Z3006 59),(R Z6750 u74 74),(R u59 Z3006 59),(R u59 Z3006 59)⟩⟩,⟨⟨Z678,Z4346,(R (R Z7727 u25 25) u89 89),Z678⟩,⟨(R u32 Z1579 32),Z5044,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2311,Z6050,Z2311,Z2311⟩,⟨Z3317,(R (R Z6935 u25 25) u89 89),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3595,(R Z7198 u74 74),(R Z189 u66 66)⟩,⟨Z988,Z4698,Z988,Z988⟩,⟨(R u116 Z1864 116),Z5227,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u48 Z2471 48),(R (R Z6306 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z353,Z3855,Z7398,Z353⟩,⟨(R u32 Z1203 32),Z4854,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2024,Z5526,Z2024,Z2024⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6520 u25 25) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z567,Z4126,(R Z7569 u85 85),Z567⟩,⟨(R u96 Z1456 96),Z4971,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u59 Z2203 59),Z5831,(R u59 Z2203 59),(R u59 Z2203 59)⟩,⟨Z3115,Z6779,Z3115,Z3115⟩⟩,⟨⟨(R Z723 u74 74),Z4418,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1630 32),Z5068,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2336,(R Z6104 u74 74),Z2336,Z2336⟩,⟨Z3341,(R (R Z6988 u25 25) u89 89),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3430,(R (R Z7071 u25 25) u89 89),(R u65 Z31 65)⟩,⟨Z772,Z4498,Z772,Z772⟩,⟨(R u96 Z1657 96),Z5114,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2362 48),Z6153,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z276,Z3663,(R (R (R Z7241 u25 25) u74 74) u89 89),Z276⟩,⟨Z1036,Z4749,Z1036,Z1036⟩,⟨(R Z1946 u34 34),Z5277,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2517 113),Z6366,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z405,Z3878,(R Z7430 u85 85),Z405⟩,⟨Z1250,Z4916,Z1250,Z1250⟩,⟨(R u112 Z2065 112),Z5583,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 (R u116 Z2867 116) 118),Z6617,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4210,(R (R (R Z7635 u25 25) u85 85) u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨Z1519,Z4997,Z1519,Z1519⟩,⟨(R u48 Z2243 48),Z5958,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3182 u54 54),(R (R Z6832 u25 25) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3460,(R (R (R Z7107 u25 25) u85 85) u89 89),(R u65 Z129 65)⟩,⟨Z894,Z4562,Z894,Z894⟩,⟨Z1797,Z5160,Z1797,Z1797⟩,⟨(R u48 Z2403 48),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z309,Z3708,Z7311,Z309⟩,⟨(R u118 Z1139 118),Z4773,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5353,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u116 Z2673 116),Z6418,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z483 u9 9),Z4010,Z7470,(R Z483 u9 9)⟩,⟨(R u59 Z1370 59),Z4934,(R u59 Z1370 59),(R u59 Z1370 59)⟩,⟨Z2112,Z5686,Z2112,Z2112⟩,⟨Z2976,Z6724,Z2976,Z2976⟩⟩,⟨⟨Z660,Z4290,(R (R Z7697 u25 25) u89 89),Z660⟩,⟨(R u96 Z1557 96),Z5018,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),Z6014,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3260 u123 123),(R Z6902 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3524,Z7149,(R Z164 u3 3)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4646,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5203,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u112 Z2436 112),(R (R Z6250 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z341,Z3823,(R (R Z7349 u25 25) u89 89),Z341⟩,⟨Z1181,Z4808,Z1181,Z1181⟩,⟨Z2009,Z5453,Z2009,Z2009⟩,⟨(R u118 Z2776 118),(R Z6468 u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z545,Z4074,(R (R Z7515 u25 25) u89 89),Z545⟩,⟨(R u32 Z1425 32),Z4950,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2162 u34 34),Z5746,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u59 (R (R Z3021 u51 51) u57 57) 59),(R Z6756 u74 74),(R u59 (R (R Z3021 u51 51) u57 57) 59),(R u59 (R (R Z3021 u51 51) u57 57) 59)⟩⟩,⟨⟨Z689,Z4366,Z7773,Z689⟩,⟨(R u96 Z1599 96),Z5056,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2315,(R (R Z6058 u25 25) u89 89),Z2315,Z2315⟩,⟨Z3322,Z6950,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3616,(R (R (R Z7204 u25 25) u74 74) u89 89),(R u65 Z221 65)⟩,⟨Z992,Z4714,Z992,Z992⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5234,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2475 112),Z6316,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z360,Z3859,Z7403,Z360⟩,⟨(R u32 Z1212 32),Z4870,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,Z5537,Z2028,Z2028⟩,⟨Z2821,(R (R Z6530 u25 25) u89 89),Z2821,Z2821⟩⟩,⟨⟨Z588,Z4142,(R (R Z7579 u25 25) u89 89),Z588⟩,⟨Z1466,Z4976,Z1466,Z1466⟩,⟨(R u59 Z2208 59),Z5837,(R u59 Z2208 59),(R u59 Z2208 59)⟩,⟨Z3134,(R (R Z6795 u25 25) u89 89),Z3134,Z3134⟩⟩,⟨⟨Z739,Z4434,Z739,Z739⟩,⟨(R u32 Z1639 32),Z5072,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2340,Z6112,Z2340,Z2340⟩,⟨Z3372,Z7005,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3436,(R (R Z7084 u25 25) u89 89),(R u1 Z38 1)⟩,⟨Z777,Z4514,Z777,Z777⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5132,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2376 112),Z6160,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z283,Z3670,(R Z7257 u74 74),Z283⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4753,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1953 118),Z5288,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6385,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3882,(R (R Z7436 u25 25) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1328 u25 25),Z4922,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2073 112),Z5597,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u118 (R u116 Z2878 116) 118),Z6649,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z646,Z4234,(R (R (R Z7642 u25 25) u85 85) u89 89),Z646⟩,⟨(R u32 Z1523 32),Z5002,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),Z5966,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u118 Z3192 118),Z6848,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨Z152,Z3465,(R Z7114 u85 85),Z152⟩,⟨(R u50 Z899 50),Z4578,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1812 u97 97),Z5184,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2407 48),(R Z6204 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3735,(R Z7320 u85 85),(R (R Z322 u3 3) u5 5)⟩,⟨Z1148,Z4777,Z1148,Z1148⟩,⟨Z1981,Z5376,Z1981,Z1981⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6436,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z519,Z4026,Z7487,Z519⟩,⟨Z1394,Z4938,Z1394,Z1394⟩,⟨Z2119,Z5706,Z2119,Z2119⟩,⟨Z2988,Z6735,Z2988,Z2988⟩⟩,⟨⟨Z666,Z4306,(R (R Z7704 u25 25) u89 89),Z666⟩,⟨(R u96 Z1561 96),Z5029,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2292,Z6029,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z6906 u25 25) u74 74) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z174,Z3531,(R Z7184 u74 74),Z174⟩,⟨Z968,Z4662,Z968,Z968⟩,⟨Z1853,Z5212,Z1853,Z1853⟩,⟨(R u48 Z2458 48),Z6266,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z345,Z3827,Z7366,Z345⟩,⟨Z1193,Z4818,Z1193,Z1193⟩,⟨Z2015,Z5473,Z2015,Z2015⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6492 u85 85),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z557,Z4094,Z7531,Z557⟩,⟨(R u32 Z1432 32),Z4958,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2168,Z5795,Z2168,Z2168⟩,⟨(R Z3078 u52 52),Z6764,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z695,Z4382,Z7791,Z695⟩,⟨(R u96 Z1603 96),Z5060,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2327,Z6070,Z2327,Z2327⟩,⟨Z3326,Z6967,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3620,(R Z7211 u74 74),(R u65 Z233 65)⟩,⟨Z1017,Z4730,Z1017,Z1017⟩,⟨Z1905,Z5239,Z1905,Z1905⟩,⟨(R u112 Z2479 112),Z6324,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z378,Z3863,Z7410,Z378⟩,⟨(R u32 Z1219 32),Z4903,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z5541,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2832,Z6572,Z2832,Z2832⟩⟩,⟨⟨Z601,Z4158,(R (R Z7585 u25 25) u89 89),Z601⟩,⟨Z1486,Z4980,Z1486,Z1486⟩,⟨Z2224,Z5862,Z2224,Z2224⟩,⟨Z3144,(R (R Z6807 u25 25) u89 89),Z3144,Z3144⟩⟩,⟨⟨Z745,Z4450,Z745,Z745⟩,⟨(R u96 Z1645 96),Z5083,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2344,Z6120,Z2344,Z2344⟩,⟨Z3384,Z7019,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3445,Z7092,(R u65 Z115 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4530,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5143,Z1765,Z1765⟩,⟨(R u112 Z2386 112),(R Z6176 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z293,Z3680,(R Z7264 u74 74),Z293⟩,⟨Z1098,Z4760,Z1098,Z1098⟩,⟨(R u98 Z1957 98),Z5304,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2614 113),(R Z6404 u85 85),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z473,Z3978,(R (R Z7443 u25 25) u89 89),Z473⟩,⟨(R (R Z1354 u74 74) u89 89),Z4926,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2083,Z5652,Z2083,Z2083⟩,⟨(R u113 Z2936 113),Z6713,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z651,Z4258,(R Z7657 u85 85),Z651⟩,⟨(R u32 Z1533 32),Z5009,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),Z5980,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,Z6882,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z156,Z3505,(R (R Z7121 u25 25) u89 89),Z156⟩,⟨Z920,Z4610,Z920,Z920⟩,⟨(R Z1817 u97 97),Z5192,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2428 112),(R Z6224 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z329,Z3759,Z7328,Z329⟩,⟨Z1160,Z4784,Z1160,Z1160⟩,⟨Z1993,Z5414,Z1993,Z1993⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R (R Z6449 u25 25) u85 85) u89 89),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4042,Z7493,(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1409 u89 89) u123 123),Z4942,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R Z2131 u97 97),Z5724,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z2996 u114 114),Z6741,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z670,Z4322,(R (R Z7711 u25 25) u89 89),Z670⟩,⟨(R u32 Z1575 32),Z5034,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2304,(R Z6036 u74 74),Z2304,Z2304⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6916 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3564,(R Z7189 u74 74),Z184⟩,⟨Z980,Z4682,Z980,Z980⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5222,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u48 Z2464 48),Z6294,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z349,Z3831,Z7379,Z349⟩,⟨(R Z1198 u85 85),Z4825,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2020,Z5508,Z2020,Z2020⟩,⟨Z2795,(R (R Z6502 u25 25) u89 89),Z2795,Z2795⟩⟩,⟨⟨Z562,Z4110,Z7545,Z562⟩,⟨(R u96 Z1446 96),Z4967,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2185 u74 74),Z5816,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3101 u123 123),Z6770,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R Z718 u74 74),Z4402,Z7827,(R Z718 u74 74)⟩,⟨(R u96 Z1607 96),Z5064,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z6086,Z2332,Z2332⟩,⟨Z3333,(R Z6975 u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z259,Z3647,(R Z7224 u74 74),Z259⟩,⟨(R u116 Z1024 116),Z4736,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1918 u97 97),Z5252,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u112 Z2483 112),Z6340,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z385,Z3869,Z7415,Z385⟩,⟨(R u96 Z1235 96),Z4907,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z5561,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2836,Z6590,Z2836,Z2836⟩⟩,⟨⟨Z616,Z4174,Z7604,Z616⟩,⟨Z1502,Z4986,Z1502,Z1502⟩,⟨Z2233,Z5871,Z2233,Z2233⟩,⟨Z3152,(R (R (R Z6818 u25 25) u85 85) u89 89),Z3152,Z3152⟩⟩,⟨⟨Z761,Z4466,Z761,Z761⟩,⟨(R u96 Z1649 96),Z5092,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2348,(R (R Z6127 u25 25) u89 89),Z2348,Z2348⟩,⟨Z3395,(R Z7045 u74 74),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3417,Z7059,(R u65 Z26 65)⟩,⟨Z766,Z4486,Z766,Z766⟩,⟨(R u96 Z1654 96),Z5106,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2359 48),Z6138,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R Z270 u5 5),Z3658,(R (R Z7235 u74 74) u85 85),(R Z270 u5 5)⟩,⟨(R u116 Z1031 116),Z4743,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1924,Z5265,Z1924,Z1924⟩,⟨(R u113 Z2512 113),(R (R Z6357 u25 25) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z401,Z3875,(R (R (R Z7423 u25 25) u85 85) u89 89),Z401⟩,⟨(R u96 Z1244 96),Z4912,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z5576,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2862 u52 52) u54 54),Z6602,(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z628,Z4198,Z7617,Z628⟩,⟨(R Z1516 u85 85),Z4994,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2240 u123 123),Z5919,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3179 u54 54),(R Z6828 u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,Z7103,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4550,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5148,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2399,(R (R Z6186 u74 74) u85 85),Z2399,Z2399⟩⟩,⟨⟨(R Z299 u66 66),Z3703,Z7294,(R Z299 u66 66)⟩,⟨(R Z1121 u54 54),Z4770,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1966 118),Z5330,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u116 Z2664 116),Z6413,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z479,Z3998,Z7460,Z479⟩,⟨(R Z1359 u74 74),Z4931,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5681,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u50 Z2961 50),(R (R Z6720 u25 25) u89 89),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z657,Z4278,(R Z7666 u85 85),Z657⟩,⟨(R u96 Z1548 96),Z5015,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),Z5998,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3252,Z6897,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z161,Z3515,Z7141,Z161⟩,⟨(R (R Z934 u66 66) u114 114),Z4634,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5198,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2433 112),Z6244,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z335,Z3764,(R (R Z7344 u25 25) u89 89),Z335⟩,⟨Z1167,Z4803,Z1167,Z1167⟩,⟨Z2004,Z5423,Z2004,Z2004⟩,⟨(R u118 Z2764 118),(R Z6462 u85 85),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z542,Z4062,(R Z7508 u85 85),Z542⟩,⟨(R u32 Z1414 32),Z4947,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2146,Z5743,Z2146,Z2146⟩,⟨(R u59 Z3009 59),(R (R Z6752 u74 74) u85 85),(R u59 Z3009 59),(R u59 Z3009 59)⟩⟩,⟨⟨Z679,Z4350,(R (R Z7729 u25 25) u89 89),Z679⟩,⟨(R u32 Z1580 32),Z5046,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,Z6052,Z2312,Z2312⟩,⟨Z3319,Z6946,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3613,(R Z7201 u74 74),(R Z190 u66 66)⟩,⟨Z989,Z4702,Z989,Z989⟩,⟨Z1871,Z5228,Z1871,Z1871⟩,⟨(R u112 Z2472 112),(R (R Z6307 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z354,Z3856,(R Z7399 u85 85),Z354⟩,⟨(R u32 Z1206 32),Z4859,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2025,Z5529,Z2025,Z2025⟩,⟨(R Z2811 u53 53),(R (R Z6522 u25 25) u89 89),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z568,Z4130,(R Z7570 u85 85),Z568⟩,⟨(R u96 Z1457 96),Z4972,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,Z5833,Z2204,Z2204⟩,⟨Z3121,Z6780,Z3121,Z3121⟩⟩,⟨⟨Z724,Z4422,Z724,Z724⟩,⟨(R u32 Z1634 32),Z5069,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2337,Z6106,Z2337,Z2337⟩,⟨Z3351,(R (R Z6989 u25 25) u89 89),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3432,Z7078,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z773,Z4502,Z773,Z773⟩,⟨(R u96 Z1658 96),Z5116,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),Z6154,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z277,Z3665,(R (R (R Z7244 u25 25) u74 74) u89 89),Z277⟩,⟨Z1044,Z4750,Z1044,Z1044⟩,⟨(R Z1948 u54 54),Z5279,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2519 113),Z6368,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3879,(R Z7431 u85 85),(R u65 Z443 65)⟩,⟨Z1307,Z4917,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z5585,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z2869 118),Z6620,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4214,(R (R (R Z7636 u25 25) u85 85) u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z4999,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2247 48),Z5960,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3184 u54 54),(R (R Z6835 u25 25) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,(R Z7109 u85 85),(R u65 Z130 65)⟩,⟨Z895,Z4566,Z895,Z895⟩,⟨Z1798,Z5164,Z1798,Z1798⟩,⟨(R u48 Z2404 48),(R Z6198 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z310,Z3710,Z7312,Z310⟩,⟨(R u118 Z1140 118),Z4774,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1970 118),Z5362,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u116 Z2674 116),Z6420,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z484 u9 9),Z4014,Z7471,(R Z484 u9 9)⟩,⟨Z1377,Z4935,Z1377,Z1377⟩,⟨Z2113,Z5692,Z2113,Z2113⟩,⟨Z2978,(R Z6731 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z663,Z4294,(R (R Z7698 u25 25) u89 89),Z663⟩,⟨(R u96 Z1558 96),Z5019,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),Z6016,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3261,(R Z6903 u74 74),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3525,Z7154,(R Z165 u3 3)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4650,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1848 98),Z5206,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2437 112),(R (R Z6252 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z342,Z3824,(R (R Z7350 u25 25) u89 89),Z342⟩,⟨Z1184,Z4814,Z1184,Z1184⟩,⟨Z2010,Z5454,Z2010,Z2010⟩,⟨(R u118 Z2780 118),(R Z6478 u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z548,Z4078,(R (R Z7518 u25 25) u89 89),Z548⟩,⟨(R u32 Z1426 32),Z4951,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u98 Z2164 98),Z5749,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u59 (R (R Z3023 u51 51) u57 57) 59),(R Z6757 u74 74),(R u59 (R (R Z3023 u51 51) u57 57) 59),(R u59 (R (R Z3023 u51 51) u57 57) 59)⟩⟩,⟨⟨Z692,Z4370,Z7775,Z692⟩,⟨(R u96 Z1600 96),Z5057,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2318,Z6065,Z2318,Z2318⟩,⟨Z3323,Z6952,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3617,(R Z7206 u74 74),(R u65 Z225 65)⟩,⟨Z1010,Z4718,Z1010,Z1010⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5235,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2476 112),Z6318,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z366,Z3860,Z7404,Z366⟩,⟨(R u32 Z1215 32),Z4875,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2029,Z5538,Z2029,Z2029⟩,⟨Z2822,(R (R Z6532 u25 25) u89 89),Z2822,Z2822⟩⟩,⟨⟨Z590,Z4146,(R (R Z7580 u25 25) u89 89),Z590⟩,⟨Z1476,Z4977,Z1476,Z1476⟩,⟨(R u59 Z2209 59),Z5849,(R u59 Z2209 59),(R u59 Z2209 59)⟩,⟨Z3135,Z6797,Z3135,Z3135⟩⟩,⟨⟨Z740,Z4438,Z740,Z740⟩,⟨(R u32 Z1642 32),Z5073,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2341,Z6113,Z2341,Z2341⟩,⟨Z3375,Z7006,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3437,Z7086,(R u1 Z40 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4518,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5137,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2377 112),Z6168,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z287,Z3672,(R Z7258 u74 74),Z287⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4754,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1954,Z5291,Z1954,Z1954⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6388,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z470,Z3883,(R (R Z7437 u25 25) u89 89),Z470⟩,⟨(R Z1330 u25 25),Z4923,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2074 112),Z5603,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6692,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z647,Z4238,(R Z7652 u85 85),Z647⟩,⟨(R u32 Z1530 32),Z5004,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),Z5968,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3193 118),Z6849,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z153,Z3500,(R Z7115 u85 85),Z153⟩,⟨Z900,Z4582,Z900,Z900⟩,⟨(R Z1813 u97 97),Z5185,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u48 Z2408 48),(R Z6206 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3739,(R (R Z7321 u25 25) u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨Z1151,Z4778,Z1151,Z1151⟩,⟨Z1988,Z5379,Z1988,Z1988⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6440,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z522,Z4030,(R Z7489 u85 85),Z522⟩,⟨Z1403,Z4939,Z1403,Z1403⟩,⟨Z2121,Z5707,Z2121,Z2121⟩,⟨Z2991,(R Z6736 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z667,Z4310,(R (R Z7705 u25 25) u89 89),Z667⟩,⟨Z1572,Z5030,Z1572,Z1572⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6909 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z175,Z3533,(R Z7185 u74 74),Z175⟩,⟨Z970,Z4666,Z970,Z970⟩,⟨(R u116 Z1854 116),Z5213,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2460 48),Z6280,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z346,Z3828,Z7367,Z346⟩,⟨(R Z1195 u85 85),Z4819,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2016,Z5484,Z2016,Z2016⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z6497 u25 25) u89 89),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z559,Z4098,Z7532,Z559⟩,⟨(R u96 Z1440 96),Z4960,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u98 Z2170 98),Z5810,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u116 Z3092 116),Z6766,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z697,Z4390,Z7802,Z697⟩,⟨(R u96 Z1604 96),Z5061,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2328,Z6074,Z2328,Z2328⟩,⟨Z3327,Z6968,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3642,(R Z7212 u74 74),(R u65 Z238 65)⟩,⟨Z1018,Z4733,Z1018,Z1018⟩,⟨Z1906,Z5241,Z1906,Z1906⟩,⟨(R u112 Z2480 112),Z6334,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z379,Z3864,(R Z7411 u85 85),Z379⟩,⟨(R u32 Z1221 32),Z4904,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z5558,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2833,Z6574,Z2833,Z2833⟩⟩,⟨⟨(R Z612 u74 74),Z4162,(R (R Z7587 u25 25) u89 89),(R Z612 u74 74)⟩,⟨(R Z1488 u25 25),Z4981,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2226,Z5865,Z2226,Z2226⟩,⟨Z3147,Z6809,Z3147,Z3147⟩⟩,⟨⟨Z747,Z4454,Z747,Z747⟩,⟨(R u96 Z1646 96),Z5088,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2345,(R Z6122 u85 85),Z2345,Z2345⟩,⟨Z3385,Z7031,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3446,(R (R Z7096 u25 25) u89 89),(R u65 Z116 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4534,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z5144,Z1770,Z1770⟩,⟨(R u112 Z2387 112),(R Z6178 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3683,(R Z7265 u74 74),(R Z294 u66 66)⟩,⟨Z1100,Z4762,Z1100,Z1100⟩,⟨(R u118 Z1958 118),Z5305,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2617 113),(R (R Z6405 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z475,Z3982,Z7453,Z475⟩,⟨(R Z1355 u89 89),Z4927,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2084,Z5658,Z2084,Z2084⟩,⟨Z2946,(R Z6714 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z652,Z4262,(R Z7659 u85 85),Z652⟩,⟨(R u32 Z1534 32),Z5010,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),(R Z5982 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,(R Z6884 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z157,Z3506,(R (R Z7124 u25 25) u89 89),Z157⟩,⟨(R Z930 u66 66),Z4614,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1818,Z5194,Z1818,Z1818⟩,⟨(R u112 Z2429 112),(R Z6230 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z330,Z3760,Z7331,Z330⟩,⟨Z1161,Z4785,Z1161,Z1161⟩,⟨Z1994,Z5416,Z1994,Z1994⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R (R Z6450 u25 25) u85 85) u89 89),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4046,(R (R (R Z7501 u25 25) u85 85) u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1410 u89 89) u123 123),Z4943,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R Z2133 u97 97),Z5727,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2997 u114 114),Z6744,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z671,Z4326,(R (R Z7714 u25 25) u89 89),Z671⟩,⟨(R u32 Z1576 32),Z5035,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2305,Z6040,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6921 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3566,(R (R Z7190 u74 74) u85 85),Z185⟩,⟨Z984,Z4686,Z984,Z984⟩,⟨(R u98 Z1859 98),Z5223,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u48 Z2465 48),Z6298,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z350,Z3832,Z7392,Z350⟩,⟨Z1199,Z4843,Z1199,Z1199⟩,⟨Z2021,Z5513,Z2021,Z2021⟩,⟨Z2796,(R (R Z6504 u25 25) u89 89),Z2796,Z2796⟩⟩,⟨⟨Z563,Z4114,Z7551,Z563⟩,⟨(R u96 Z1450 96),Z4968,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z5825,Z2189,Z2189⟩,⟨Z3105,Z6771,Z3105,Z3105⟩⟩,⟨⟨(R Z719 u74 74),Z4406,Z7831,(R Z719 u74 74)⟩,⟨(R u96 Z1608 96),Z5065,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z6092,Z2333,Z2333⟩,⟨Z3335,(R (R Z6983 u25 25) u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z261,Z3649,(R (R (R (R Z7227 u25 25) u74 74) u85 85) u89 89),Z261⟩,⟨(R u116 Z1025 116),Z4737,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1919 u97 97),Z5259,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u112 Z2484 112),Z6348,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z389,Z3871,Z7416,Z389⟩,⟨(R u96 Z1236 96),Z4908,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z5563,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2837,Z6592,Z2837,Z2837⟩⟩,⟨⟨(R Z617 u74 74),Z4178,Z7605,(R Z617 u74 74)⟩,⟨Z1508,Z4988,Z1508,Z1508⟩,⟨(R Z2236 u123 123),Z5872,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3153,(R Z6820 u85 85),Z3153,Z3153⟩⟩,⟨⟨Z762,Z4470,Z762,Z762⟩,⟨(R u96 Z1650 96),Z5094,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),(R (R Z6128 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,(R Z7049 u74 74),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40743 ok40743)
