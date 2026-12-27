import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s32728 : Store4 := (node (node (node (node (node (node (lf 11342651537) (lf 7526956208386795044880) (lf 11342651537) (lf 11342651537)) (node (lf 16174686383) (lf 9150548929844295155764) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967755) (lf 1044932977064558625) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063198040236) (lf 8560027925209495666714) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 46182978256917) (lf 7526983234382605828120) (lf 46182978256917) (lf 46182978256917)) (node (lf 12819292339) (lf 9372081008709192351820) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406084) (lf 7453178237092054122508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618382004) (lf 1071947981786038308) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8117288054694580748428) (lf 9371873816738053865500) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 11141234817) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956382669815962) (lf 882786900355088404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 1126007670123216964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15637881001) (lf 7379508369780556333096) (lf 15637881001) (lf 15637881001)) (node (lf 1613893) (lf 801730896981164065) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 945866981952340042) (lf 2105553) (lf 2105553)) (node (lf 3506477) (lf 9224480020227832070194) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1400987) (lf 7379409277394614468624) (lf 1400987) (lf 1400987)) (node (lf 102266796671155) (lf 9371900852629469298742) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965201) (lf 1157552661139882058) (lf 7583965201) (lf 7583965201)) (node (lf 132507191861423) (lf 7231889373497756303386) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14362591384) (lf 9371927857734559154200) (lf 14362591384) (lf 14362591384)) (node (lf 3825541145) (lf 9150566962934502342742) (lf 3825541145) (lf 3825541145)) (node (lf 16577716439) (lf 9224110704167666089996) (lf 16577716439) (lf 16577716439)) (node (lf 140204444672183) (lf 8560090981101837107236) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270367) (lf 9297915704756752678942) (lf 270367) (lf 270367)) (node (lf 4228341807) (lf 134149949104244) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 1098962981004148762) (lf 14832803997) (lf 14832803997)) (node (lf 140204578889951) (lf 7231925411090868355114) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 26941055131685) (lf 8855401018067335692328) (lf 26941055131685) (lf 26941055131685)) (node (lf 712777) (lf 1157562554194542628) (lf 712777) (lf 712777)) (node (lf 15369543845) (lf 1126030758256787566) (lf 15369543845) (lf 15369543845)) (lf 3457353))) (node (node (node (lf 95118293082253) (lf 8043618164838932889616) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973740181) (lf 9298086856935755857978) (lf 101716973740181) (lf 101716973740181)) (node (lf 6040502355) (lf 1157555961688080488) (lf 6040502355) (lf 6040502355)) (node (lf 16175145169) (lf 7453367395972985421850) (lf 16175145169) (lf 16175145169))) (node (node (lf 50031738740763) (lf 8855148809891132719132) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624059232299) (lf 141302814277665) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711885013) (lf 7231925394598193938444) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445950943288) (lf 9224281854147646013476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 125906229469349) (lf 6862999530218191224862) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 1157560354097512468) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 107763280756804) (lf 14967070879) (lf 14967070879)) (node (lf 3416479) (lf 9002920928561263624234) (lf 3416479) (lf 3416479))) (node (node (lf 1433647) (lf 9371927868729675431980) (lf 1433647) (lf 1433647)) (node (lf 5235114059) (lf 134151559979124) (lf 5235114059) (lf 5235114059)) (node (lf 1117024664621449416) (lf 7453223277486374420500) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3514795))) (node (node (node (lf 1225023082331373585) (lf 6420169582758764707864) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 9002857885867424759972) (lf 9371873840927309676616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 801718808393170956) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 9224317877447106904090) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 33537051025429) (lf 6863008536317934354460) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001528610995) (lf 882794047046451212) (lf 138001528610995) (lf 138001528610995)) (node (lf 104576584825608357357895706) (lf 9076707888363561631756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68177976049722) (lf 1071950180943511594) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1333122668064800809) (lf 9371783745845017919518) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 1564861) (lf 945844442769276954) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 1125993374861443114) (lf 729121) (lf 729121)) (node (lf 3522841) (lf 9224254840246463135794) (lf 3522841) (lf 3522841))) (node (node (lf 8781442908838841073806) (lf 8043708253324154880046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793849541) (lf 1157555957527330858) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175161549) (lf 9002776801278559600660) (lf 16175161549) (lf 16175161549)) (lf 3391869)))) (node (node (node (node (lf 11275534480) (lf 8855121781696298680336) (lf 11275534480) (lf 11275534480)) (node (lf 11879653521) (lf 9372026952319524274228) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378728590) (lf 1125997774183022642) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1135039062795190444) (lf 9224110711864247484442) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 117110136316053) (lf 8855148807692109463576) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577388723) (lf 9298122896727891165262) (lf 16577388723) (lf 16577388723)) (node (lf 9003002017000365523092) (lf 9002704739286475030540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 6567806592340562624548) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 9298140883638609985564) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 97867340562482) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 1098959682469265428) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245757) (lf 1098989370893828170) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31888924573739) (lf 8855274917277769089064) (lf 31888924573739) (lf 31888924573739)) (node (lf 5637734469) (lf 1157532867380150308) (lf 5637734469) (lf 5637734469)) (node (lf 1990885) (lf 1107996568537972810) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 9003056050843736145988) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155085) (lf 7895918111459421437968) (lf 1155085) (lf 1155085)) (node (lf 133053390700723) (lf 9372026953419035902006) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448465) (lf 1157560357721391178) (lf 14027448465) (lf 14027448465)) (node (lf 1144046262788374702) (lf 8781415875692177211418) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1253401) (lf 6198817663272125448220) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 9372062999808240975958) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 909818393589792780) (lf 5973401625) (lf 5973401625)) (node (lf 135805995245751) (lf 9224173767756588924964) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1319071) (lf 7527046288075924013086) (lf 1319071) (lf 1319071)) (node (lf 4228309023) (lf 725164212334313492) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 765702106136264740) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099733975230) (lf 8781451913285289263146) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11068316686594672459788) (lf 9371927866530652176424) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436416069) (lf 97867675353121) (lf 5436416069) (lf 5436416069)) (node (lf 62129453998121) (lf 6051225691885624573972) (lf 62129453998121) (lf 62129453998121)) (lf 3539277))) (node (node (node (lf 918828892453732493) (lf 7822338300747308433424) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702859460787) (lf 8855419042361449857082) (lf 134702859460787) (lf 134702859460787)) (node (lf 119861130461395) (lf 1157559260625666158) (lf 119861130461395) (lf 119861130461395)) (node (lf 16443662547) (lf 9076680874462378754074) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671595675) (lf 6862945485923151052828) (lf 10671595675) (lf 10671595675)) (node (lf 67624193450027) (lf 1157506477490077708) (lf 67624193450027) (lf 67624193450027)) (node (lf 1794139) (lf 8781451896792614846476) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 8781695104366632828964) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125355869667493) (lf 8043591150937750011934) (lf 125355869667493) (lf 125355869667493)) (node (lf 516153) (lf 91269800140826) (lf 516153) (lf 516153)) (node (lf 17114587343) (lf 130853024940142) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 9002956957358282653738) (lf 3547567) (lf 3547567))) (node (node (lf 97318524510375) (lf 7600869301964008489006) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698520779) (lf 801734195516096545) (lf 14698520779) (lf 14698520779)) (node (lf 1117024664621220008) (lf 765703206050545684) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3441009))) (node (node (node (lf 14026940559) (lf 7526974227183351070744) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424645268) (lf 9298122893429356281928) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 1044913188271620108) (lf 119311307530437) (lf 119311307530437)) (node (lf 68177573347380) (lf 9003083049351756234778) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 85837127537679366701088780) (lf 7527109337371195686940) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109979) (lf 1157552656979132428) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139035) (lf 9002956940865608237068) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578791643) (lf 882803394640117810) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 11342766245) (lf 8043744273325080887326) (lf 11342766245) (lf 11342766245)) (node (lf 2105535) (lf 1157552657918656538) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 1044932979615137842) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 9002920932959310135346) (lf 3490077) (lf 3490077))) (node (node (lf 3288719405) (lf 9371873826633658515502) (lf 3288719405) (lf 3288719405)) (node (lf 13758980237) (lf 1107978974740693025) (lf 13758980237) (lf 13758980237)) (node (lf 15772262573) (lf 9224173758960495902740) (lf 15772262573) (lf 15772262573)) (lf 3506557)))) (node (node (node (node (lf 109962438312080) (lf 7822122127965194256400) (lf 109962438312080) (lf 109962438312080)) (node (lf 32439284441139) (lf 8043618185729653817398) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 1157552660737228868) (lf 5436465229) (lf 5436465229)) (node (lf 62129856700463) (lf 909818394529316890) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954862087519273109) (lf 7600842268271616311320) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16577388711) (lf 9371927887421373104206) (lf 16577388711) (lf 16577388711)) (node (lf 65427317907539) (lf 6272631652368769122316) (lf 65427317907539) (lf 65427317907539)) (node (lf 69826975031351) (lf 8560054952304818077732) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613844549658) (lf 9372080982320913285148) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 16980091067) (lf 111060204470305) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 91269801033754) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 1071972171176067154) (lf 2089087) (lf 2089087))) (node (node (lf 3892690987) (lf 7600959370658021179432) (lf 3892690987) (lf 3892690987)) (node (lf 125908377215173) (lf 1044925280483049505) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 1098993767329726546) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 9224480033421971603530) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42334217805837) (lf 7822194185559232315408) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412517) (lf 8855337977568157040698) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 1157555960211685458) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 7231925402294775332890) (lf 1974385) (lf 1974385))) (node (node (lf 1253525) (lf 6715326497336932417564) (lf 1253525) (lf 1253525)) (node (lf 12416622745) (lf 9298276025712291807322) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 1098969577939697676) (lf 8120901705) (lf 8120901705)) (node (lf 1117028513516011702) (lf 9002893903664964468772) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1351717) (lf 8043555122140730982430) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 801729254290505748) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 945846091231412260) (lf 8523604055) (lf 8523604055)) (node (lf 1056895) (lf 7453367404769078444074) (lf 1056895) (lf 1056895))) (node (node (lf 12684992683) (lf 8855220876281263800364) (lf 12684992683) (lf 12684992683)) (node (lf 14027399365) (lf 111061815795786) (lf 14027399365) (lf 14027399365)) (node (lf 61579698176040) (lf 7231817312605183361044) (lf 61579698176040) (lf 61579698176040)) (lf 3539285))) (node (node (node (lf 113811198713999) (lf 9298140877041540218896) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973625493) (lf 9298239979323086733370) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1126034055449444385) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 8781559990880253329434) (lf 16577880243) (lf 16577880243))) (node (node (lf 120409073885339) (lf 7527046286976412385308) (lf 120409073885339) (lf 120409073885339)) (node (lf 67623924949019) (lf 91270270779404) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195851) (lf 7453367388276404027404) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445854496202495295672) (lf 9224443983734231646244) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100067236446375) (lf 7527109338470707314718) (lf 100067236446375) (lf 100067236446375)) (node (lf 499761) (lf 765700457674129434) (lf 499761) (lf 499761)) (node (lf 778329) (lf 801734201690177578) (lf 778329) (lf 778329)) (node (lf 3440913) (lf 9003083058147849257002) (lf 3440913) (lf 3440913))) (node (node (lf 96218744414351) (lf 9297996778346138517550) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388921869) (lf 1157532867782803498) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925323) (lf 945847191145693204) (lf 1925323) (lf 1925323)) (lf 3539313))) (node (node (node (lf 1220629) (lf 8855139800492854706200) (lf 1220629) (lf 1220629)) (node (lf 1396149973103861810) (lf 9298276015816687157320) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 134705007206611) (lf 1125977981564436492) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 9224470999834437779482) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86322065875085) (lf 8855274910680699322396) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 1125988426924900364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003676356811) (lf 9003083041655174840332) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034554964132026) (lf 1107983376009052210) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12416524455) (lf 9371927861033094037534) (lf 12416524455) (lf 12416524455)) (node (lf 2105533) (lf 1157555956453589018) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 1125997772907954226) (lf 1826977) (lf 1826977)) (node (lf 3440927) (lf 8781596032871411892274) (lf 3440927) (lf 3440927))) (node (node (lf 3288702993) (lf 9371765743541136310324) (lf 3288702993) (lf 3288702993)) (node (lf 13758931085) (lf 1157562554597195818) (lf 13758931085) (lf 13758931085)) (node (lf 16980517069) (lf 9224317874148572020756) (lf 16980517069) (lf 16980517069)) (lf 3441023)))) (node (node (node (node (lf 1663117) (lf 6346391609265000529936) (lf 1663117) (lf 1663117)) (node (lf 3892756531) (lf 9371864823832450269238) (lf 3892756531) (lf 3892756531)) (node (lf 7583965261) (lf 1107993268392067105) (lf 7583965261) (lf 7583965261)) (node (lf 61580100878382) (lf 1098969578879221786) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 14429708441) (lf 9371783742546483036184) (lf 14429708441) (lf 14429708441)) (node (lf 8120639543) (lf 9372062995410194464846) (lf 8120639543) (lf 8120639543)) (node (lf 16577667287) (lf 8560027917512914272268) (lf 16577667287) (lf 16577667287)) (node (lf 69277219209270) (lf 9224137738959569895460) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 12819095707) (lf 7379454321087469649950) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 130851414065185) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 909811796654243866) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186634616894) (lf 1126027461332516968) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12550791339) (lf 7896134297435675148328) (lf 12550791339) (lf 12550791339)) (node (lf 125358554284229) (lf 1098968476816801825) (lf 125358554284229) (lf 125358554284229)) (node (lf 1876165) (lf 1099005861957632104) (lf 1876165) (lf 1876165)) (lf 3522881))) (node (node (node (lf 13758505101) (lf 6862999522521609830416) (lf 13758505101) (lf 13758505101)) (node (lf 64324987297813) (lf 9371864826031473524794) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1126015363751493665) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 8781451904489196240922) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1269787) (lf 7600770212876601507868) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9372081028500401651824) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 8781415867995595816972) (lf 14564384969) (lf 14564384969)) (node (lf 66528440393833) (lf 8560199067492894195748) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2953117733) (lf 7379481342685233922078) (lf 2953117733) (lf 2953117733)) (node (lf 17114325179) (lf 1044916484390002708) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 1107975677817045028) (lf 8523603999) (lf 8523603999)) (node (lf 2105599) (lf 9224254835848416624682) (lf 2105599) (lf 2105599))) (node (node (lf 12684992677) (lf 8043618180232095678508) (lf 12684992677) (lf 12684992677)) (node (lf 15638143177) (lf 115459862044754) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803273) (lf 9002704743684521541652) (lf 136905372803273) (lf 136905372803273)) (lf 3408225))) (node (node (node (lf 927837191354318991) (lf 9372080975723843518480) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702859460773) (lf 9372080998813587701818) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158293) (lf 693632417336082444) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 8560235090792355086362) (lf 2007157) (lf 2007157))) (node (node (lf 14698373275) (lf 9371720694350722990108) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 765700456734605324) (lf 138001394393267) (lf 138001394393267)) (node (lf 50033349713947) (lf 9224254819355742208012) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727731871803) (lf 882798996593606698) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1384489) (lf 8043618172535514284062) (lf 1384489) (lf 1384489)) (node (lf 1056825) (lf 882794047985975322) (lf 1056825) (lf 1056825)) (node (lf 761937) (lf 1044928581568626730) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 9224480015829785559082) (lf 3408153) (lf 3408153))) (node (node (lf 131404458746023) (lf 9150485876150976970798) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249052440094493458444) (lf 945849385739436065) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040943787) (lf 1125991176240840724) (lf 16040943787) (lf 16040943787)) (lf 3473785))) (node (node (node (lf 46732801187861) (lf 6420178589958019465240) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 9371900864724097204300) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 6567707499954620760076) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 882796797436133412) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 103914386137229) (lf 7822338307344378200092) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124077) (lf 141297580097562) (lf 4094124077) (lf 4094124077)) (node (lf 8191345281055680184474) (lf 738671712278970388) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084829) (lf 1044942876830400580) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 128104984289445) (lf 7379481348182792060968) (lf 128104984289445) (lf 128104984289445)) (node (lf 1450145) (lf 1157560354500165658) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 1071964472984059972) (lf 1810593) (lf 1810593)) (node (lf 3457321) (lf 8781695112063214223410) (lf 3457321) (lf 3457321))) (node (node (lf 7583703057) (lf 8855337974269622157364) (lf 7583703057) (lf 7583703057)) (node (lf 5436465227) (lf 1157536166854606898) (lf 5436465227) (lf 5436465227)) (node (lf 16980418733) (lf 6567779565245240213530) (lf 16980418733) (lf 16980418733)) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 13490135185) (lf 7600743184681767469072) (lf 13490135185) (lf 13490135185)) (node (lf 11879686313) (lf 9150566944242804670516) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491851) (lf 1157552659529269298) (lf 131406606491851) (lf 131406606491851)) (node (lf 1080992568731861164) (lf 8781388854094412939290) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 378330957880688661) (lf 7600770210677578252312) (lf 378330957880688661) (lf 378330957880688661)) (node (lf 135802505322675) (lf 8043744299713359953998) (lf 135802505322675) (lf 135802505322675)) (node (lf 8117540287063797563540) (lf 7748326142271943819276) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9150688575524852891828) (lf 1098969579550310436) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8117414157133615939732) (lf 8043735265026314502172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 17248338062) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 909808498119360532) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227422780) (lf 945866983562952778) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8560118009301034123428) (lf 9371765736944066543656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 46734412161093) (lf 801730904430362660) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 1044946173754671178) (lf 1712289) (lf 1712289)) (node (lf 3522861) (lf 7748542345840383574084) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1663131) (lf 7526983229984559317008) (lf 1663131) (lf 1663131)) (node (lf 1089973376620331187) (lf 9371909859828724056118) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448525) (lf 1071967769371164705) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485263) (lf 7453250302382673575962) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14362787992) (lf 9372026936926361485336) (lf 14362787992) (lf 14362787992)) (node (lf 8120639529) (lf 9150666042126304673878) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568621101266) (lf 765703205513674764) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775308983) (lf 8781451909986754379812) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270365) (lf 6641602572536254922782) (lf 270365) (lf 270365)) (node (lf 4228341791) (lf 141303619895412) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 1107970180258906138) (lf 16980353229) (lf 16980353229)) (node (lf 140204578824383) (lf 7453286339975785627690) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 33538124898341) (lf 9150548923247225389096) (lf 33538124898341) (lf 33538124898341)) (node (lf 712783) (lf 93469628776481) (lf 712783) (lf 712783)) (node (lf 1908841) (lf 1108019658282156148) (lf 1908841) (lf 1908841)) (lf 3490121))) (node (node (node (lf 112710479126669) (lf 8855274904083629555728) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025331) (lf 9371873833230728282170) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410953392339) (lf 1157559260223012968) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464106941382832) (lf 7748515301152875118618) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 31887850700827) (lf 9150296715071022415900) (lf 31887850700827) (lf 31887850700827)) (node (lf 67624059232283) (lf 141303619682337) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 7453286323483111211020) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445950812216) (lf 8781596025174830497828) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 125906229502117) (lf 7379508364282998194206) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 1125988427461771284) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 111061815640138) (lf 14967038159) (lf 14967038159)) (node (lf 3449251) (lf 9076707904856236048426) (lf 3449251) (lf 3449251))) (node (node (lf 61026184060971) (lf 9372026947921477763116) (lf 61026184060971) (lf 61026184060971)) (node (lf 6040420427) (lf 141303620092020) (lf 6040420427) (lf 6040420427)) (node (lf 1117024664621449384) (lf 7748371182666264117268) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3539297))) (node (node (node (lf 10035389090458612408332) (lf 6641530511643681980440) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 9002857885867424759956) (lf 8043744296414825070664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 882783601685987340) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68177774944340) (lf 9003056027753991962650) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 51129237069845) (lf 8043600157037493141532) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001528610971) (lf 1157532865769537548) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733439179) (lf 9224281840953506480140) (lf 121510733439179) (lf 121510733439179)) (node (lf 69277487677498) (lf 1098971778707783722) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 10920940896786848227364) (lf 8043681222930297585694) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1564857) (lf 945840592800858138) (lf 1564857) (lf 1564857)) (node (lf 1056849) (lf 882803393029505074) (lf 1056849) (lf 1056849)) (node (lf 3375389) (lf 7748542335944778924082) (lf 3375389) (lf 3375389))) (node (node (lf 8781505959783715651726) (lf 8855364992568851546158) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980293) (lf 1098971775351734305) (lf 13758980293) (lf 13758980293)) (node (lf 16175161517) (lf 9076563777573532024852) (lf 16175161517) (lf 16175161517)) (lf 3416479)))) (node (node (node (node (lf 13423018128) (lf 9297843639466133225488) (lf 13423018128) (lf 13423018128)) (node (lf 16174686377) (lf 9372062981116543303732) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 1157562555134066738) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 765703206453198874) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 9150296712871999160344) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292327) (lf 9371909873022863589454) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834291348) (lf 9076491715581447454732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827109511255) (lf 7231889378995314442276) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52231030431771) (lf 9371927859933582409756) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107381) (lf 107761669537825) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 1107966881724022804) (lf 8389369941) (lf 8389369941)) (node (lf 16980599005) (lf 1107996570148585546) (lf 16980599005) (lf 16980599005))) (node (node (lf 31888924573739) (lf 9150422822457658785832) (lf 31888924573739) (lf 31888924573739)) (node (lf 5637767237) (lf 1157536165915082788) (lf 5637767237) (lf 5637767237)) (node (lf 1990891) (lf 1126010967047487562) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 9224317903835385970762) (lf 3359031) (lf 3359031)))) (node (node (node (lf 24740957921293) (lf 8043492064049366286352) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 9372062982216054931510) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1126010965704917025) (lf 14027432137) (lf 14027432137)) (node (lf 1080995317913600174) (lf 9002776804577094483994) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10330573028833030774804) (lf 6346391615862070296604) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12416639129) (lf 9372081014206750490710) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 945847190608822284) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 7453367401470543560740) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319069) (lf 7600833264370896437278) (lf 1319069) (lf 1319069)) (node (lf 8523341879) (lf 738671705165406228) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 801730903155294244) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099197104318) (lf 9002812842170206535722) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 103915460059301) (lf 9372026945722454507560) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028805) (lf 97867676262450) (lf 7047028805) (lf 7047028805)) (node (lf 66527500509225) (lf 747682210471165972) (lf 66527500509225) (lf 66527500509225)) (lf 3457359))) (node (node (node (lf 10671497359) (lf 9371864802941729341456) (lf 10671497359) (lf 10671497359)) (node (lf 99517816152213) (lf 9150566947541339553850) (lf 99517816152213) (lf 99517816152213)) (node (lf 133055269994707) (lf 1157560360137310318) (lf 133055269994707) (lf 133055269994707)) (node (lf 16443662515) (lf 9224254827052323602458) (lf 16443662515) (lf 16443662515))) (node (node (lf 102815008792731) (lf 8043537106642709839900) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624193450011) (lf 693631310643806220) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978123) (lf 9002812825677532119052) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812360920) (lf 9224416962136467374116) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 125356406538405) (lf 6863008537417445982238) (lf 125356406538405) (lf 125356406538405)) (node (lf 516145) (lf 91270270894106) (lf 516145) (lf 516145)) (node (lf 14966972575) (lf 134151559823476) (lf 14966972575) (lf 14966972575)) (node (lf 3383707) (lf 9076743933653255077930) (lf 3383707) (lf 3383707))) (node (node (lf 97318524477583) (lf 9371765740242601426990) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053962173398221003) (lf 801734202965245994) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9150666052578913616040) (lf 801732003069575188) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457393))) (node (node (node (lf 11879456909) (lf 7600761203478323494936) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 9371909869724328706120) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 1071934786035892236) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 9076870025646728658970) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663781805736280084) (lf 7600896313666168111132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 1157555955514064908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 122610245066955) (lf 9076743917160580661260) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578660539) (lf 909824992404389938) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128104447402149) (lf 8855419026968287068190) (lf 128104447402149) (lf 128104447402149)) (node (lf 1548473) (lf 1071941381091762202) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 1071954577379409970) (lf 1827033) (lf 1827033)) (node (lf 3522845) (lf 9076707909254282559538) (lf 3522845) (lf 3522845))) (node (node (lf 3288719377) (lf 9150666020136072118318) (lf 3288719377) (lf 3288719377)) (node (lf 14027432133) (lf 1157560355573907498) (lf 14027432133) (lf 14027432133)) (node (lf 16980517093) (lf 7748542319452104507412) (lf 16980517093) (lf 16980517093)) (lf 3539325)))) (node (node (node (node (lf 1171597) (lf 8043483056850111528976) (lf 1171597) (lf 1171597)) (node (lf 31889461510195) (lf 9297996782744185028662) (lf 31889461510195) (lf 31889461510195)) (node (lf 5436465225) (lf 1157555959272161348) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 945847191548346394) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116560313385109) (lf 9371765728147973521432) (lf 116560313385109) (lf 116560313385109)) (node (lf 9076653869361651925158) (lf 9150666037728258162766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986667603) (lf 6567779557548658819084) (lf 7986667603) (lf 7986667603)) (node (lf 69277286588502) (lf 8781415881189735350308) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 10551960982613844549658) (lf 6346436652957855711262) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12685058221) (lf 111061480095818) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 765696608578125850) (lf 8389369885) (lf 8389369885)) (node (lf 69827243729007) (lf 1098993768940339282) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102816082665643) (lf 7896107275837910876200) (lf 102816082665643) (lf 102816082665643)) (node (lf 125908377247941) (lf 1157552658589745188) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 1108000966584483922) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 9224480053213180903534) (lf 3440961) (lf 3440961)))) (node (node (node (lf 41784394874893) (lf 9371720687753653223440) (lf 41784394874893) (lf 41784394874893)) (node (lf 64324987412501) (lf 9150485882748046737466) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 1098993765584617505) (lf 14027399313) (lf 14027399313)) (node (lf 62129856913489) (lf 7453286331179692605466) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1515673) (lf 6862900449926877265948) (lf 1515673) (lf 1515673)) (node (lf 16711622837) (lf 9372063002007264231514) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 1107976777194455052) (lf 5973286937) (lf 5973286937)) (node (lf 1144050661371592886) (lf 9076680879959936892964) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 29140078370853) (lf 9150359766565317345310) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325111) (lf 882786895388745748) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 1044925283033743396) (lf 6376054815) (lf 6376054815)) (node (lf 1056893) (lf 7748515309948968140842) (lf 1056893) (lf 1056893))) (node (node (lf 11611234445) (lf 9371729710346070769708) (lf 11611234445) (lf 11611234445)) (node (lf 14564270277) (lf 141300801519690) (lf 14564270277) (lf 14564270277)) (node (lf 65977744687144) (lf 7453178241490100633620) (lf 65977744687144) (lf 65977744687144)) (lf 3424599))) (node (node (node (lf 11745353871) (lf 9371927853336512643088) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025317) (lf 9372026955618059157562) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369477) (lf 1157562559563251828) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315731) (lf 9002920919765170602010) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550660251) (lf 7822194192156302082076) (lf 12550660251) (lf 12550660251)) (node (lf 67623924883483) (lf 91268861403148) (lf 67623924883483) (lf 67623924883483)) (node (lf 52232909840411) (lf 8781532961585907662860) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056315) (lf 9224471005331995918372) (lf 2056315) (lf 2056315))) (node (node (lf 11678318759) (lf 7600896314765679738910) (lf 11678318759) (lf 11678318759)) (node (lf 499745) (lf 1157518573057687578) (lf 499745) (lf 499745)) (node (lf 778321) (lf 882798994982993962) (lf 778321) (lf 778321)) (node (lf 3457297) (lf 9076870034442821681194) (lf 3457297) (lf 3457297))) (node (node (lf 131403384971431) (lf 9371783754641110941742) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132458688581) (lf 909820588183601185) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925291) (lf 1044926382948024340) (lf 1925291) (lf 1925291)) (lf 3408249))) (node (node (node (lf 29139004497941) (lf 9371648634557661675544) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544570728498) (lf 9372062992111659581512) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 121510330785941) (lf 6051198665889813790732) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028021) (lf 9224480007033692536858) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 103914386186389) (lf 9150422815860589019164) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224218816401005428890) (lf 1157562552583929868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003407855819) (lf 9076870017950147264524) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 1125997774518566962) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 128105521160359) (lf 9372026940224896368670) (lf 128105521160359) (lf 128105521160359)) (node (lf 1515697) (lf 1098966830100152346) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 909834886398427204) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 9002956961756329164850) (lf 3490079) (lf 3490079))) (node (node (lf 7583703085) (lf 7822257255745224917044) (lf 7583703085) (lf 7583703085)) (node (lf 14832738445) (lf 882803388063301665) (lf 14832738445) (lf 14832738445)) (node (lf 16980517037) (lf 9224470996535902896148) (lf 16980517037) (lf 16980517037)) (lf 3506559)))) (node (node (node (node (lf 1269903) (lf 6420178585559972954128) (lf 1269903) (lf 1269903)) (node (lf 102816619602099) (lf 7896134305132256542774) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448785) (lf 1157562556342026308) (lf 5436448785) (lf 5436448785)) (node (lf 69276682272814) (lf 1107976778133979162) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 14429905049) (lf 9371864807339775852568) (lf 14429905049) (lf 14429905049)) (node (lf 3825639465) (lf 9372081009808703979598) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068499) (lf 8781388846397831544844) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672243) (lf 7231925407792333471780) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14966579355) (lf 7600815249972386922526) (lf 14966579355) (lf 14966579355)) (node (lf 16980091053) (lf 141303217242222) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 945840593673273370) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186097745982) (lf 1099009162103128174) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 129205167055019) (lf 8855364989270316662824) (lf 129205167055019) (lf 129205167055019)) (node (lf 125358554316997) (lf 1157559255659610148) (lf 125358554316997) (lf 125358554316997)) (node (lf 1876133) (lf 1126027459721904232) (lf 1876133) (lf 1876133)) (lf 3547567))) (node (node (node (lf 11611119757) (lf 9371765723749927010320) (lf 11611119757) (lf 11611119757)) (node (lf 93091568025198314593337364) (lf 7896134307331279798330) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 50033618231379) (lf 1126015366369067090) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161131920359472) (lf 9002812833374113513498) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 32437673631771) (lf 7822131141761518780444) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 9372081032898448162936) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 9002776796880513089548) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393817) (lf 8781559996377811468324) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3489988645) (lf 7527055295275178770462) (lf 3489988645) (lf 3489988645)) (node (lf 12819292335) (lf 1157552657516003348) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 1125990076326559780) (lf 14967070935) (lf 14967070935)) (node (lf 2105597) (lf 7748542331546732412970) (lf 2105597) (lf 2105597))) (node (node (lf 11611185293) (lf 7822338316140471222316) (lf 11611185293) (lf 11611185293)) (node (lf 1044953874766045380) (lf 141301338390610) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136905372803241) (lf 9224065672569438814228) (lf 136905372803241) (lf 136905372803241)) (lf 3440993))) (node (node (node (lf 1187857) (lf 5829873772398985314328) (lf 1187857) (lf 1187857)) (node (lf 134702859460757) (lf 9371864833728054919240) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 738668413609869324) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 8781596019677272358938) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 981886983952629915) (lf 6862972507520915324956) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001394393259) (lf 1157518572118163468) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694811) (lf 7748542315054057996300) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243499579) (lf 909820594357878826) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57727649128485) (lf 8855274911780210950174) (lf 57727649128485) (lf 57727649128485)) (node (lf 401441) (lf 909815645750247450) (lf 401441) (lf 401441)) (node (lf 761889) (lf 1071950179332898858) (lf 761889) (lf 761889)) (node (lf 3424537) (lf 7453367409167124955186) (lf 3424537) (lf 3424537))) (node (node (lf 131403384938639) (lf 9371846805035894243374) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052440094493409292) (lf 1157540564364312618) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16846250187) (lf 7231889370199221420052) (lf 16846250187) (lf 16846250187)) (lf 3506553))) (node (node (node (lf 28589181566997) (lf 6641539518842936737816) (lf 28589181566997) (lf 28589181566997)) (node (lf 12416639143) (lf 9371927886321861476428) (lf 12416639143) (lf 12416639143)) (node (lf 119311307415701) (lf 9002677717688710758412) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664330421) (lf 909818395200405540) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 121506572181645) (lf 8043699236229295472668) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124061) (lf 90170759168036) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 91269398380564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084797) (lf 1071964474594672708) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12416524453) (lf 7600842277067709333544) (lf 12416524453) (lf 12416524453)) (node (lf 2105521) (lf 1125988427864424474) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 1098986070748332100) (lf 1777873) (lf 1777873)) (node (lf 3506473) (lf 9224416969833048768562) (lf 3506473) (lf 3506473))) (node (node (lf 11879702701) (lf 9150485879449511854132) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 945853783786012705) (lf 6375989323) (lf 6375989323)) (node (lf 15369609389) (lf 7231862351899992031258) (lf 15369609389) (lf 15369609389)) (lf 6346364587667236257808))))) (node (node (node (node (node (lf 13490266257) (lf 7895891089861657165840) (lf 13490266257) (lf 13490266257)) (node (lf 11879686289) (lf 9298140896832749518900) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717199) (lf 1157555958064201778) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063197843628) (lf 9002749782979330211866) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 99516339658901) (lf 7822131139562495524888) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388647) (lf 8855401038958056620110) (lf 12282388647) (lf 12282388647)) (node (lf 9003002018649834406036) (lf 8559982881516640485388) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298262528114529304756) (lf 1107976778805067812) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8117414157133615939724) (lf 8855419025868775440412) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 93468018163745) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 945837295138390036) (lf 6241869901) (lf 6241869901)) (node (lf 14020102025498824769596) (lf 1044946175365283914) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1400875) (lf 7379535391378320605224) (lf 1400875) (lf 1400875)) (node (lf 46184589230149) (lf 882795691481792545) (lf 46184589230149) (lf 46184589230149)) (node (lf 9445732885817342951584) (lf 1071967771518943306) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457327) (lf 9224281871739832057924) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1663147) (lf 7600770206279531741200) (lf 1663147) (lf 1663147)) (node (lf 133053122248883) (lf 9298140897932261146678) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448521) (lf 1157555959674814538) (lf 14027448521) (lf 14027448521)) (node (lf 140203773255855) (lf 7748398207562563272730) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117659959279768) (lf 9372062965723380514840) (lf 117659959279768) (lf 117659959279768)) (node (lf 8120639513) (lf 9372026971011221946454) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 801732002532704268) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421719) (lf 9002812838871671652388) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 270361) (lf 6862963501421172195358) (lf 270361) (lf 270361)) (node (lf 8523341883) (lf 137448483930145) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 1125984578768420890) (lf 14832738461) (lf 14832738461)) (node (lf 140204310388927) (lf 7748434245155675324458) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 24741897609229) (lf 9371909852132142661672) (lf 24741897609229) (lf 24741897609229)) (node (lf 5772001352) (lf 93469629751338) (lf 5772001352) (lf 5772001352)) (node (lf 66528037642313) (lf 1126034056791670900) (lf 66528037642313) (lf 66528037642313)) (lf 3391821))) (node (node (node (lf 112711552868493) (lf 9297996761853464100880) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996995749) (lf 8043735281518988918842) (lf 103915996995749) (lf 103915996995749)) (node (lf 133605092925651) (lf 1157560359734657128) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 8781532969282489057306) (lf 16577896691) (lf 16577896691))) (node (node (lf 49481915793435) (lf 9297870667660967264284) (lf 49481915793435) (lf 49481915793435)) (node (lf 67624193450035) (lf 134151224172660) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885001) (lf 7748434228663000907788) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445145505848) (lf 9076743930354720194596) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 98967590600869) (lf 7600869293167915466782) (lf 98967590600869) (lf 98967590600869)) (node (lf 17114325151) (lf 738675003700289562) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 115459862151250) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 9224281857446180896810) (lf 3482023) (lf 3482023))) (node (node (lf 61027123585067) (lf 9372062976718496792620) (lf 61027123585067) (lf 61027123585067)) (node (lf 6040436811) (lf 141303754309750) (lf 6040436811) (lf 6040436811)) (node (lf 1080992018976014504) (lf 8781388850795878055956) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3375473))) (node (node (node (lf 9731956877) (lf 6862891440528599253016) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 8855401035659521736776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 909805199450259468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68177774944308) (lf 9076843004048964386842) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 33537051025421) (lf 9371765730346996776988) (lf 33537051025421) (lf 33537051025421)) (node (lf 102816351084699) (lf 909815644810723340) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139091) (lf 8560235083095773691916) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140467) (lf 1107978977962541098) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 97318121824421) (lf 8043699237328807100446) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564849) (lf 1157540563290570778) (lf 1564849) (lf 1564849)) (node (lf 663585) (lf 909824990793777202) (lf 663585) (lf 663585)) (node (lf 3391773) (lf 8560199075189475590194) (lf 3391773) (lf 3391773))) (node (node (lf 8781505959783715618958) (lf 9150512897748741242926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 1098971778372239402) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980467917) (lf 9224137730163476873236) (lf 16980467917) (lf 16980467917)) (lf 3441021)))) (node (node (node (node (lf 13423149200) (lf 5829873768000938803216) (lf 13423149200) (lf 13423149200)) (node (lf 16174686353) (lf 9372080995515052818484) (lf 16174686353) (lf 16174686353)) (node (lf 1071978771065200782) (lf 1157536168062566468) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 69826572574799) (lf 801732003472228378) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 98966516727957) (lf 9297870665461944008728) (lf 98966516727957) (lf 98966516727957)) (node (lf 135802505322663) (lf 8855419053356566134862) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 9224065668171392303116) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 7453250307880231714852) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1288063580436160538) (lf 9372026939125384740892) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 12685107373) (lf 107762945212484) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 1125981280233537556) (lf 6241820701) (lf 6241820701)) (node (lf 16980598973) (lf 1126010968658100298) (lf 16980598973) (lf 16980598973))) (node (node (lf 3087368235) (lf 9297996775047603634216) (lf 3087368235) (lf 3087368235)) (node (lf 117111747322053) (lf 945846087204503585) (lf 117111747322053) (lf 117111747322053)) (node (lf 16242262244) (lf 1044950571801182290) (lf 16242262244) (lf 16242262244)) (node (lf 3424567) (lf 9003056054142271029322) (lf 3424567) (lf 3424567)))) (node (node (node (lf 42333143965709) (lf 9297870661063897497616) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834789) (lf 9372080996614564446262) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948557) (lf 1157562556744679498) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788145326) (lf 9076563780872066908186) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1261056277933719577) (lf 6420178592157042720796) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16711622839) (lf 9298239996915272777818) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 1044926382411153420) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822294) (lf 8560172045895129923620) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1319065) (lf 7822194193255813709854) (lf 1319065) (lf 1319065)) (node (lf 4228243487) (lf 91270270844948) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 882795696448110628) (lf 8523604059) (lf 8523604059)) (node (lf 9445881518900173848766) (lf 9076599818465178959914) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 95119232770189) (lf 9372080988917983051816) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532535098593321028) (lf 97867676000306) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 65978214719560) (lf 6272586620770541846548) (lf 65978214719560) (lf 65978214719560)) (lf 3391829))) (node (node (node (lf 11745239183) (lf 9371873810140984098832) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573477) (lf 9298140900131284402234) (lf 134702322573477) (lf 134702322573477)) (node (lf 133055538430163) (lf 1157562559160598638) (lf 133055538430163) (lf 133055538430163)) (node (lf 16846348531) (lf 7748542322750639390746) (lf 16846348531) (lf 16846348531))) (node (node (lf 12550643867) (lf 6641602571436743295004) (lf 12550643867) (lf 12550643867)) (node (lf 32439015923739) (lf 725164211797442572) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905995) (lf 9076599801972504543244) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854497302812229816) (lf 9003083054849314373668) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125356406571173) (lf 8043600158137004769310) (lf 125356406571173) (lf 125356406571173)) (node (lf 516129) (lf 141298385502234) (lf 516129) (lf 516129)) (node (lf 17114587295) (lf 135251071451254) (lf 17114587295) (lf 17114587295)) (node (lf 3375377) (lf 9224317886243199926314) (lf 3375377) (lf 3375377))) (node (node (lf 131403519221927) (lf 7600896323561772761134) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 1157522972178006058) (lf 1679437) (lf 1679437)) (node (lf 1958123) (lf 882796796362391572) (lf 1958123) (lf 1958123)) (lf 3482023))) (node (node (node (lf 14026940557) (lf 7895909108658213191704) (lf 14026940557) (lf 14026940557)) (node (lf 65424767508531) (lf 9150566955237920948296) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311307530389) (lf 1098956383800164364) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576181) (lf 9224443978236673507354) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663781805736280076) (lf 7822257242551085383708) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 1098966829160628236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003676356819) (lf 9224317869750525509644) (lf 138003676356819) (lf 138003676356819)) (node (lf 9372081034555501134042) (lf 945853789423419442) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 11879653543) (lf 9150566932148176764958) (lf 11879653543) (lf 11879653543)) (node (lf 1548465) (lf 1071945232335880218) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 1098976175143682098) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 9224281861844227407922) (lf 3359007) (lf 3359007))) (node (node (lf 7583703087) (lf 9372026949020989390894) (lf 7583703087) (lf 7583703087)) (node (lf 14027432077) (lf 1125993373518610465) (lf 14027432077) (lf 14027432077)) (node (lf 16175112397) (lf 9076707892761608142868) (lf 16175112397) (lf 16175112397)) (lf 3359103)))) (node (node (node (node (lf 1269901) (lf 9371648630159615164432) (lf 1269901) (lf 1269901)) (node (lf 3624304691) (lf 9371783759039157452854) (lf 3624304691) (lf 3624304691)) (node (lf 7583965263) (lf 1098986069003108385) (lf 7583965263) (lf 7583965263)) (node (lf 69276749652046) (lf 1044926383350677530) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 116560313417877) (lf 8043618169236979400728) (lf 116560313417877) (lf 116560313417877)) (node (lf 3825655849) (lf 9298239990318203011150) (lf 3825655849) (lf 3825655849)) (node (lf 12618104422856315822162) (lf 7231862344203410636812) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69277286588470) (lf 9002776810074652622884) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 1288081174635479071) (lf 6420223629252828135454) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 12685058205) (lf 141300801323082) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 801725405597155354) (lf 14832853205) (lf 14832853205)) (node (lf 69827243728959) (lf 1126015366704611410) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 11745468587) (lf 9371846801737359360040) (lf 11745468587) (lf 11745468587)) (node (lf 116561924391109) (lf 1071946878649925665) (lf 116561924391109) (lf 116561924391109)) (node (lf 15638241445) (lf 1126015365093998674) (lf 15638241445) (lf 15638241445)) (lf 3473729))) (node (node (node (lf 10537279629) (lf 7600842263873569800208) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864357) (lf 9371846811632964010042) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948497) (lf 1157559258746617938) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913457) (lf 7748434236359582302234) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1777817) (lf 7379409283991684235292) (lf 1777817) (lf 1777817)) (node (lf 12416524441) (lf 9372081016405773746266) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 1125991175703969804) (lf 8120901657) (lf 8120901657)) (node (lf 1144050111280234678) (lf 9224254832549881741348) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 28590255439909) (lf 6641611579735509680158) (lf 28590255439909) (lf 28590255439909)) (node (lf 12819325103) (lf 945837291111456788) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 1071946880798015524) (lf 8523604047) (lf 8523604047)) (node (lf 1056889) (lf 8781532978078582079530) (lf 1056889) (lf 1056889))) (node (node (lf 11879686309) (lf 9371765739143089799212) (lf 11879686309) (lf 11879686309)) (node (lf 15638012101) (lf 115459861659681) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 7748326146669990330388) (lf 136904835899561) (lf 136904835899561)) (lf 3359067))) (node (node (node (lf 13892837519) (lf 9372026932528314974224) (lf 13892837519) (lf 13892837519)) (node (lf 134702591025301) (lf 9298276008120105762874) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 1126035157578367094) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 9076707896060143026202) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698143899) (lf 8043555121041219354652) (lf 14698143899) (lf 14698143899)) (node (lf 103916399648939) (lf 141298385387532) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626341195803) (lf 9002893890470824935436) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827377979483) (lf 9224480012531250675748) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12215189671) (lf 7822257243650597011486) (lf 12215189671) (lf 12215189671)) (node (lf 466993) (lf 801729254693158938) (lf 466993) (lf 466993)) (node (lf 778273) (lf 909820592747266090) (lf 778273) (lf 778273)) (node (lf 3490065) (lf 9224443987032766529578) (lf 3490065) (lf 3490065))) (node (node (lf 131403384971407) (lf 7600959373956556062766) (lf 131403384971407) (lf 131403384971407)) (node (lf 42336231399437) (lf 909820591874850858) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 1071947980712296468) (lf 16846282987) (lf 16846282987)) (lf 3424633))) (node (node (node (lf 46731190542357) (lf 6198817661073102192664) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 9372081006510169096264) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 747678911399362572) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205973) (lf 765703207124287524) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 103914386186381) (lf 9297996768450533867548) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 88520619311124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855771) (lf 9076897039547911536652) (lf 138003407855771) (lf 138003407855771)) (node (lf 9372076526007534436538) (lf 909834888009039940) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 15637749927) (lf 9372062969021915398174) (lf 15637749927) (lf 15637749927)) (node (lf 1515681) (lf 1157559254988521498) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 945863683417456708) (lf 1810641) (lf 1810641)) (node (lf 3408169) (lf 9076743938051301589042) (lf 3408169) (lf 3408169))) (node (node (lf 3288670225) (lf 8043618184630142189620) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 882803394304573490) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174915757) (lf 747687708432039962) (lf 16174915757) (lf 16174915757)) (lf 3539327)))) (node (node (node (node (lf 1400975) (lf 6641539514444890226704) (lf 1400975) (lf 1400975)) (node (lf 133602945179827) (lf 9150512902146787754038) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965257) (lf 945866977925742625) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 1125991176643493914) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429905055) (lf 9371873814539030609944) (lf 14429905055) (lf 14429905055)) (node (lf 3825639449) (lf 9372026969911710318676) (lf 3825639449) (lf 3825639449)) (node (lf 14967038163) (lf 9002749775282748817420) (lf 14967038163) (lf 14967038163)) (node (lf 136905775538359) (lf 7453286336677250744356) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8191210140627843104910) (lf 7895963155152276619294) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980091037) (lf 134149948997665) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1044919785475604506) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711701987074490430) (lf 1108019659892768884) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1053944579064430763) (lf 9150512894450206359592) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5839118409) (lf 1125990074983677985) (lf 5839118409) (lf 5839118409)) (node (lf 16443547845) (lf 1099009160492515438) (lf 16443547845) (lf 16443547845)) (lf 3375433))) (node (node (node (lf 13758603405) (lf 7527109330774125920272) (lf 13758603405) (lf 13758603405)) (node (lf 93091568025198314593222676) (lf 8043708259921224646714) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5772050515) (lf 1157562557281550418) (lf 5772050515) (lf 5772050515)) (node (lf 16175194345) (lf 9076599809669085937690) (lf 16175194345) (lf 16175194345))) (node (node (lf 50029859676187) (lf 7895918118056491204636) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064487963) (lf 88520082333708) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384921) (lf 9076563773175485513740) (lf 14564384921) (lf 14564384921)) (node (lf 66528440393785) (lf 9002920925262728740900) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3490021413) (lf 7822203200455068467230) (lf 3490021413) (lf 3490021413)) (node (lf 12819292319) (lf 1098959680723755028) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 93469629595690) (lf 14967070927) (lf 14967070927)) (node (lf 2105593) (lf 8560199070791429079082) (lf 2105593) (lf 2105593))) (node (node (lf 12684992653) (lf 8855364991469339918380) (lf 12684992653) (lf 12684992653)) (node (lf 1663051) (lf 141302814785640) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 747687708029386772) (lf 132506789159081) (lf 132506789159081)) (lf 3473761))) (node (node (node (lf 1225023081257508876) (lf 6198808653873847435288) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 134702322458773) (lf 8855365006862502707272) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 91268995710988) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867061) (lf 9002956948562189631514) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 6862999529118679597084) (lf 1286173) (lf 1286173)) (node (lf 138001394393243) (lf 801729253753634828) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072629275) (lf 8560199054298754662412) (lf 67626072629275) (lf 67626072629275)) (node (lf 69277555056730) (lf 945849391376908330) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 57728185999397) (lf 9150422816960100646942) (lf 57728185999397) (lf 57728185999397)) (node (lf 1056817) (lf 1157536165243994138) (lf 1056817) (lf 1056817)) (node (lf 729169) (lf 1098971777097170986) (lf 729169) (lf 729169)) (node (lf 3473689) (lf 7748515314347014651954) (lf 3473689) (lf 3473689))) (node (node (lf 7010555477762724118670) (lf 9371864819434403758126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082885) (lf 1157552658992398378) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250155) (lf 7453250299084138692628) (lf 16846250155) (lf 16846250155)) (lf 3539321))) (node (node (node (lf 46181367611413) (lf 6862900447727854010392) (lf 46181367611413) (lf 46181367611413)) (node (lf 135802102669479) (lf 9372026965513663807564) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 747682209934295052) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 945847192219435044) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121508719730837) (lf 9371864809538799108124) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107771) (lf 11141234721) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 765693310043242516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619420) (lf 1098986072358944836) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15637749925) (lf 8855220874082240544808) (lf 15637749925) (lf 15637749925)) (node (lf 2105505) (lf 1157562553523453978) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 1107993270003089476) (lf 2105561) (lf 2105561)) (node (lf 3391789) (lf 9224443991430813040690) (lf 3391789) (lf 3391789))) (node (node (lf 11879702697) (lf 9371864822732938641460) (lf 11879702697) (lf 11879702697)) (node (lf 7449731147) (lf 945853786940391474) (lf 7449731147) (lf 7449731147)) (node (lf 16980222125) (lf 7453223280784909303834) (lf 16980222125) (lf 16980222125)) (lf 6420151563962208682000))))) (node (node (node (node (node (lf 13490266265) (lf 8043465042451602014224) (lf 13490266265) (lf 13490266265)) (node (lf 16174686381) (lf 9371927873127721943092) (lf 16174686381) (lf 16174686381)) (node (lf 1071978771065200842) (lf 1157559256599134258) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1135035764260307116) (lf 9076536759274302636058) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 117108525703317) (lf 8043492068447412797464) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968418983) (lf 9150548944137946316878) (lf 135801968418983) (lf 135801968418983)) (node (lf 9002984002601856041108) (lf 8781343810401557757964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298276040562678857908) (lf 1125991177314582564) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8117414157133615890572) (lf 9150566931048665137180) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 141298653839402) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 1044916486940721172) (lf 8389369947) (lf 8389369947)) (node (lf 16980599029) (lf 1071967773129556042) (lf 16980599029) (lf 16980599029))) (node (node (lf 32438747504683) (lf 8043618178033072422952) (lf 32438747504683) (lf 32438747504683)) (node (lf 5100863557) (lf 882795697723179044) (lf 5100863557) (lf 5100863557)) (node (lf 1925349) (lf 1098989369283215434) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 9224317900536851087428) (lf 3391797) (lf 3391797)))) (node (node (node (lf 909820593553129612) (lf 7822131135164449013776) (lf 909820593553129612) (lf 909820593553129612)) (node (lf 133053390684339) (lf 9371927874227233570870) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948559) (lf 1157559258209747018) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788374734) (lf 8560054946807259938842) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14362787998) (lf 9372080980121890029592) (lf 14362787998) (lf 14362787998)) (node (lf 12416639157) (lf 9298276023513268551766) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 882796795825520652) (lf 8120901719) (lf 8120901719)) (node (lf 140204310421687) (lf 9076599815166644076580) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 270353) (lf 7379472335485979164702) (lf 270353) (lf 270353)) (node (lf 4228309039) (lf 141304022548602) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 91270472122404) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106334) (lf 8560090984400371990570) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11068316686594672508940) (lf 9298140890235679752232) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1646665) (lf 141298654036010) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 1126035156303298678) (lf 66528037642281) (lf 66528037642281)) (lf 3490125))) (node (node (node (lf 112711552966797) (lf 9371783738148436525072) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996995733) (lf 9150548933142830039098) (lf 103915996995733) (lf 103915996995733)) (node (lf 133605361377491) (lf 1157562558757945448) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 9002893898167406329882) (lf 16846332147) (lf 16846332147))) (node (node (lf 49481915809819) (lf 9371657643955939688476) (lf 49481915809819) (lf 49481915809819)) (node (lf 34638576050203) (lf 137449759055994) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711884953) (lf 8560090967907697573900) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955257345633878072) (lf 9224317882944665042980) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1026919682631073957) (lf 7896017198347805163550) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 516157) (lf 738678859909857306) (lf 516157) (lf 516157)) (node (lf 14967038111) (lf 127554490056808) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 8781596028473365381162) (lf 3514795) (lf 3514795))) (node (node (lf 1360147564766560303) (lf 9372080991117006307372) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 13893214411) (lf 141304022745210) (lf 13893214411) (lf 13893214411)) (node (lf 1117020815994978472) (lf 9224110708565712601108) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408241))) (node (node (node (lf 11879456911) (lf 7379400274593406222360) (lf 11879456911) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 9150548940839411433544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 945833996469288972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 65978550091828) (lf 9224416956638909235226) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 51129237069837) (lf 7379535384781250838556) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001260109995) (lf 1157536164304470028) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 8781596011980690964492) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067163835) (lf 1125993376472055850) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 101716168335525) (lf 8043735266125826129950) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564833) (lf 1044923634571608090) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 945853787812806706) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473693) (lf 8781560004074392862770) (lf 3473693) (lf 3473693))) (node (node (lf 8781505959233624260750) (lf 9298086850338686091310) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738507) (lf 1157559256062263338) (lf 14832738507) (lf 14832738507)) (node (lf 16980467885) (lf 7453286327881157722132) (lf 16980467885) (lf 16980467885)) (lf 3473789)))) (node (node (node (node (lf 13423149208) (lf 6862891436130552741904) (lf 13423149208) (lf 13423149208)) (node (lf 1466419) (lf 7379535399074901999670) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 945863679390810145) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 882796796765044762) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 116558702772373) (lf 9371657641756916432920) (lf 116558702772373) (lf 116558702772373)) (node (lf 16577454263) (lf 9298140911126400680014) (lf 16577454263) (lf 16577454263)) (node (lf 7986683991) (lf 747687707492515852) (lf 7986683991) (lf 7986683991)) (node (lf 66528440148023) (lf 7748398213060121411620) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1288081172622204954) (lf 9372062967922403770396) (lf 1288081172622204954) (lf 1288081172622204954)) (node (lf 12685107357) (lf 141300398669892) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 738675010813853722) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 1044950573411795026) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3892674603) (lf 9371783751342576058408) (lf 3892674603) (lf 3892674603)) (node (lf 125907840344261) (lf 1157540563961659428) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908965) (lf 1071972169565454418) (lf 1908965) (lf 1908965)) (node (lf 3375425) (lf 9076897073632771997770) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217707533) (lf 6862963493724590800912) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 8043681238323460374586) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 1157552661676752978) (lf 14027432081) (lf 14027432081)) (node (lf 1144045712696787118) (lf 9224137733462011756570) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10330573028833030774804) (lf 6641539521041959993372) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12416622761) (lf 9372026973210245202010) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 1071947980175425548) (lf 5973385241) (lf 5973385241)) (node (lf 1144050661371822262) (lf 8781532974780047196196) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1319057) (lf 7895981169550786134046) (lf 1319057) (lf 1319057)) (node (lf 8523341871) (lf 765693303332282388) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 909817294212382756) (lf 6376087583) (lf 6376087583)) (node (lf 2105473) (lf 9224173771055123808298) (lf 2105473) (lf 2105473))) (node (node (lf 11611234469) (lf 7600842279266732589100) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035269) (lf 141300398866500) (lf 128107132035269) (lf 128107132035269)) (node (lf 65978214719528) (lf 6567734525950431543316) (lf 65978214719528) (lf 65978214719528)) (lf 3424597))) (node (node (node (lf 13892722831) (lf 8043735258429244735504) (lf 13892722831) (lf 13892722831)) (node (lf 134702322573461) (lf 9371927876426256826426) (lf 134702322573461) (lf 134702322573461)) (node (lf 133055538446547) (lf 1157560360539963508) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577880275) (lf 8560199061995336056858) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698127515) (lf 6862963500321660567580) (lf 14698127515) (lf 14698127515)) (node (lf 67623924949035) (lf 91268860616716) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626341195859) (lf 9224173754562449391628) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302006923448) (lf 9076870031144286797860) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100617059377319) (lf 7379535385880762466334) (lf 100617059377319) (lf 100617059377319)) (node (lf 499769) (lf 765696601867165722) (lf 499769) (lf 499769)) (node (lf 778333) (lf 137450094706810) (lf 778333) (lf 778333)) (node (lf 3408145) (lf 8781695107665167712298) (lf 3408145) (lf 3408145))) (node (node (lf 105015105904807) (lf 8043618181331607306286) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535388921925) (lf 882798990016725025) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056427) (lf 909818394126663700) (lf 2056427) (lf 2056427)) (lf 3506545))) (node (node (node (lf 7674638256168252850316) (lf 8043483061248158040088) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65425170161715) (lf 9372026963314640552008) (lf 65425170161715) (lf 65425170161715)) (node (lf 121510330785989) (lf 1107963583054921740) (lf 121510330785989) (lf 121510330785989)) (node (lf 134706483601589) (lf 9076897047244492931098) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 85837127663781805736230924) (lf 8043618171436002656284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 1157559254048997388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066907) (lf 9003056020057410568204) (lf 122610245066907) (lf 122610245066907)) (node (lf 9372081034555501134010) (lf 1098976176754294834) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 128104984289447) (lf 9298140884738121613342) (lf 128104984289447) (lf 128104984289447)) (node (lf 1548449) (lf 1071941382367461402) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 1107983374398439474) (lf 2105567) (lf 2105567)) (node (lf 3408159) (lf 8560235103986494619698) (lf 3408159) (lf 3408159))) (node (node (lf 3288703017) (lf 9372080992216517935150) (lf 3288703017) (lf 3288703017)) (node (lf 14832738501) (lf 1125993376136511530) (lf 14832738501) (lf 14832738501)) (node (lf 16175112365) (lf 9224281845351552991252) (lf 16175112365) (lf 16175112365)) (lf 3383707)))) (node (node (node (node (lf 1400973) (lf 6198817656675055681552) (lf 1400973) (lf 1400973)) (node (lf 3892740147) (lf 9371846809433940754486) (lf 3892740147) (lf 3892740147)) (node (lf 5436465169) (lf 1157559257807093828) (lf 5436465169) (lf 5436465169)) (node (lf 69276749652014) (lf 1071947981114949658) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 12282224793) (lf 9297996766251510611992) (lf 12282224793) (lf 12282224793)) (node (lf 3825655833) (lf 9372026966613175435342) (lf 3825655833) (lf 3825655833)) (node (lf 14564384979) (lf 7748371178268217606156) (lf 14564384979) (lf 14564384979)) (node (lf 65978684325942) (lf 9076563786369625047076) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 10671579279) (lf 6862945487022662680606) (lf 10671579279) (lf 10671579279)) (node (lf 16980091061) (lf 141302814589032) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 882790198889971738) (lf 14832853197) (lf 14832853197)) (node (lf 69826975227999) (lf 1108013062823002216) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12550774955) (lf 9371864816135868874792) (lf 12550774955) (lf 12550774955)) (node (lf 125358017413317) (lf 1157555957124677668) (lf 125358017413317) (lf 125358017413317)) (node (lf 2007269) (lf 1071984264193359976) (lf 2007269) (lf 2007269)) (lf 3506497))) (node (node (node (lf 11611021453) (lf 9371729694952907980816) (lf 11611021453) (lf 11611021453)) (node (lf 64325524299813) (lf 8043699252721969889338) (lf 64325524299813) (lf 64325524299813)) (node (lf 8855378520966094717072) (lf 1157560358258262098) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577380161132323012656) (lf 8560090975604278968346) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 12416393365) (lf 7526983236581629083676) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 9372063014101892137072) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 7748398199865981878284) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 7748542328248197529636) (lf 2039929) (lf 2039929))) (node (node (lf 28590255439909) (lf 6862972508620426952734) (lf 28590255439909) (lf 28590255439909)) (node (lf 12819325087) (lf 1157540562887917588) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 1098968478562287652) (lf 6375989279) (lf 6375989279)) (node (lf 1056881) (lf 9002893906963499352106) (lf 1056881) (lf 1056881))) (node (node (lf 11879686285) (lf 7527109346167288709164) (lf 11879686285) (lf 11879686285)) (node (lf 15638077641) (lf 115459862306898) (lf 15638077641) (lf 15638077641)) (node (lf 128108474212521) (lf 8559982885914686996500) (lf 128108474212521) (lf 128108474212521)) (lf 3375457))) (node (node (node (lf 13892968591) (lf 9372062961325334003728) (lf 13892968591) (lf 13892968591)) (node (lf 103915996881045) (lf 9372062984415078187066) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 1157562559697469558) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 9224281848650087874586) (lf 16309182643) (lf 16309182643))) (node (node (lf 120409073901723) (lf 9297933718055750565916) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399648923) (lf 765688905285771276) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072694859) (lf 9076680866765797359628) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827377979451) (lf 801734203300790314) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12215238823) (lf 7896044219945569435678) (lf 12215238823) (lf 12215238823)) (node (lf 466977) (lf 1157522971104264218) (lf 466977) (lf 466977)) (node (lf 761945) (lf 945849389766295594) (lf 761945) (lf 761945)) (node (lf 3522833) (lf 9224471008630530801706) (lf 3522833) (lf 3522833))) (node (node (lf 105015105872015) (lf 8855337970971087274030) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052440094493458500) (lf 1157536166317735978) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943819) (lf 1098969578476568596) (lf 16040943819) (lf 16040943819)) (lf 3449251))) (node (node (node (lf 46732801155093) (lf 6346391613663047041048) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639155) (lf 9371873843126332932172) (lf 12416639155) (lf 12416639155)) (node (lf 117112149942421) (lf 6272559594774731063308) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641074869) (lf 801732004143317028) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 121508719730843) (lf 9371783744745506291740) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124085) (lf 88521021964314) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 693635716005183508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 945863685028069444) (lf 2072701) (lf 2072701))) (node (node (lf 11879653541) (lf 9372080983420424912926) (lf 11879653541) (lf 11879653541)) (node (lf 2105529) (lf 1107974029354909722) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 1044942875219787844) (lf 2105565) (lf 2105565)) (node (lf 3424553) (lf 9224317890641246437426) (lf 3424553) (lf 3424553))) (node (node (lf 7583703081) (lf 9371783757939645825076) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 909824992068845618) (lf 1695823) (lf 1695823)) (node (lf 16980418765) (lf 6272631660065350516762) (lf 16980418765) (lf 16980418765)) (lf 5756068777307456864272)))) (node (node (node (node (lf 1663119) (lf 6862900443329807499280) (lf 1663119) (lf 1663119)) (node (lf 133603213631667) (lf 9371873831031705026614) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436416017) (lf 1157540566511796298) (lf 5436416017) (lf 5436416017)) (node (lf 140203907735727) (lf 6567806586843004485658) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12215107736) (lf 9298140881439586730008) (lf 12215107736) (lf 12215107736)) (node (lf 8120639541) (lf 9372081013107238862932) (lf 8120639541) (lf 8120639541)) (node (lf 16577650899) (lf 9076536751577721241612) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672215) (lf 7748434241857140441124) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1318945) (lf 8043537107742221467678) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 134151224279156) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 1071941383239876634) (lf 16980353237) (lf 16980353237)) (node (lf 140204578889967) (lf 1126034058402283636) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1417261) (lf 9371873823335123632168) (lf 1417261) (lf 1417261)) (node (lf 647241) (lf 1125990077601628196) (lf 647241) (lf 647241)) (node (lf 16443547813) (lf 1108016359747272814) (lf 16443547813) (lf 16443547813)) (lf 3424585))) (node (node (node (lf 13758734477) (lf 7822257235954015617040) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740197) (lf 8855364999165921312826) (lf 101716973740197) (lf 101716973740197)) (node (lf 6040485971) (lf 1071984262045827105) (lf 6040485971) (lf 6040485971)) (node (lf 16175194321) (lf 9224173762259030786074) (lf 16175194321) (lf 16175194321))) (node (node (lf 50031738724379) (lf 8043492070646436053020) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232307) (lf 88521021857818) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 9224137725765430362124) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445950943320) (lf 9076707901557701165092) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99517413531813) (lf 8043564129339985739806) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 1157559254585868308) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 97867676106802) (lf 17114587355) (lf 17114587355)) (node (lf 2105585) (lf 8781559999676346351658) (lf 2105585) (lf 2105585))) (node (node (lf 6936768500368374268044) (lf 9371873825534146887724) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 50033081294923) (lf 141303217438830) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 6272631656766815633428) (lf 136904835670185) (lf 136904835670185)) (lf 3490145))) (node (node (node (lf 10035389090458612408332) (lf 6346382606463792283672) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 6936804533563976614036) (lf 9150512912042392404040) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327672045637) (lf 765690011374141452) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305913909) (lf 9076743924857162055706) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15944730714125) (lf 8043591149838238384156) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 882782497342234636) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961242) (lf 9002920912068589207564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69277555056698) (lf 1044928583179239466) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 1333096279248805924) (lf 9297996769550045495326) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 96718788214909369626001440) (lf 945840589646340122) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 1107978976351928362) (lf 1056857) (lf 1056857)) (node (lf 3490073) (lf 8781532982476628590642) (lf 3490073) (lf 3490073))) (node (node (lf 8781505959783715651750) (lf 7896134300734210031662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432139) (lf 1071950177184858145) (lf 14027432139) (lf 14027432139)) (node (lf 16980517099) (lf 7748398204264028389396) (lf 16980517099) (lf 16980517099)) (lf 3375485))) (node (node (node (lf 46182978224149) (lf 7379409281792660979736) (lf 46182978224149) (lf 46182978224149)) (node (lf 105015642841255) (lf 9372062994310682837068) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 6567734521552385032204) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 1044926384021766180) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6936696433977169445004) (lf 8043708243428550230044) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094074925) (lf 11141390478) (lf 4094074925) (lf 4094074925)) (node (lf 9224362949183415074970) (lf 801722107062272020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020102025499227619388) (lf 1107993271613702212) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15637815465) (lf 9150368779262130241576) (lf 15637815465) (lf 15637815465)) (node (lf 9445588753034933305504) (lf 765702099425329185) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 1126007668512604228) (lf 1777825) (lf 1777825)) (node (lf 3457325) (lf 9224471013028577312818) (lf 3457325) (lf 3457325))) (node (node (lf 11879702673) (lf 8855364995867386429492) (lf 11879702673) (lf 11879702673)) (node (lf 12322920488879407095882) (lf 1157540564901183538) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1135039063198040268) (lf 7748371185964799000602) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 6862873421732043227152))))))
set_option maxRecDepth 524288 in
private def p32728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf439d85810b8617044dac13f203e18223beca19026217442e987390e7e28a439d8a2d0e5e00a40dd89b503e60c1c0d4877d0efe1d043a287c70fce1c142ac90610c6d286682e904f0b9e17442e9858b0b0e1ce439e8a2b0e7e28a439d8a2d0e5e16042bb837d06e2041c472851306121c143f087410f8e2dd47cf867d20ca407c3048a19027e10644c181f70b4e18ea82ed04f0b16161c39c873d14561cec51689f10cfe197482a8b74a09f161c39c873d14561cec516872f00e2413c098905d13e2053432e8303053e17a411e8a190f12143c3a187e50e094176827905d20aa173c2e885d30b0e1ce439e8a2b0e7e28a439d8a2d0b020dc41b4824b05da285482b865b1442419480f8609027e260c2e185a720bd419639c836906e20bb450a873d14561cfc5148a170b82169482fcc0317ba0b3c623505d8b16161c39e873b04ba19fa827c0710b9e174c2c585870e721cf4515873b145a1cbc1b8836920ba417c4f8867f0cba0c0c14f8c5317ce413c2f48a190a1e1c143f287430f1208ec10782cf20c70bb450a504f8e721cf4515873b145a417482f89f10cba161c2c5867f0ba61cfc5148609209e0f341f8905198861694828505d8ba2174c2c585870e7e1cf439d85810aee0dec1b881bf0c120fd482e847f0cf941762e9905d207d417e2e885cd0ba6162c2c3873d0e76417c33e905d1892418600989caa0bf173c2e885d30e761ce451685770ade0dc41b4808b11ca005417884fd142a289c05f86d916f9417603885cf0ba6162c39c873d14561cec516837706e20da432d865d144227c4044808b04c208a444988e505e2049415284b50a260c2405c80eb20b71d943a090598eb202ba82ad05500e2173c2e9858700521ce439e8a2b0e7e28a439d8a2d06e20da409881bb136a05340f983070352092c3bf82ed0e8a28543b390570cb62884044808b11262394092851301dd415e6298be7059e301a82ac58b0b0e00a439c873d14561cfc514873b145a1cbc2be857720a604c40dd89b50c1207cc18381a907e21dfc245874514421f9c32d850b0e09414e39c873d14561cec516837706e209a44f8865d17362cfc1178225180d413e50f80290b4601c439c873d14561cec516873f0e5e26d43008609060e162c2e783cd07e217041d3904f20a219f433f80890116224c4728125054a12d428986c701de3f4c3e95051870e305a827c7390e7a28ac39d8a2d06ee0dc41b486590cba27c4130904d8452411e00a82f0943f1ce439e8a2b0e7628b439f85810aee0dec1b881bf0c0218242c585d10b820fd41c6867d1442196c81f49cb8e721cfc51485810ade0dec1b4860b03c6102c4e58611143d2dd639c83710aee0df408388e515de2cfc06f904716e9412e058809ea093007459150478e7215dc1be8371208e041c82488e4a07f2f9c577873906f60dc481f8b9aa0932bbc39c858106fa0dec1b88bc30042006c0378155107605a401581bf1369411e05c87390e7628b4561872f00e2410447290458a260c2407590438ed21d1c3f48704a0831cec39c8a2d06f60da40668bc30042006c0678a15144e055c36c81e318a61754378503f837e06944da503d8caa0ba4114503b87fa31327cfc59f0c963e7a81cc73f0e7617342ff503787aa0f0a81ac239027940ce0cf818ca0631cfc39d85d30bfd40be28d80cf020940b619b80d3023940ae2dd86d091af40ac17e82f911ad40ae467830711e9404680880eea0530da42b7811ca04f04ac187833306fd406680c84f8a04b16540a55023897e1212570cae115c60dfa810c56f0ae20dfa80fc38d0a3a0fd280ec5150a2e0e6a80dc79106bd4066224844b0ca613f2802d00506bd405e32286aea02b1d243e150138e861f52808c5670eca1f8c3dc500b8a06402a807c7e30ef9402e294900aa01b04ac29280470209402e252843b0ace118c3dc90098fc61eb23dfc7470f7e159a803c3070a1e06a41ed87810f4f1f043d350058f1e1fb63f787eca0073b1c26c8ec0a0031f8c3c34b8797122e1c1bf4fff85a23c827fec59307313fee2e786069ff30b8413f8ff78caa08a27fac5bf0da13fce446865d11153fc62e786029fdf080c189813f037d2e7e5cf8ba106fd3fb62df867c9fd71f5c3c44fe98c9a16327f3c5dd0b193f9609f831304c13f8e2c7858c9fc3173c2c64ba7979a2f2c1bf4ba5974a2e9c1bf4fdf86660baa7eec6550b193f6e19a82f09fab0c247ea4fd98e3e1ad27ebc5d50b191c76398871c9fab1ccc289835f01de1e447e9c7e30ec93f4639b86391f9f0d7c3e587cd0f293f3623b844c9f9719442c6498b84ba05324c4c73f0e761ce454d860f1529261639f873d131626142d289889f37193c7cd4aa38e7e1cf45514fc98b0215bc2798408954716a42d58aa29f8f194c2c64fc589b23f0e21f84511f833e8c1cd4fbf832618027dec5990b193ec639f873b1f610f961f2839a9f77115421f4fb58e7e1cec7da4fb981be03127dbc65d042d3ed60d786009f670b3410c4fb187c617fa7d7c3fd18953eb606f80809f531cf439d837706e219fc7d4825e9f5708c410b4fa98e7a1cec23c867c9f4f08cc10b4fa5833e063a7d1c3cd07853e863478a989f3f1cf439d824d0cfd3e761fe83c49f371cf439c8f99893e1ab27cbc0df0065272639e873b1392279432e89e69f2b1cfc39c81d30c51) (ReplayFast.packedGroup 6 0x3bc0758703005202e436982f1032e00941fa8604888b1df439c873d14561cfc39d857d0aee17fc2228983095a12c425a8a21142e224c1c680b10905260e222873f0e761df42ff87390e7a28ac516872f0afa15dc2b789cb00e2260c32c865b0cba28844f884810112022c1f1889311ca04942898309142a1d043b287e101d61c0c05c84f9144e136c26e8c1e942b1ce439e8a2b054a049482c4983858a1ce439e8a2b0e7e28a439d8a2d0e5e28544c188e4942b272c03882c50e721cf4515872f142a1b1c3e987db0e821d1c3f0875f1446224c7dac125015d301e0fc84210c75288e39d8739145a1cbc0438085144227c42858a1f86061c1250ac2a5053e224c04289f09397111439f873b0efa17fc30087390aee0df41b889cb142a23940238106942b0b1439c873d14561cfc514873b145a1cbc4c1c51306121c1441d87e106aa0a8c15287411306224c3e3863b000e107450b49cb8e721cf4515873b145a15f42bb86590cb61214510483b8612144c36387050ef31f4c2e5c7e30fc1111639f873b0efa17fc30082c50e721cf45158a29145a1cbc2bb837d06e2272c4c182a303ee301c03885cb088a1b1c3e987d50e821d0c3f087c90c761564210870510760c240228a14888b1de40988c0700e21cfc39d877d0bfe180439c873d145616042be8577094e12b42588a231442285c222838d09163ea41dd803f0452065c50f47798b961ce439f8a291396260c0fb873d14560a8c162872f0ef21b1c2ae863b0f921d0c3bb81628b97301c03889cb0efa1cfc39d8601033e17fc16287390e7a28ac516857d0aee0ddc1b886590cb6197451089f10916098c134838d0cae08a47da85cb0576063c5ee4c078e721cf451589cb13060a8c21c873b058a28b43979009180d1de639c873f145207dc39e8a2b05460b143ec87450ef2058a804c65b095a142c363846520121f4a603c9cb0e7e1cec3be85ff079a0b1439c8a21180e2cec23b904187163042603c73d0e7e170a5bac6570b19272e39f873b0efa180439c873d145628b41bb837106d22dd42c686570ca63f944f8865d2092415c83142c58efa0b144e58b9b8b2e2dd6324858c9397272c39c873d14561cec516873f1452169c4c183770efa2dd43008fe513e2197460385a5142e001c5cd903f82d22f0a5cdc7390e7a28ac39d8a2d13e219745cd822f167e023401d9049207d2dd64e587390e7e28a439e8a2b0b4a285c2d389830e7628b42bb837d06ee0dc42cd8261000a001c4f8883b1126197414f812703f2108425a8c07173608bc59f80af0eb602343a190410ea20414014806293970b1439c873f14521cf451585a5142e169c4c1877d06ee0dc432b8229044a272c2cd8269000a001c038883b1126049c0fc8421054a12d4561c0af0eb61d0c3a8806093971cfc39d86010bfe065c01f8fee858b1ce439f8a290e7a28ac2d28a170efa1cec1628ac30c0217fc4e583f1071a2dd23c4c789209b1f5c3f24b758e761ce4516873d1456288432d873f1452169450b85a71306001c8248fef01262dd24e5c7390e7e28a439e8a2b0b4a285c2d389830e7628b42be857706ee0dc424089cb1442001c09f865b04d2023c820900c9587413416287390e7e28a439e8a2b0b4a285c2d389830b461cec516872f0afa15dc1bd837706e20da42c485990b3612040c18a21000e055c32d84ad0a16224c5618c35182e0a9422b8b3f015e1d64114808f20821d040cc82f10fc21b4c37e504d858a1ce439f8a290e7a28ac2d28a170b4e260c39d8a2d0e5e15f42bb837706e241342cc859b09020984510800713e2196c256850b11260c0c14f8ac30e0a01dc3f580af0ec31d243b0504d858a1ce439f8a290e7a28ac2d28a170b4e260c3be873b145a1cbc2bb837d06ee0dc430085ff1fca27c432e830313960e041f8838d144212b428587050fca1d0c3d7846700e201e450ac10711c9272e39c873d14561cec51689f10cba30d439f8a290b4a285c2d389830afa15dc2408c171442115c0038093167d0b1639f877d0e76165c30085ff079a272c2c6864b0e721cf4515873f1452169450b85a7130615f40038893096a0a94002883b084207e409386590e7628b4397857706fa0dc4826866f090627c40388303015e1d643ad87410e861e1c3f087510f2608ec38286ff00c60d7c289850700520b144728a27142a0344082504d8e721cf451584b5054a1cfc51481270cb2169c4c185a50e7628b41bb83710d0e288409f850b04be01c405787590e821eb41c3846693971cfc39d877d0b2e17fc300873914521cf451585a5142e169c4c1872f0afa15dc2b7837706e20e041f1838d0cfa1a1c51086450c8e192c09f84f704be289c00280711076128c09384212016288a4dac01303c51df64da83710efa0ddc82785870e7a162c39d85d30b9e414c33f825f06e20da482649b58b0e1cf42c5873b0ba6173c827877d20a619f42e8873914561cfc51485810aee15bc1bd8371037e287c30483f5203e11d450b84f70b4a289c6238c2109ae30ba3bed04f0e721cf42c585cf0ba217342e98a2b0e7628b41bb837106d241743be86590cb641541318a2104520bc450c89b51882006c4e549b58e721cec516873d14561df432d8a210cb2415482e85d10b0e1cfc51485810b4e16944c189b5142d2d065a086b9167528662e885870e7e)) (q (ReplayFast.packedGroup 6 0x2d3639c873f06fa40a44b9873b15721cf455b857d0aee0ddc1b886590cb6197454e8a09090a098c60b80a7050a086c52980bb1699305e39c873f06fa40a44b98443182e2aba804c73b0e7e00f401d86049f2b1cfc39c85810aee0df41b883f50792007c0118aaf020a40a44868973182f02f457c4b8f8e5e1f843824aef8f821d7a50fc1ed0c7528665d783ab1779271639f873903b618a24cac5cd0c4d25d661083fd1881239618480ee914b1cfc39c841908222a5a42bc65d143d1ede39f873d0e76165c33e858b0c011d1639f87390e8a169450c47458e7e1ce44ca8a6e826f1cfc39e88e480ab015405881368d7b159c08984ad882a1eda09bc137095a11442c0857707ea15dc1be83710d7a023a267c75b0fae1eea256c137007a1144047446380460fd21fcc7450ea50156228873d0e7216641cc83f900aa049409388a50006215a02ac73907f21cf402a84af0162229220ac7ef0ed9015639e873907f21cfc55b813707c60e04285872f0b0215bc25684cf00aa10542b34055826e0e041f183f9095a0fc42bb837d06e2154c02a810508c5015639e87390b0215bc02a8ab301aa25d429b8a990036102202ac73d0e7216042b7852b0a5e2a644ba80550811118e28580710e7a1ce439785770ade271455984f909fa10e436984630e0641343d749c588a201c439e87390e5e402c2978aa912ea243e04c808e882b10542108a9910ae101c20480510f5b173431444cf8a1601c439e87390e5e15dc2b787b70f721eec3a587410e861db43b287ad0fc21d6c23384630e06198421c86d3141613dc55986d909b6135c2678a5701d62d7448780cb010a25d44528111069202aa256c73d0e720dc418482fd060e243c52b89c5019a40321fcc4510b3204dc1f883e307020f3428580710e7e1cf439d87390e5e0dec1b8865b095a119c3d687af0e821d0c3ac87b90fca1c141a7835305fa02bc1fc86810cfa09742c58601037e02c40cb889887f31cbc61383c107f20fec2b3413788a2310c804873b0e7e181409a814306f60dc47ca859b0b1e04dc32d8c1715de27c40df4aef8e761cfc30281b315de0f540128c26826f16042be83bb033e1cf439c837b06ee0dc41b48b8f14e6305c6088b870b52198409b4f95826a1cec39f86050286114439e87390b0215bc2ff9039206217442038f950cb6198454c8a0b207e2e3c60983fd181940fe39f873d0b863fbc3d0803b011d3e562c0856f080e1ce42be8c171892309c1c183fd14c23e541dd5009826a050c228873f0e7a1ce42c0857d156e196c6218c17070629bc1dd858f1f2b1d5c5e14c438b320e6a5c7c73d0e7216042be838107060eec53941358b2e04d247ec0af139603ba09ac1350e761cf439f88fd0cf92c8e1688218958305a450b4a7f8e7a1ce432286ad14fb123421e4a798c96093c53bc28504491e263c4823a94530054814413588f21df439f873d0e761ce42c0857d14520eec2c88a770c8a1ab433f85c3091a08ac12e81590e7e1cec30285ff0b9e17440cf813494ef1644513875708f215f42b7837706d2296e2518293147302c40514a2b87420e22514c73f0e7618144c1825d011227f401b800a944f1cf439d864b049e19fa09ac13517422e2c5c78a2389ae1102510c4db088128662d589aa942f167c0a549958b4e265250ac73d0e7619fc045867c93fb1cfc39d837b06e218142cb9031037d1df623f877c93bb0ed41cb47578e7e1cf40ba85c28e931d243ab49978576063a44dc73d0e7615f42bb867f0d02192424141638bb23e520a1c73d0e7229fc39f8a7d0e760dec1b883690c0a226c4fe81430b2e17fc81885cf037e3fbc2e18f9f132e0bb42d3905f1471050e44d873b0e7e181439c873d14fe2a0453e85810afa0dec1b88a150cb6050c0df90310b1e166482085a50776296a0a1c7390e7a29fc39d8a810cb629e44fe889b0e7e181453e872f06f60da4098813f035e050c4cb85ff20720a8c0fb85a70b9e28645ee8ac11882311c37d81630eee1d0c3c987c906be18ec0e284150842277453b884b00a2078a50ac9fd11361cec39f86050e721cf453f8a7d142a04fc0a189970b4e170c62149fd91361cec39f87390e7a29fc5408a7d13fa260c32e8a150b3640fc0a54a158e761cfc302837b06e206fc818858f0b3241424c1c73f0e7a1cec2cb867f11fb162c2ff489b80521cec39f86050376226c0d9873914fa1cbc2c0856f06f60da450a85970bfe40e42e785d1130623f4020884b024e07e4210806300261d540f1840b0e8e277453b87cf0c2218da50ac0290e761cfc30281bb113627c60098b2291371cf439c8a7f0e762a041bb83710cb2197432d89fd14f209a4038808b011223f444d81230a260c2407784b5054a416a4e5c7650fc61d624c1c7390e762a0439785770ade0dc41b481230a260c2438287e90e8e1da407680b905e213f451c80bf14f518263a287ca8c0b18242c386048f431cfc39e85c3000e1702343c6c7075a1f643e687a08d031a1c2c4868091cb163c2e0489380e2122a3bec59d07351af60118104888b018c3a887430eb602b2162c7390e7a28ac39d8a2d0e7e1cbc2c0857d0aee0ddc1b883690efa0b1422285890b32166c2c785970d5e2b046228c430d7a196c32e86bb144227c4245808b04c201c404488e50452224c2898309015e1d643a087650fc2) (ReplayFast.packedGroup 6 0xdec2cd88570e0a1c0c50486590cb61b4c54e805b028617fc81890390ba20c9c2458381080e2a5c45283d707b60efc0168aaf10aa043c27e43278da61cec39c873f15720c2428981230aee15bc1b8836900e2092c07582ed0172050652984fd2015016e39f87390e762ae439e8ab7061201743a087e10a261cbc382865b153a016c0f48ac880b701743a087e10e761ce439f8ab90612144c39e8ab70e5e016c54e865b0e0904362d0839880b701743a087e10e761ce439f8ab90a261cf455b872f00b605040868857141105060f4873f0e721cf455b858106fa0dec3a285c915d2037c0068b69021f006c037410d80ba1d043f087390e7e050409f81691386026439c873f03d216041be837b00de21540158ad481331cec39c873f15720c24289872f0aee15bc1b88369003a006c00f86010e06173c27e82f1207d016e098805d0e821e1c3b2873b0e721cfc55c83090a26048c0f4873d156e16041be837b06e20da447280eb01720434504805b10aa01bc04c8659021e05f4193824b003a012c1758b4d12e50c9e39e87390afa15dc1bb837104c612145a0849f05121aca087c73f0e7a003c3a285c901122cea04cc7390e7e1cec55c851300ba1d045c7405b8e7e1ce402d802b0132270a086c65d053e08f204cc13f0019017639c873f02461cf455b875900ba228c25a82a5015901763e981e90e721cf439f8ab70e5e026455284a700ba21544f880b10002000c4d585c905462ba459d86c501be043a02ec7390e7a1cfc55b805d14121d0c19382a3021a26aa193c7390e7e01745048099154a1e44091873b0e721cfc55c83090e5e1d0c1af87b90e721cf439f8ab7094e1cec55c851302461cbc2c0856f064e25cc299832d0ace27b420d841702862a5c02b83c708110c9e39f87390ade0df404b82c5063e0c9c52989ed00a640b2086c7390e7e1d3c091800714de107c03040998e721cfc3c8873b15720c24091873d156e1cbc04c809b12e60b1414c832906be02c439c873f00ba28243b7812303d21cf455b868f0e86215400089f10b922cec57480df02191d0e0f4873f0e7207d40f881eb1356270c4f681951fdd1a3e39f87390006001c42a81f5135501763b787590e721cfc091873d156e1d0c451805d0aa2129c5528099013625cc16283290229017639c873f0e7a2adc3ac874311460a7c39d8ab90cba1f4c3a781230e5e1b1c3a38079153a1a3c4f88855167e01740314b3f83d21cfc39c841b083e050c5378ac9871a3e5202ec73f0e7207d44d5800714de107c02e49f18002000c3a2468f8e721cfc39e8ab70eb21d0c4518747053e1cec55c865d0e5e1f4c361876f0246037c0878aa50132026c4b982c506520432087c76f0e721cfc091873d156e1a3c162809712e614cc08747478e721cf439f8ab7053e1cec55c865d0e5e1f4c36186c70eb21d0c451822b0e8e02c459f873b0e7a1a042be86890f721ce439f8ab90a26048c55b872f0ade27c42ce8475166e2b241c68a6f0e8a000442a841f0ace12442518aa495931ce439f8143072e00b4001885493e3165c44d474783d202c45644743853e048c25a8073015507a639d87390e7e2ae439e8ab700521d1c4518125096a0a940f48a0920124122138c1250a2601cc47241e98e721cfc1b887430aee0df40f4904113e20054081890d0032005c32c8a2912e600a4138828505892d3605d8a5293e327c43a187390e7e15dc1be8371002600540818b4d12192d065a08b3e8eb71cf439c82870ca21aba3a1c7390e7a1cfc55b874711460a9425a812500521cec55c807120aa02bc3ac875b0e821d0c3b2875111ca243401d8035007a270c42a814303e2106c03141e983d21ce439f89ab0e8e0ddc1b8800920b2414c12f859f006e052247ec12511f9416639c873f03d226ac1bb837120a6098a82ac73b0e721cfc55c85130a1624340458a9ca0a701c439c873f145225cc39e8ab70e8e228c15284b5024a1cec55c872f06e20da4055875b002e00543a182eb0f26294c17e832306be07d40f78855006e270a0f4c7390e7e28a44b990410e7a2adc3a388a3054a12d4092873b15721cbc1bb905300e241547f289c3060e02ac04f875b029e1d0c4f68793065a07a41af5055a0a604d432c80710e721cf439f8ab70e8e228c15284b5024a1cec55c80ab0eb200f43a0890d0a262e3e1848b8ea0a741041bb837102d2097a80bc73d0e72405a828c73d0e7611d4324867ca09f0d7c0568793209b1f5c3ad5049921a144c039905b11c928a61be8013145141060098b02a07f294c805c6d9155d305e09280af00c61e2e3ad87d70ea11d2e54e808b14111d1e014873f0e721cec55c872f0e964024038890d0246144c18488e50ed21d1c3f487050e761ce439f8ab90e7a2adc32d865d153a0224504474b80521cfc39c837d06e20da400b8013002a00648049029121a25cc5a68271058a026c55285330e9602ec52982eb050a2c0a3a5c73b0e721cfc55c83090a26048c397837106d203b43b187690e961d1c3b687e902221c0419186d305e2294a138c73b0e721cfc55c83090a26048c39785770ade0ca413880ed0ec61da43a587470eda1fa408887010a5e1b4c27e8aae84e30ca439c873d0e7e2adc14c873b15720c24289872f0aee15bc1b88369017a02ec5578a5309fa0bac369820f0e0209c43ef87ef0f15))) (q (q (ReplayFast.packedGroup 6 0x216400388a703ee0df42bb8371005214340b483c90c1615740388107122200ac03989c7027e28322aec05508421cec39c873d1576229c25a82a5024a1cbc057875f0f821f3c31b450d8052015439c873b0e7a2aec02285a514ea169c4d6800510b2108400388a7096a0a9409281f7158600fe01f873b0e720df42bb837706e201c40838269122201cc50640458e761ce439e8abb0d7e1b0c35f81f7162e0ed402287390e76143442c81270aba1f043b687cb0f9a1f643af873d15761cbc36089ad000e05f445384b5015e1b1c03886868edb0154397863a8d83056439f873d0b1e170a2aec7390e761afc58b83b5008a07dc39e8abb00aa1cbc3bd87cf0c72182c1e48175135a0a8c0b0450d8e761ce41be858106f601bc01c850d006e271a286c73b0e7e067c302449180ea143447e4045807e1cec39c873d157601541be85810afa15dc1bd855d0ab2108420c8859150201bc0028003008a010c01489ad114e271c48882a3060a23f403a849083ef015439d873903ee07e44d6800510b10f262c0856f06f60da41e446bf826e2c5a343c03f0e761ce439e8abb0afa15dc1bb837104d2122c506865f153d1246038848b153d0f2620681e50e761ce454d805513de184439c873f0c5a2c6a09ac7c10ea904460fc842100bd00fe01f85a30b2e196439d87390e7a2aec39f872f02220f2445382a5096a1b1c3ea87d70f9204d42d180550e761ce43978c0710b10f2601f85970f4104d600285c280c71cf403141118e7a00fc2cb80638e7e170201fc371007e15dc1be8063020e0054081406380c61ce439d873d157601542c0857d022216941dd8a7482231cec39c873d1576044425a82a511362442088c0630b0215f41dd803f0e721cec03183c90b2e1cf455d805514ea169408886490cfa114403f8b3a82231cec39c857d0aee120c09a8a9e80c71ce439d8911024600fc32c873d1576015439783810f0e1b0453a841d0b4a12c459d8c2f0d0e0eb41a4835505320a8c152879d0f461e7c51689ad114e1fbc3e087d700021db43ed875110b2026c04b86bf00c62aac4bb80df092204423c8c4d915691b0639c873b12221cec39c873d15761b04361c2a3054a26b400388a68d831e1c01f86590e761ce439e8abb00aa1cbc36088a7096a22942d389ad000a21640fc842111b21b0c4728a81071a2a7c03a8791166d2396091802d0889236602a842103f21cec39c873d157612d409187d50fb61f5c3e087510ebe018c057802d00ea2a041c68a9e914b1cec39c873d15761b0445384b51137048c32c872f0d8e1f6c3e0875f01591b063c381230b2e196439d87390e7a2aec02a872f0006001c42c89ad03f210842d38c2f0f22311436086450faa19f43eb838d0ea22a0401680628f231cec39c857d0ade1a243b2c49309462aaa1e4c73b0e72165c01f86590e7a2aec02a872f04560a7c44d868107020f24343c41d0b4a12c434343c994ea0e344c141359676304422b8c2e807f165c01f8a27106604d43248fa8826b22943ab8a270afa15bc1bb8369026a191452d41358e761ce401f813507921e4400a802900e215dc2b78a15003228a401c891109f225dc42c87651569229639d8739007e04d41e483cd0e7a2aec02a85810afa0eec53a85a518221edc1ebc45107150f2601f847f0f6d00fe01f8597144e04d42c08577114a11fc1fa85e90e761ce41be85770ade0dc41b48025003e0f2401182eb023a041452c86f107ae2442452c03f0b2e1cf439d873906fa15dc2b7837b06e20da4340867d04ba19240df8025004200740cb84f9020a04740a08af8914716442c6403f807e04d23b2c055084207e40938509017a03a43b287e30e9e017a419c59f1315205609183090fc3144c82188e48fa7048c82247918b0215dc1fa85d107251e1e2ce90508ed31fa43a5c7c10ed11d1e322858c8e8b192c2c647438b3a16320a0c141121623dc06088c6828305044b080bd149d1d062cb858c8d1f2ba45b480df16750f1e1e3868f05a20b4c5e6468f97e20b3460545c98e761ce408745338e761ce42bb856f09fa13e42e786530ddd0f5e39c8141078f2d4c5be82cf16ad0e4e39f873b0b2e1802193cfcf0c7507a602a873d0e72295c2d3898e828302fc05d897081330b4c0c7405b80b62054018883280b700b401788d880ab0dc40f4857706fa1ce439f805b121a041c04c81350e762ae47ca847f00aa2a7204cc37103d215dc1be87390e7e016c4868099020a1cec55c80cd205e294c55786d918a6043e2e786f081330dc40f4857706fa1ce439f805b121a041c39d8ab90e7a2adc32d865d0e95017639f873b0c09016e39d87390e7e2ae41848513024607a439e8ab70e5e0dec1bb837100ba1d043b287e100b6215c382870314121964134807101d602e404c89c3037e1b4c39d87390e7e2ae42bb856f004a065c0a040998e761ce439f8ab90a26048c02e87410eca0ddc02d872f0e7a2adc3f0885714120dc418487050cb209a403888e50cb62a7408781e90b020df41bd819f00562154037809907263e52087c14300b601743a087e10eca1cec39c873f1572144c09181e90e7a2adc397858106fa0dec1bb837113fa181442b81bf141209a403888e5005a215400e806e80b701743a087e10f4a1d9439d87390e7e2ae4184851303d21cf455b872f0b0215f42bb856f06fa) (ReplayFast.packedGroup 6 0x1cfc39d8fbf131d25fe2be856f09461cfc39e8c57188e25fc1628a87131e2a142d3814f133126861be89c313420df45138c5713ba270c2c08a3b0ade101c2be84a3003a294c4bf89df13fa0b140a782e51435289e2ee8a2693fb15bc2bb84f90afa128c6168c3d12fe27f45be49dd9476007458d49c38b0228ec2b784070e761ce42be837706d22efc5e28bb3178e0ff42ee8a2705260b1425186530dda229626483c4858b0b1439e873913b90df6012837c8fb31cf439c805515321694530437d8fb21b4c51d85810aee15bc203837d003a294c452802109f90df652d837d0fb2160451d856f080e270c4d0c6571341294e1fe8b1493871cf439c85810afa2ef45e28bb30e260ff402a8a990d7216945e18a610f0e0eea3ecca53004a28ec6028c4b0da61cf439c85770ade0dc41b48c25004213f41778b710fb20b4452789c31495294e51d8bbf163626961428a469343297c142819902ad0df601289a106fa1b4c1b8836914a624324d0ca3b134200946188a2318490df62e98a5d06fa269252fc2850451291e0e8815686fb15f42b784a306fa0a140ab80a703a2008481449a58afa15bc251837b06ee2ef45e2897d0e26291c4d286b903063e7c5e14a5d8afa15bc2518a3b1882312c4d08a470d7231243258740948f1b4c39e873b0e7215dc2b78aa715521b5c36a8a4715420b9427d46a9813e1aa405040af8e761ce40574a5b8da60dc41b48a5380420bba486c5770ade1b4c27b85811476101c45283fd003a2c52452c8a5007e2432520c73d0e72290251fc0550e7e1cec51f490d8e761ce44864a3f947e1b5c54a4a418ca20a243574a3b82c61ce439f85d90c5207545814a278e761ce432a8a26943b2f741d58bd0858b1cf439c8a1d1f420b1250ec68b0d222872516c73d0e7629c436a8a6c93231ae434b45a98e7e26442d485ab0b4e29722d4c73f0e7a2a4c2d48a5e945319fc245497b8e7e1cf44bd89e50b4e278a4cfc0551532169c4cf4a1b8e7e1cf439d873914762a145458a87151226642d386d7188d27764ee8a8a9343268462549df931e28b462649798e7a25e24c8c73f0e7a26424e3c99317d5261639e89df130925fe50d8c5692fb28a45e2497992fa271c4bf85a512f128b639d87390aee15bc5458a89141a1b5c27d82e5147528a62498bba9327124c5ed49838e7a260c4c94a2785ce1bba50dc493187926862498c3093071cf44d08aa313052856117813c9327268453385a7132526a639e873900aa2acc2d389a89223244401f873b058a244436b8a2494271cfc39d8055155a1b5c52447a18e7e1ce43d04a0d8e761ce45448a8b0daa2a0a504c73b0e7229ac53186d514d127f626c8a8293e31c4c37149ed89ba0f124bec73f0e7a25f24efc5a71465263e39f8739131e277a4f5c1a5031d277650d868d150d268639f89a093b30a1405349d5838206424d0c9a1154629924e3c5a70b5227624bec9eb12fa16ac4eb49a58e7a1ce402a8aa90b4e26924e1c68d043126c63ed873f0e7228fc3078a42935f09ac10c49ab892611024cec73b0e7227a44f3899b8daa0f124c8c99b133a16944c8461b8e26186a4d1c73f0e7a27944f185a513a9263e545860f1509262e0cf8600930716944d1497385760642488c73b058a284436a8a12807f1b6c36c803e921b229454886d7151d2396169819091b340cc30048a58e761ce451e8a430daa290244dc9b10c1a26ba42ac3cd078120de1d583868fb7184c30880548fb32dc426e8c4c8fab13741e147a193aa29843078a5c8f3f19ac33c858c8f3b081403747918a7e1cb230bc6170b4e1a523b6c0b701251d7e1408229066e027a3aec42b0a2e161231cc7370c711d56219806e8ea719ec28f870e8d871cec15986730d99041e09581068d830dfc11f81be8d7f1944227468f86121c0a343c59313b918be2cc83968a1b173431744ad824210442b384ad0229133e09182fb017e03aa0f6c4cf106e07b442a44cf83f207ac4f64445824e00b428880ee83ef048c182802b01dd02ae399850b0cc21c12031c64908f21132022c2a5096a159c26780aa807f011400e803f0026011201fc5770b0200fc03183f5003e0112057c64d0ddd018e02a87390e762a0420c873d15761cfc1bd83710c0a06fc2cd85ff0ba202bc42c8063000a05f40b48a750b4a2ef2031c03f0e761ce439e8abb00aa1cfc4d685c30b4e018a057c73b0e721cf455d80550e5e0df42bb8371024e07e403087550ea61f043e687cf0eba301c2d285a714ea26b40038fef114e283415284b5015e01c403981071221018e6108c1107aa2ba202ec3b50b8100fe01f83b5007e164c031403f808a1cec39c873d157601541be857706e2004c00d81051222048c22285a50b4e29d44d6800503ee001c42c88a708420a9425a80610ea61f343ae80af00ea01cc01f8a9f141a0e3409f805c888b1cec39c8577008a004c1b8837d00360414488801d06f614345748bdd0d1e1a1c23b809504962e4c0df84448d0f011400f8c2100362da439d87390aee15bc61784f90f2115762cc83988a1b300c022873b0e720dc41b4801b003a0bac5b48bdd059a2962222c1a5138d0f260df83f50c09011639d87390e7a2aec02a80450b4a169c53a89ad03ee001c00288a710b2049415284b50842111439c873b00aa1cf455d80450b4a29d42d389ad000a)) (q (ReplayFast.packedGroup 6 0xeac4d98b97070e1cfc39d83cd07aa18140dd8aea93671eb4162889b02620f240098b1a87931cfc39d85810aee0dec1b883c891370b143d6873f0e760dec1b889fd20f241c44eb859b003206fc30283cd13b60dc4162837b037e15f42c083bb0e7e1ce43d087d715c22e1c0d29073113626ca5c3c37b06ee0dc41b48b9307562e1a570c37b06ee0dc41b48ae907562b82839c7db0e7e1ce44de860f137d275e83c90710afa16044fe83bb0ba21eb439f873b0c0217fc1e683e913ae276c3d08153143125e64bc87db0b51276e60988371881275e1b882c506f641cc0df47a18e7e1ce43d087db13ae18344ed507382d241cc5de507d858a06345e8907b8fae0e1a83cc5d1058a1cfc39e873b06f60dc42c786010bfe170c1f4817d037d41de0d28138a0e705a48395075859e0862839d07307562eba839c387175d27f62cc89fca0e315bc2c087ad003e10323d6c73f0e721eb2837c6250e5941b615686cea0d707fc00a806ea0d301bc104800ea0cf04040828315012541962b9856b098612f480c50638a420c3c08250618a2a13f282fc01f0239417632a824b044d07860f081e303fa055282dc34102392c3e5868b0f0b09416632984f5089916be35c85ae953f070454f505598fa004c68850538b96406a828c26b02a9412627a8fa096cb0c4c0fd837e96c32d945b0837ea08b1ae42d950438c8e19ec379503f82fa16540a4503188aa19a2817c6b90cc940b625180a0a05711546eb4b038caa091458150298296407e1158214a02b02c40495011833e092c0a6416b82d6054a806d0050e35402e126822484a7094c50b5009879a0e6a7fac6f30dde0cfc3c84fe5855a1b327eac26b0d293f461668fa687af13241eb844c9f9f11cc2264fbf89ca13b42c24fb188de11327d4c47508953e86329844e9f3f17544514f9982e609ec0aa4f9587fa0f02625c1db189305d40a94c378baa1d0a0b7c1cd02de054a451c647114530c61da8ffc985f0a943cc4c07879a1a1a602c3fd0749300e3b9835e97ff404c3f847ab8f561ee25e2c45108792f0e2c9858c977702c40074b8f84d608a2531c6970d261cc41958a630e352de626c83c3087e0f345b8c45114c12da61358b5782b205525a6c22b16831ae43334b3f825a04a40504b3b956e1c8a59bc16902a92c0e16c822695f305a40a44ad589b20f0a55bc2dd156d1c8e32385d50dea1bcc391870906fd2b261298167142d2b0e1198214957316840a64ab785c60dfa555c4211fa12aa6372858c954f149c18e810682cb05940a94aa582d20512551c16902a52a861278a5c953f09ac0ab4a1d831e04f415d8a1c953b05640a94a9b83b6054a54bc22f04292a5622c843c9523055c547c1c103192a2e1358a8983222a1e0e08156950708c410a4a81850a055a53ac65514bd29be142903c94db04e40c681590382054a3a1c6470e8529ae1668a69842e063c115819f0299299e22a843c895b0cb42564a658162023a531c7bf0fe529862d0839a94bb1954174822694b7198410b4a538caa089a50fc22b027928761158226938f136422049938c6e18243dc48578d32110438884c90de91b0618986c09077048c8084045824a01123f0c1230fc11fbe399883a892312bc24847e382463f523ebc2c514391f3616289c68f870b144c9468f8e661a3a3e0c73510ad1ef639b8a1e8f771cf4815479b8e7a3fd2363c7350d8d1b1639a86c481db048c07640eb824603aa074c12301d103be09180ee8e331cc438c471b8e621c6a37fc7330dfd017e093805e8c771cdc31d40ad824a02b2380c7330e011c1639987048dfb1ccc37e47038e661c0a31bc7370c6d1e0e3cd87828ed71e6c3b547a38f821e8a3b9c7c10ee51eae3e687aa8f0b1f343c2477f8f9a1dfa3d9c7d70f651ebe3eb87ae8f1b1f5c3c647a58fc61e923dac7ef0f69159e3e185668f731ef42b3479d8f76159a3cbc7b90acd0d7e3cb835e8f2b1e541af41138242044a030c12700c1045609081148f231ce43c847538e761d4a3aac12f0f390c0e097875481570c0c0554111824e0442267c509099d291e39b8c06947704ac8174a27825240b2215c42b203d286e1578fe493131f6c4c441038256040a037c12f00dd0406095810081ff04ac07f410582560412321c73f0c8527f62e88fb08da31cf4368472d8e721cb2367c73d0d9d1b3639e86cc8d971cf4365411d82520472395c7390e551ca639c87288e4f1ce4393470f8e761c3a4ccc31920191e4e0b0835f0f261dde3eb87768f330d7c2b390150f311e3e3c7835e83cf0d7c3cd879883c307841b281e6858b2664162858f0eae0b124efc29113b91f2e21085670f7a1f343e58c0693bb05d40aa49c38b1e1d5a4d0cc290926307a486c4d707890b1639e8739058a24343278f98921b0b1439e873b0e7224342ee864d0dda1abc35684c9091a0a442208bba921b0b1439e8739121a162c357829113312436162873d0e7200744cc89dd05221abc0ab8589164e009439f873b1f7e24324ccc01d160525fe1488a4686fb191c3a042c5804a0df439d873913ba0b1400e8a53164e177432986ed09920f1458a42c58042277400e8a53058a30dc6148b790de313641e242c586fa160451d856f080e270c4ee89a1003a294c4bf87390bba1cec2bb84f90dda162437882bb0afa128c162826b1332124c10c8bfe9333) (ReplayFast.packedGroup 6 0x22742d389a70dae261a44ec73d0e761f3655886d714951f0e1c285a311362f5c5f587cd17ce22743e18be092e71cf439c8ab3007e295a3e1c6d30b0215f42bb856f0776101c3c383fd09ee128c3e18a0c913b165c81c83cd0e72173439f862707ee226c1e08bd68f9b226c02a873f0e7216042b787cd0e262f842e68627113a076c204489d86f60ddc1b8836917491f3635c837b06ee0dc41b486950b6609ac0ac815517491cbe1bd836902aa077a1e4c89b0e7e1cec2c0857707ea2e4c1e4460f8036078a1c2c2c5070a166444d86d300aa1cf439d87390aee15bc1b883690c1e1cbc5f586b914e229cc38986d7145a2f844bd84f70b9a2dd4176472f870a183c2cc889b00aa070439f873d0e761ce44808c290d7229c453987130dae30940c585cd1315183e44d86d30afa15dc2b7860f1202309c3c384f709462684504460f858a1b4c2be85770ade2f9c3c384f709461f34504438591360b1436985a300aa07041b88369113a183c4b98bd717a22f9c2cb898505da25ec1e38385033e1cbc0dd8adb07aa41f2397c89b0e5d261639e873b0c9625f6319867c92f71cfc39e873906f60ddc1b88369146628d4518868d130a283c0a78ba492e7226c02a81c1120230346139033070b1cfc39d86050f6e0f342288384920301540e0873f0e7606340c8819f007e3e8c302460f858a226c6148beb0c1e226c614873f0e72240244ec2c511361cfc39c889d18522fac307890187ee26547d7489d91360b14369805503821cf439d87390aee15bc1b883690d7229c453987130dae28b451984fd09ee0bb432b8191058a226c5f085cd0f421cba44dc9fd20f2174402a81c10e7e1cec44d889d13fa41e402a81c10e7e1cec4b98605079a0fa483d838715c224045c34973858a0dec1b8897a913b0b1439f873b06f60dc444e89730c0a25ee00c81be92e722744fe8b8920f20b145e8805503820f341f48ae31203069483e489d93fa41e42e8805503821cfc39d889b8b3617fc30083cd033e41f2448c6b90d2521365478bf0906b0f341c347db80aa1cfc39d87390c0a17fc0c985890ddd1f6681986048f7b25cc37747ad87aa0f023d1c73f0e760f141e187db03d91e862cd858c83db06340cf81ec8e5f00541e446358b961e5a319c4510711183e39f873b07820f141e6803f1f4a1812258c1530525107636b8fb68287027402c405580aa163c39f873d0b82226c0a183b50e7a1cfc2c785c3058a05f41e44143a082270c02ac89b058a1cfc39d837b06e226cc2cc80550286107430081bf15462eca20ec2c51366015444d814315ce1eb46128bd70b3216042b7840706e20da42e7841d0bd212c48398bb3030e06944d88b8b02ae0bb410d814c8963226c16280550b9e30b45eb8b15003623945ae441d91360b1402a8143083a054c5d9441d86e20dec39f873b0c0a06fc0b48bb28287226c02a8013162901563d6805502862c6a1edcb97075b0694536414380aa004c0a141ed879a18120a1c2c50f5a2efc0a9816902b22bac5f09077172d01561fe85810afa1eb42b7889b080e26cc2cc82c50e7e1cec1bd837100aa173c2ff860107e206fc2c686530c9a128c4c78aa312f9015620e85810f5a15bc44d8407075a0b1439e873900aa2f745f881ed0286267a0f6cbf10f42001400381430e7e1ce40f6898906e20da458380130c66006c19082f11361050e4c4873f06e20da430786d5147e1e8c5464055883a16043d6856f1136101c4c483ad0f4226cc39e873900aa054c5de8bc71336267a02ac1c3038a16043d6856f1136101c4c48381058a1ce400280070962266c02a884d0c66108401483f100c2050c3a7850f0f4a0f6a319c73d0e721cbc2bb837100aa2a64426889d024e108403082a5096a1d4409a904d06be3ed41848071020e2402258c73906f60dc44de8b27178e183c009816915e606fc5d081a5137d10764d985810f5a15bc44d8407075a1e84162873f0e7a1cec39c872f13d2278c4f389e5083a25ec3198635000a001c41a8891024e0a9425887bd0fb2273417e8325133b0d7c4bcc13500c11f664b98bf08f7b1cec4f3873913d20dc41b486d70daa27344f087a381b20bc2258c5810f5a15bc44d84070b320b1439f873b0b9e275c2ff86010e862f9c1f88fef139110762c087ad0ade226c20389b30b320b1420e43ad9366166444d85810f5a15bc20382c5074e0ff41d689a3083b2f744ce89d7188d0eb61fe89b3070216043d6856f1136101c16289890fb22ef40a983ad00aa27fc4bc43ad8e7a1ce420e860f0f7a2a643e784b10f460eb24bccc4706e20da402a8a3f0e260bb43ad8c448fb316043d6856f1136101c4c483fd074e26cc16289790fb2183c4ff899b137b1cfc1bd837117e22c9c5e3801302d22bcc0df8ba1034a26f24ffc73d0e7e2a4c2cc82c50e7615f42b785cf0bfe18043a1858d07e2194c3268fef094627fc542865d0d16313a4ebc73f0e76173c46c49b38b021eb42b7889b080e15f41dd89b30f42275c4edcc21075630324ebc9b30afa16041dd87ad0ade226c20387a113b6275c60883d5162e2b824ebc57d0b020eec3d6856f1136101c4d987a1058a25e450c89d7161d2c5e0098b0f8afa16041dd87ad0ade226c20389b30f4215dc58783ab162d2e4e2cd85fe93b73e544d949d782d2004c1e449b391361eb46098c251882)))) (q (q (q (ReplayFast.packedGroup 6 0x10fa299c48d152910763298fe6881319347f343db8fda1c6a1e4c8fb12ca02ec51b43c7936e234405d8928872722ac49880bf12490e3e0ac85b286f716cc5b4869686ef293405d890886e30a1404f436989b210fa162c0f1012907b636a896083d3124c21e41938d121c620a3c16901360552057c169001d017620a811280ab1c4c349403f858a226c0a3873b0e7200fc61685cf00ba1bbc08786530992307c02a844080bb0aec0f6405580aa051c44d89a080ab051c44d803f185a173c057857d0a6500fe44d814717ae01540e0873f0e761f6444d814717ae01540e0873f0e7616042bb837b06d2064c0f481ed0576063401f83f515ce16640d286011716162c2e6822903be053c0a4403f913601740a3803f07e2276a0f6c89b028e23645eb41e99136051c5eb805503822fe40d9c2cf0321064e0cf889b028e2f5c5478054828f01541bd8369058a051c2c3859b0b320f240c987bd1369064e02e803f074e226c02a85810ade0dec1bb840900a2064c0c1800c828f051c16281930f7a017401f83a7113606cc4ba839d07fa0eac5f08c130c5e0fc457581e90bd22be41ed41e980aa0dec16281930f7a00fc1d3873f0e760dc430081bf02d21cbc007809b130506ce0f6805d007e0e9c3eb88550c5d064e44d85810ade101c20485cd1389051e162805506f60da40ef87bd207204de1fb885480bb00fc1d38136807f1cfc39e81470b32017401f418b847204ea01fc1470b32015439f873b007e174c0ca8600807f00fc0c54163834a40d20a3c03f028e058c0c5cbdd113630840f6889b07ee1ef44ba4163828e01541bd83690b1e1d5c0ef9039079a0e1c3ab8bae828f226c39f873b0b0215dc2e981470b1e18042ff81b307e9051e01f8c11070e226c610873f0e760f341ea860503662ba201fc2c502c6226c0a383930afa00fc5eb80af113630b4167805503821cfc39e873b0e7226bc35785890c02067c0c5403f82c6051c1c985a9007e26bc2be80af03261cfc39e873b0e721abc35985890c9e1234300819f078e083c0f48a1b071e288c61a438f871e24045ed438f8e7a1cec26b841d14961974526403f8b52058c0a383930afa02bc10781930e7e1cf439d873920ae0e3c35785890c02067c1e3803f1222084420e8a1b03d1107639e873b0e72280c502841d140d0f1e4268054871f0e4c1078163028e15f405783c700aa0dec1b4826b071e053c00d81dc871f0e4c0b181470afa02bc0c9820f20ae0f1c2d4837b06e207a42e485ad002a06fc1c745c98b3640a22d6c20f0e7e1cf41bb837104c22e8411889fb1302169c4fc45a982c6051c1c9857d015e226c2bb856f1f3613da2bec20f0e7a1ce41b8836905760bb432689af0d5d0e4e0b1837106d20e4c2998a4105d914ce520837b06ee0dc41b487b7174d0e4e0a38163113601541bd837706e20da405783930a66077c3ad8bf912022e9a299c7bd113601542c0856f00ae10221c9cc0b0eb62f1a0a3c1630326226c02a873d0e720dec1b883690b0e162c2e685cf0d5e078c0ef826b029e1d6c176814703d2006c299414780aa07041bd837706e20da45f88c0b18a6063410a819f045608c40a38b9e8327168c44d80550e7a1cec39c85810afa15bc1bd837106d2165c32290170d5a19f422881890b9a173c0ef814f0eb60bb40c981e9185a29fc61e87870776101c81d85a8832715dc2b7844309ed0626322874082c7226c02a873d0e761ce42bb856f0b5a10e40b185cf0f6e06242cb864707261bbc376867f0576064c27c822b05d2085c5e64189858a06242d681630f6e2f9c2e780550e7e1cec1bd83690b9217fc1e683c107860fdc26c87bd0c1e2d4a2e4c59917a20e1622a838882c717243de83f7070a06240f68bf102c62f1a0f6c05503821cfc39d81ed07811e8e14281548b930e142e482c517e117261c285ad031201541bd8369030a078c62687a309b2006c5be45ad870a1cf439d85c9187a16b462985970f0e19244be8c1a8b5b0e142e48c57031201540e0873f0e761ae41628bf1031a16cc2d6819f02b218141e683c107ee1ef4626872f0c1a3f523dec73f0e7226522e4c5c90f6e0b145ed47b78b9e01540e0873b0e72275c2c487bc8b93062439c873b0b9e194c37782bb00aa07042e481910b9e194c39c873b06e20da4376858d0b320f2439f837b06ee2e943db8be10c4e27147e447b780aa0dec1b4860b1369172639c873b0b9e1bb42648fa30fb5062644d85c9181a0e1461685cf00aa070439f873b0e721edc60f86530dde0aec1c383cd0c0a1f6c0cf81888f6f226c60685cf11361cfc39d838707120f3422a85ff0b2e309a2e4c89b070a30b439c873b0b9e1edc37786530b92132460f89a108811ede44d85cf0e7e1cec2cc8601033e01540e082bb032606260c48bd6870b0e143e1897b0f6e0aec46cc9d500a922762e6858c8f6f166444d805503821cfc39d87b7120230a435c889d0e2630942e688d88f6f226c02a81c11202309c819873f0e7618141c687b6913b22742bb889b0da615bc4b984f70e7a1ce452b82cf12022fe434a8657171d227644d889c92f725ec1c2489d920230a20f4c89d03d125ee2be85810b460eea3e1c2c50f8507a60f4803f13510e3e44d873f0e7616042bb86050c020e3c1fa489d8e7e1cf439d889d007e1b545288a550b4e263244ec73b1426) (ReplayFast.packedGroup 6 0x36c5bd812f10962114387866b049a04f45a3484b825204ac06d8b7b025e0dbc2bc812d1026201c4208853059e1b5c5aa88510e1e192c1138753049e2f1c427466b833e04a409580db16f60dd4097836f0af20de41b388450e1e19ac5a381a5159a01241f48b5b09ae2d8432480631652212c5aa825f059e08bc41c484b844e1d4c226466b86de15e4094812b01b62dec09788450e1e067c42c8acd0cd620f4018805b0db6203a41ec83d0db6212a335c1290256036c4198b29025e21141ba836f06f20d9c2f28ab716b60f8c5ac87a10cd6192c3248b5516c20b3c22b883e956f04a409580db06ea0dbc1bc836709ae2adc5b0485986de15e43878597025204ac06d8b7b06ea04bc1bc8367009229041f487530cda2d6c26b844d16c1211642286d90daa211a422c8450db62162270c5070db213825ebc01d15ed2f4626b8b60979b074c0a9497189ae0f0a0f6c1ed0db21b5c4b841ed83da25625e3c07516512efe0248acc97431d843a48ba0977b15c42c1840695df159c3a480609213242421081f90f320d7c0718aef1f6924260fc8908974f07e425a82a506122e9c484c10b06be04d45778908974f144c21084b50ace1d2408880df00890ca6094895902560cc419481410d4228425d2caef026a12cc5d24af38afe04a4150829d123e252433b879a8feb15fc1ba81290fea1fac38c86890d9a19643388ba68d3f15fc2b8837506ce1a7c3678af30d992ece094812b063e0c944a687178d42050231cc129025602ec3508141025e20ac21082fb0afe0dd408f86c30d9e3f945be896f021e168c32c8c550e021f9c3f486090f7e1c5c31c46a18afe15c41ba83670d421b3c5798fe4975f17743794ba78e0225ba5d2c41f17433ed406f805e973f194435fc2290d561afa3d9c677120500462dc8010892b1e743d98494972f04a409580c1017e1b644624b93825e04a440f81f912b52e3e094812b12ba02f44794581825204ac2c04b8b825e04a440f8421082e256c30e8952971304a4095812d10ca02f443e49098222037c7da4907825e047c095812d11de2424483881310de241416182cb0e660a945c3c1f90842079c3e8863692db241c05d896c96fb02ec289896e96cb04a4095812d110e02ec4374b5d852e0456601811496a704a409586db0dae0dda59dc12902561b542c0c58112bd102e2b88583003a00942054b2789262a5258dc399074e301216bc2d7044d2c5e16a8226962b048c0938121101a000c45a4b0f83a2054a583c51b02092bce3948f9f0e59011e02389c495d70acc33b86d095d30a444d94ae78eaa10a421a862c95c70c6c0fd81be95c319342e786f495b7173c32387070de525ce0dd859b14820fc430189730c0d2ade32487a09533168423b839a8103020405f821693170ccc0a6898b142d2a4e097812d00152a3e24680a0951b04a40968291013d1d8e1178216882b03ac08984150ec52a161a3834911f929fe325822494e704bc0968159002129c6135809e80a310a40284a6d855e0a9c0aa4a418376053251fc24b204928d628d81069467002400784330ea928c6053809f097a128c32b8a2d844a0c2c1144a1b854e28662cd814a9427003c00484b908660dfa31cc1f9084218e23c5c2a5096a02b43c58060941f12e425143378cae284c1148337023a12745074a138cae0cf404e811d141f15042274a0d89b610fa2e0c6770b8128262c58a0582ae05541128229066a07f4157824905e9280e0dc81b505e927fe19f85450d561cb24fec3170ea51dd62e5877493f70a2c0ab416b82d216540b5814b15f2055419d82a7007d27e62d0814a93d3278c057c009060602ba4f3c3450a9a04724f2caa5054e2cda4f1c2ab02a927866b583fd1ac901460ff805100dd276e1a189a293af0cfc394498f8a76263a4e9c3d5070d27460d7859b0c0d27362a3905a9397135c21f49c9815201ea4e2c525020d270e2908106937f05ec0a549bd8a8e04724dbc4310c8526d60b489a89367076c0ab49b18a3a0dfa4d4c1490626052a4d3c6af0d6a12ec36849a38a9241ba4d0c2b5013d267e0b8815093370eac1c4499589e63e824c7c4b90d251d062e9858c8d3b0ab483686d10d3a1d024c6c51707e9262e154898984060c3417a498589ba1b8a4c1c46107112606097812d13010dc6094812d06e126060b4800892fb04ac096808e92f704bc096800892eb195c2254973862e17c43a98a608c43180430183170a461c3a213c4270c420804321492583a6055a488c59908ee0e6c1cc844b089a0ecc29d869292031c7c35648d98caa0892468c2ad1fca1b4434e873a91371a8c7f2485589761b3a426c49f0c9e112a3cdc2b70f351f6e28985cb1fa6403c38180ed05a6069a0f9c1f30c6d1f662a2833f0d561ca23ebc64b0492088a3e1c5b70b191ef62f785e30b1903e607c808c8f6f272c7da47878a8e289a3aec4c70da11d6e279865308991d5e1f883968e7f18f4315473d8c7a180a39dc5cf1fc505ce0b9873984fa055201fc03f16c91cbe01f8b3a8e4700fc39146c1807e3efa359c03f156d1a4e01f875c8c1f00fc3604585807e409a1bfc03f0b090bd601f837e85e70b3c1698dae84cf0bcc1b082f484cb099c1b582648b93124c1d245ad845604ea2d4c451087d0dde1bb896e8b0302f447a457d93a2274c36a89ce8aef0b3c10b456f88b2)) (q (ReplayFast.packedGroup 6 0x1c447d0848d1fc622445b34405951e10f21bdc6b906f50fa611882c9834a04f2160c57f0ae204a4096902c8227173c2fb8aa881db024459440e98de6043c32689a2814b163c2e7863d1fc609cc37285fe80b704a409580db00b62f5c5a8405d8c9e127c227405b8ae20d9c07685cd00ba044c02d405d825204ac06d805d014a03b45bd857f0ae20dd41b7857906ce1c3c5b980e916ee1ca4366827316ce1ae43e68ab284e7173416040e981da1a24094812b01b62dcc1b785790e1e02945bd805d0b9a182c55f857f06ea0b241f480e90c5207ac31e86d104e604a408f812d12b222545268a4f14960cc429c86fb0e3a0a9480243e9825204ac06d87110ee22d5416786e2859304a409580db139e09ce167827316a902961b7857905921c3c05242c981da17342b8836707d2044e0c48728814b04a409580db16f603b42e6857106ce04b408980e90e521dc45aa82cf059202943d042c996aa2dcc1ba812f06de2d1c13082311071044e076805d025204ac06d8b7b0ae20dd4097836f06f20d9c089872915ee016420282c916b6193c5e842c9825204ac06d85cd06ea04bc1b7837906ce01642028b5b09ae2d8435f8b55059e1062089c60b0afa04a409580db16e6173455f857f06ea17a408986d1058318f4314411383d604a408f812d0d7a0b2416086d9114e25dc55d852f0bf6044a35ec1eb0252047c09689611132296452b852f065a044c37d85fb854a300a2bec1290256036c5b9857f06ea1c4436d852d0daa15f44af832f02261dcc3f9871d0d121b342fd40ed80ba04a409580db0ae204bc09480ec8bd315f436c89ee81db160c57b8059003e101a02ec1290256036c5bd836f0af203b4074805b0e1e17a44ea86bd0db61d945b6871300b91d961b7857901da016c38789d5025204ac06d8b7b01d217a435e86db0dae15fc1ba85cd0eca2ac436686d10ca23f8a3b2c60b06de15e4076805b0e1e2754094812b01b62dec07485e90d7a1b6c09686d7113e0b041648abf023e0a943b28b8715591d96094836f0af203b402d870f13aa04ac06d8b7b01d217a435e86db16e618f45b386b900bb01745bb46bd85820b24094812b01b62dcc0c2857f06ea047c096877116ee1b343b286d90df207b44508ab30d7212d41528b670d7a182c31e8aaf03f22aaa35ec1c1157e047c5b6861b0a6e105c35e4765825204ac06d8b770afe15c41ba836f06f20d9c09688a715761ae4152878d0cae1d945b0478d96ce0de41b3878d0ede077a3c6cabf023e08a40a789ad03ea1e4a139c27316951dc632881290256036c3e982288edf17347f145fb825204ac06d8b6d157e047c0968a4d11ea225c52a85090d7212d45b384150c7a29422f4c1290256036c5bd81290256036c5aa82cf13a903b60e081290256036c5bd81850ae20de41b3872901da077413981b316a9029635286a7014910665b98b550f423eac5a342738ca220f2076c1290256036c2b883670e56076c5a5405d8d120614094812b01b62dec1b7857906f20d9c096871101d2016c387805d05920b3c36b8b55113e25bc29c81130ee21dcc3c687f30e3a182c0ef8287144a0a5c139405d825204ac06d8b7306ea0dbc096895911de225452683310a72144c37d81130ede3f4c07580ed00e201cc015802d13ea26e451b82630bd217ec7e5405b81d204a409580db16f619641f4805b0c9619145aa8b77059e25645278419066214e43898a4908421da402e87c48ed307e431b4419825623bc20c89b90be617d45268a370a260c240168768883304ac477812901b61064182802b0be2293428987698e0a1da4076405b87d2165c07481290256036c02d882f0b1a17842f184191371016e1f4859701d204a409580db16f622740c282c1025204ac06d82cf16aa016c2cb858306f22db4389883f16ee190c36486af0fa70a1c5a5405b8b2e1964094812b01b62afc1b78379025a2284485858d00b62ad428987d30e0a01cc3f48a070e9609340768029005606fc4e0405b825204ac06d812f0bca179c53d804900b62b3241fc82f0dae1634094812b01b62db4094812b01b617445ad812f07860f141e6860d155a24142f3802d177d20f61438228905f04a409580db149e29242c685d10b9a2d6c5b6860d07890fa6094812b01b60fa45a5441583f210844c943e9825204ac06d83e916aa2dec20a8a5e8eff17442c64753896a30ba336c7130d310fa6094812b01b62dec1f4866b859e063a1f4c1290256036c5bd82cf01d20dd41b7837906ce067c0f884190cd62b341f48b5b0996135c5b08063165219b418280ed0ece1dfc3b181a88cdb04a409580db1652083c5bd837506de23dc36a88f510b22d1c12f822f11b919ae094812b01b6106420a8597005623dc36a88f50bca163220cc19f025e04ac0248acd005e00ac4744415825204ac06d864b16aa0b3c094812d14e20862074c1290256036c5bd812f06de15e442588450e1e03a4336864b082a2d52074c1290256036c5bd884b01d210541138b54882b04bc094812b025a0b3c40f87ff101e211c41c852f0a120cc40398301082903a61b78579025204ac06d8b7b025e212c422870f0cd6061455f811f06f204b43a9884f16aa0b3c40f882f0ffe203c41f852f0bfa17cc28484af00ea20f44218b29083209743cb81bf1fa600a4074484f84560dbc2bc81290256) (ReplayFast.packedGroup 6 0x396097812900b601d405d882b05f604ac20d842107921c742f885f506ee0e4c01587da80eb016c0978129023e04ac2c18379025a256444a884101ca042c03a811108321cd425a80ef0b2e2b6c3cb81410662242452481a90b46190c3058329147a109c4e781eb0f2a1e140e34329823e016c0948959025e210409688950222106439a84b500ea039409580ef0b2e2b6c3cb81410662242452485390216105c07381f1137217cc1bb85130f7e1fa438240e78f2a1e641fc80e700bd03be096889502221064097884101de29240fc84210f1503be094895900b615c4095858306f20d9c0778331065a05044e7861f0c860c06395872d03ef193439d40ef825a22540888419096a1cd403a810b01ca04bc420811f0256160c1bc81a90b46190c07781e706021fac4dc802b15da01242f883770a261c12077c12d112a044420c84b50e6a042c072812f108204a44ac805b023e04ac0f881eb1372273c07785f50c3e0ddc51b81410a261c1420d85390c6906a639a87ef0d8e29343ee85f303ce07c44dc411180ea042c072812f108204b402d857f06ea047c1948111158a1b442d1832714921eec008411180b60ca403a810b01ca04bc420812d112a04a44ac811f0256165c56d879702821cc40888a4903f224240f38557095e1fac52287050ce22932088c5970df501d608580e5025e210409688950252256402d811f02560d6414b82a5053a03b420c89f50d42050429c81110ce619dc1bb8a450a2612bc03a87050fc21fa4015802d0f7e26e41e484210bea2922088c12d112a0a9420c829701da0a844c383550afe0dd41b785790f762344524870f02220dda085c12d112a15fc1b785790cb2042c526870f03520a5c15280ed11a210620d4c36f0af219640858a4d0e1e173c09688950afe06a40388075148a122c24285991f8d06a60978841069e26e40f880e5025a225402d811f0352157c2ab84b503ee10643a5832906bd06a60978841069e26e401581f1025a22540d48559182d06a60978841025a22541a789b90f6e07da085c12f10820d3c4dc802b03e204b444a85130a22106425a82a5021601c454287e28217144420c865b148a19744fa812d112a0a94085812f10820d3c4dc802b03e21964072805b0afe0dd41b7857904d2122c098838d035228bc5d287808a2319640978841069e26e40f8811114921ccc072812d112a016c2bf8375023e1b4419487bb0b72261c51782a1174a0d7a085c659025e21041a789b903e20444524857f06ea28dc08584190da21eec2dc8a73130d042e097884108360d3c4dc802b03e21964072812d112a04a44ac805b0afe0dd41b785790cba196c25a82a513ea2914085807104d2122c0988381200d042e28987330fc6042c41d434f8cb203940978841025a22542bf837506de03bc1bb851306020d540fa81f9130e29243dd85f5083228dc32e84b5005a27d409f826900e223f2180c0ef06ee04bc4208111149217d451b841b005a0c041fc805e860304bc42080ef06ee044452485f5146e00b42f185ef01ca04b444a857f06ea0dbc2bc8767088a09c4038807513ea098c5228b7509090446289873301ca04bc420812d112a04a44ac805b0afe0dd408f812b174e108420c86d10652168c52387cf0fa2182409a81e70d7e0a5c4c380ed0f361a845178141096614e43dc40ef81ca04bc420812d112a0dbc2bc85f30bce17f438785f9149228dc016851102221d9c0778071060201cc4fa430186ea0dbc7ee8262822304bc42083f90221039602d834f06a20c14072830101c20c244dc89f5149a17cc524812f1082108409688950afe017c60b8135095e12d43e78a45083218ec2d18aea8f8b1c1420d8634864f07e421083268f4b04ac097881311de016c0f881f911aa17cc38e47978ae20d9c39587290c8a22723c6c5f116751dce20d802d0f2e1e941ec4091825204ac02d8adb0ee218a405e85091712196409686710ce602444aa8941095e01d414e87728c53016c3b88b8915b61964094812b025a17a40a086290ce219cc04888ed11ba140c257829d00ee1dce5a184db08ca1ec43b08fb48c5304a409588b3066214bc097880f0afe0dd409685811676141c37e87df0fce1fb430487190d121b3c2d18a470c5223c23b8cadb0cb2016c2bf8375025e04a4095812d017e030440685e902821b6c29683250ee2231417e86ff0fbe1f9c3f686090e321a2436785a3148e18a44604771825204b4095885b0ce219cc04888bb115e01dc5a14765825204ac02d8adb0bd2050445f832316ca196408f82c316a60b4433886731206237c14e80772036400411d471d825204ac48280bb12d51bee2fd86bc8d7f0a8402f80e503cd1af62bf83750d9e04bc09686298b7600422fdc58306f21914364889d0c8517a62b883670e561ca42bec5cd0311106602d841914950dde02d812902560dda240c57f06ea0dbc2bc807100ea01cc131848513e507961bc8367033a00740f24419825204ac4b640ed80b604a40958a11129602f4470405b825204ac06d805b0b9e106432686f30dee2b6c2be836706de0dd41bc8b610c9a2dcc2e787a1168e12045aa8261046203b433444818c9a173c2bf837506de15e4529826912fa16342cc848081db04ac096845108b203b22bec49f1f411066094812b01b6016c2e78adb16e62ddc16086530dea))) (q (q (ReplayFast.packedGroup 6 0x142405f881f10fa25744bd80910f361b443dd894f0b4603944ad8b9309661cdc52387cf174a1efc14b852d0e2e03b2048c97b00ea016c00880bd025202fc4ae85090256160c1bc86590b2e2b6c3cb8091028216042968b3b06121c143ef87ed01ce0d2c5c9871b0b76182c32140e78cb2004402d8075017e02f4094895d0122160418485090e0a1f9c30487df0fda04ac2cb8adb0f2e050459d852d12f604bc40f857f06ea039c1a487190d121b3c2d185bb01ca18ec4ad40e78cb2004402d8075017e02f4094895d0122160418485090e0a1fac3f4812b0b2e2b6c3cb81410e6225ec08f81e701ce0cac07640e78e62165c094812d10fa04bc40f857f06ea047c1bc8367174a079c4a7832f0b7e24dc367814f0c8a22740ef85d30d390396210841f12b616e44a7401180ea016c2bf8375025e04ac07386290da2039408a880f0022108420f88f10b72239a008c12f0256203c46481f500c204bc095880f119207d41ba857f0da2168c09681350f9e18ec00888f0822b0dd42bf80750c521b442d1805b025e04a4095812d018222a408a801111810456094812b00b601d4060812f101a07d408a40e580b601d407383750afe18a436885a301ca06a4097812b101e064c47841a986ea15fc03a86290da2168c02d812f025204ac060880d1182064e0fc81158842291c4bc87ce81cf04a40958b8f0182230a072c0750afe0dd409580e511e618a43dd40e580ea016c2bf8375025204ac06088c30ee21eea03ac05b0afe0dd4097812b00ea23bc40980e703e207d40fc88d511961c742f780e508321eec2dd85fb0d9d039603a80e702560d54096886f096a02b403a80e70f4a0ddc095812f102607c446a805b11de07e438e85f511f6143c20d835106ba04a445f811f0eb241342e5879d0e0614dc07288fe822312d4152904e81df0de41b386250816078a073c111025601d4477805b025222fc191812d10de047c1b7857901ce1b4c161870f0b2e1e5c0a087310a721d9408a40e7822203bc095807511de04a445f8323025e204c2bf8375023e018409a80e70352106436681930d862b6c46f8ac705ee0d7a0d4c12b025e01d440980ef025a1e2c43740e7825604bc03a881301de018409a812d10de039c3c5841881cf0444095807511de04a445f8323023e064c0d4835f05f20bdc46a88df0bce17e4073869b0b1906a6095807511de016c09487370e622b1c38e81410b9e1b942f5858c832704b4095807510de0a5c14e88e311be1a84073411181de04ac03a88ef00b604a445f8323025e204c088854f035207540a080610e9a07b43f6819283db04440d4812b00ea23bc1bb82fd0e6604a445f8323025a21bc2bf8375023e1d3c09a85cb06be1bfc15286590d9a106208ac419054a04520eac12b00ea0ddc08881290a9e23bc17e873301de22fc191812d10de04bc409811f16ba238c3508419054a26720d4c377025204ac03a812f11de016c2b883670da60b4c36b86f901ca050439587290b9a062458f8be503aa0162088c12b00ea23bc1bb82fd0e6603bc09488bf064604b4437805b023e044436b814101ca23fc29b8b5d0ea6238c350841881cb1b4c2b88367025204ac02d837700ea23bc36b81410e521cac305857f06ea03943118189120e1b4434d8fe2822304ac03a88ef05fa1ccc0778129117e0c8c096886f00b615fc1ba811f0e061f7c3f487eb0fda079c14b82a5053a238c20c88df0d42050429c87190f7e1a2425787b30d9903be095807511de04a445f8323025a21bc097881300b615fc08f85630ab2106c210841707921c7447f85f50bc217c41bb88d701ca1c0c3f581e705420a5c15288cb11c610642dd869c81cb016c2b8812902560d9c36986d70177050430e872a80eb016c094807516ca02ec077811101ca0d241658bb3083212d40d4837716fa1a3c0e3c7e5209a02b20d4c05b00ea02ec077811101ca2ecc20c812902560c940a08321127e0c7c4a682c7025e20ac17d81a90e3a10840f683930bfa17e44b2802d0652071c3e74329825e04a441584210ae20de41b3863b0ed2169c305891f04e31cac396814f0812077a0f6c4210056069c3c081c7826a017a0d4c129025e20ac2b8812b06ce17c42f5861f0be62594024872b0e5a00b42048ad8822304bc094805b00ea02ec415812b0e6e1ccc38e896f0be217cc4b28049005a2af2077c12f0252016c03a80bb105615c4095836703e207ac0fc8393127e1c742f185f301de187c395872d0217193437940ef825e04a402d8075017620ac0fc871d025607c41c985f512ca00b42f98b7d06ee17bc2f182fb16ca0dd41b7810f03da1a3c57887e9002e06ec3a58bef088a09c4166858d00e22524604864b04d10396094805b00ea02ec17d8b65023e04ac1b7857901ca15442ab84a9095e12d4259896912ce10644b1869f15e605040f387f50da62d4c338870e81cb04a402d807501762d9409580e5052e0a9414e894d08322524350814101ce0ddc5be8b530d1e1fa43ef87ed01de14c44b486a30d7a18e438e40ef825e04a402d8075017620ac08f87bf08421c6438e86890d79039e2bf836f0af21b0c3398ae10e1d039608f807505f6406c07281e70fd61e5430483f9025e04a402d80bb105615c4095836701ce017c2a7802b005a0e4c1e485fd0bea0ddc38e87030ed21b4c0f6860b0e55) (ReplayFast.packedGroup 6 0x1794089879f0e1d0296095812f025220341bc836701ca18dc454860b029e07940ef4073825204ac02d80610282004403a8045017e04b4060885b096a04bc40687350ae20d9c03987d1014a0e4c17c81f1015a15642838505118a22dc2f888c10c6e182c089872a815b1fac094811f0256159c381805f11890296095812f0252203408f80a50ace106c21088b70bea2302052c12902560292039c01100b601d402280bf025204b409580c110b60a94097880d0e6a047c048839300e602962838505118a17f445b407380b604ac0948075008a030408f80110e6a02fc097880d025a216c1528091072601840a084b50ae20d9c03988c50bce17cc2fc88c1082a182c554872a81230be40f881e680e7004402d8075008a02fc094812d0256030442d82a5096a04bc4068735023e0bf438181e70fd207e40f887bf11820e4c20d85f5116d0186008805b00ea011405f8129025a04ac060885b054a12d4097880d0e6a047c36d852d064a0184462850705fa1c0c3f487eb0f7e079c20d842103e222dc46085f507250186022832500ea004402d80bf025204b409580c110b60a94097880d0e6a15fc08f858300c2141428188b7117617c42fe88c107260be419385a30b4a22d41c683ba80c3016c03a8045017e030402f852d002204a4096812b10b60a9425a8735023e159c3b08129025a04ac056885a80bf04ac0978129101a106c21088b70be22302022c075025204ac02d80450b2e2b6c02f80bd0f2e0504296812f103e142432c8011171212d439a811f00c20f3420d802d0ee61efc26e84d90fd22bc461d86fd009219242c085e70b19018603a805b00be02f4094812b008a165c56d8797028214b4097881f0a1200445c482a5096a1cd44a880610bea17841c98305005623f4039894109221634337895480c304a4097881f023e256c5c980e680bf04a4095805b008a165c56d8797028201d4459852f025e203c32c801117120a9425a8735023e017c03088f101220d440f888cf0bea17cc47487c50b010246095811f025e203c09488b30a5e0184478833115de106c048878d11d101860fc842115dd017e094812b1166016c022859715b61e5c0a0833100ea04bc4078b8900221cd408f85070a0a140c077858111d223b447885fd0cf607e446788dd05fe0442022c05b00ea029402280bd02561414474850311da017c4788011171204bc095880f084207e415284b50afe15e40308751026a41343e78fb5148e01c42d2848b071a239a052c12f025601d402d8045017a203c02f88f1084207e42978011171212d439a811f15dd017e097812b00ea016c02280bd101e14bc0088b89054a12d439a85710252047c1b380ef0176232405285670f7e1d243b087e9022a233c0f8805f11d217c4076858111ae1b4c36a879902820cb4395861f11b50456077812b17120a9425a837506de17cc2c087c111ba04fc13480711f69017e097812b101e07c4017805e81db03bc09585f50be2235c3818580814b01d402d8045017a04ac05d88c9025e203c0088b89054a1cd4094841b082e107c47488eb11ce17d42de88cf014a07c40a08331022a024205dc05b00ea02f4077812f0256203c297801117120a9425a87350ae204a408f836701da106c20b88e911d617c42c081930da61b5405d4193817a04ac097880f023e2e2429780ef01da106c47485f10b0217d446b81c70e0503be09585070a0a16042f888e881db07d45774091825e04ac407811f0ab2106c47485f50be2235c2c081e70fd61c0a022c01100b601d45c482a5096a15fc0978129025615e440f88b30a1202440a08045022a106c210895112b617d42f88393021e0c140158af1092223f41f8889312a902460948091122e04bc40f801100ea016c2b8836701da106c2108b8b12a2256c396872b0bc217c408540ed971204a4097881f03ea04ac4598509054a12d439a811f06de15e45d087eb0fa2159c26a852b0d1e254c2c0870f0dca03944ad873b014903962d38a46812304a4097881f00b604ac2c1837901222e4c0f881eb072624dc2fa895108360114077861f0c85024603a8129025622cc284812f103e004402d8b89054a12d439a811f0122050429680e5129e03b408a80450836108420b895112b6254c2fa85f1084e0e4c2c08937060a1c0c1979052808b016c03a81290256050408a852d116614240088b89096a1cd408f836f0af21efc3f4868f0b021c3c2e786f50caa194c2408044822b0dbc2bc86d30e1e2cea076c129025e207c08f85a30b7a0452072c41f01c9024603a8129025622cc284812f103e004402d8b89054a12d439a811f012203b42d180ef022b1f2c4ad40ef8ae20d9c31e830081db04a409588b3025e207c08f858306f203b44ad864317160392076c11f01cf1084072cba10acd0246094805b00ea2e24008857106ea0de41b385530a5614a44a98957012202944ad80e50e5a1cac5de86a50d56173c3d08183003e03bc0ab40e5825204ac459812f103e0a9425a860b0ed22e843e840a58b060de430e8642812304a429489570aa615c41b385a3012218ec4ad863d0e5a1cac352873a8123168c094852b12a6135409588b30a122e2415284b50ae20dbc2bc83670f8e1f242e590130d1e1b142c086890e1e044c4d180a50e59004603a805b0afe0dd40978129023e04ac0968011017a)) (q (ReplayFast.packedGroup 6 0x1914364867c8c73085c31c86e08e0b05f403046ff945610f237ec5cd0c0d1bee1fe86f08df31c1c2ff46dd8e261b72375c5450e4d1b9612681408db718f42e246d588a23eb2366c46116811b0e20b8e8e868b0d1439646bf8ba6062235ec2cf0d072a2c83a44d582ea1352289c22b0a261a0a150c3670af20dbc17782a08d4b136478646a384660a72350c62102991a7e16989f088bf260422f469d8d921ab234dc6551fad117e4da8aa302d22be40aa814b03f60cec22f468f94da00fa33bc3390e5919ce342867d0566215231cc6f70c7119c61d388348cdf0b341688e988c77176c7e3463984561a1231bc27b06bd0fb603582f485f70fb417d463584721892314c01318e918962308fac8c47165c79546098b2e163c6cc45fd8ed61ec22ddc22f0b7517ee1ea838a86ef07240e783768be709ac80f45eb8b3217aa2f8c2ad0da117be2cc859b1d5516ee2dd82148bd7165c72345118b3214422f4c59b0b2e3af22f3c45707111796091812500f5178e1cf83868bc30e8c4e345cb8b1e165c7c645c187563cf22ddcb690a5d155e2cd85568b73165c2c78cee8b4f0e9c00745818a4a04022b1c1a51521157e1488a908ab30024181800e8aaf166464a4553845e31ea2a8c58f1959153e118822f1bc114e622a899a8a63074c052452f845e04ea289c6b70b6514462cb858f1f11142679c8e4b059a3d82032c0650011141e0b48a9a8a030a4459b44ff82f609440a244fb859a063a26ac9af02a912d62cc8eae895f002c1d3838689230a440aa448b85a23eaa03fc23908b201fa241c3b30729103e230838a87f707fc17a43f3896e120a17dc3f306fd0a5e0588a39139a027a07dc29701f6103c22882fb14da0fec058848784c20c54047441b85661b42207c017002a163c17d840f002e00541fd841a88bf29b417a445b896e122a20fc4d9138e0e8c1e2440f883e0fee2c48285015a08a2180c15902750bee2c480c104c903ee18082fb00321624228844b089a14ec264848d15fa2bfc6a58d4308c2116c22f8cfb0b1e351c07d86d3109a125c6a686c10d72103c1e283fb07fa298a07dc01509fa02c407d808e88430cec085430185f6351422a8d4a852f0c042108451202a162414b84af002a030400b849106aa121c1a48d5c895f163c2308d07075611442c4827108961234426837b095d12ce14681d902ad12be6d184611a1512a62c485870d561bd437683111fbd124667b84611a41122619982f4890f35b42308cfe852f34dc2308cf884e309c414b43f986660fe2240c30f020511160e08a9d02751086180858914ee005400b858f0836107e1c483ab1b3235646b482a51a39106e6958d290833343c20bc2cd082b2a2c10c440b802a0472204c27b134205521fcc33502ad0dde1bb82f4879315a42b5848a872715d42bd848a871b1c7c376437784fa0d7e0b881548687112c1a1844e86bb11cc07d809486b304b4095808c86ab0d54684822f1ad90d0e28a848a837b0d0c39541b7837a06dc17a4355846208e467f435184620d1a1a7c17517990d2e09d83890b56199a1a4c2cd042d0d1e09d815920a20852198cb5702750cbe18f8792865b0a1c11243298b120a4438f81a702aa1abc24c85b5064f0adc3684323857603b2190c6b70ccd0c2605b800e86030c0417d4305892e112a180c4511a96118480a8cfa85ff0eac82242fb8b1e0b0a17cc4890ae6121a165c23102750b1e228884c8587266c6a342b9859e3eaa152c2cd1f550a8627d8010853b0b4410b42979a0a11846c8427188aa115c68440af82d202ba05fc0bf033907e62c785c083eb05a44f441f18b3e262a0f6c0110e4507ae3248fa883cf0aa450d41e58baa3fa20b2c1c902c907562ce847f0731071e32b844e8353173439f41a78c9a3f620c9c64d120101862cd806080b70ce402d40478632011a0b5c4c115d505062cd8a40826b26040b5411585721d72089c4bb113504462cc87568217195c11440ef8b420e5a076c657044d03a6214806e81cf18f42e140c1850a0304072ca6d04490306142822504520c2c13440bf803a02b205ec5010ad213fa05dc1cd02ad02b60588a390f0e027a052c29102ad02463288289044901d628c870e80e70ac4044826280c306ec0a4405f83fa0cec0a781dc80b71bac022c53f0e5500462b8812902560d9c02d8075008a02fc06080610282029402f854f0aa614ac45c8011118a0bf438187e70c1201cc395872d0b9e042a039c12b025e04a4406860b0c3a1da44604011825204ac02d8061028201d402280c1017e029402f84d30aa6153c008812d10b60a94097880d0e6a047c03985cf0dca044c2c688b70bf20e4c024802f15ca0f6401287a915b20b1c048407386de15e403940a586de15e43698b9700e717a4387405f825204ac02d80610282004403a8045017e04b4060885b096a04bc40687350ae2047c1b38073068e0c8445680bb00be231438187e90f7e106c2108417116e230445c85e10c3e03a4395405f80221cd402d8075008a02fc0608129025a04ac42d84b500e60d1c0308141063e22c419088ad017602b43c182c7069604bc4068571023e0de41b3805f0f72182405288b7017a0e4c2f985f911821054072860b04e222a205ec02f034d029602f8129025617c42f285fd014a230205dc12902560dbc2bc85070a0a140c46288b71176) (q (ReplayFast.packedGroup 6 0x14840108017020103661c1843b181d01d609181270242036403a88271176000c00b8021003a16040894075802e008426380d90a46065c00e81270242048c2c0880d098e148c25884c701b2026c03a844b08920094327906520323f9429f81768963000404d8975055615d4037884d06ca07fc25845818136040428d84488a470e641cd83a70b022c52263c0d90136049c0908589003a112c010801702260e9c0018b15104e03fc0808315061e0c7428d881d103e2ebc416882b0cc21b6462841138246049c09081130aea040440688bb085e0e540cb4113822615740cbc197181e2cd42308c32832f065c59984591829065e22a84571679044e09181270242209c45d806f06da03fa06cc59701b2044c29184c702460484093880d06da005c00e819700de0c4c18b84350c09131e291836d06c20aac093812106320c5418e814d004a1a14340864b0c92191432384c720da0a4c0ba8021002e007405e81010aea01bc40e88171056206409987be8a47044c06c85f3002e148c0cbc123024e04844068b15117622dc45780010706285c4548b33170a08bc0998bf31156065c3e545f38226036411585f3002e148a2f9c1250246048458a88bb116e0e0c03d8b328a47008407f41778246048445e8b151176230c45b88c707061a2c60c411b82ee0522089c0d900eb005c01285d300ea10bc1fa8523003a1d543c6860080eb048c0938121101a149403a40d98b3a0e641cd83a7162a149401e807580420402021c127024201d45ec81130be6114402180b10136025c5978457179e16741cc839b074e000c58a88290a4a10ec01e882b019e0402021c1130be611441358043012608ac12780d8808701d45ec81130be611440928123023e2cbc22b8bcf0b3a0e641cd83b107661f8c19e809d008621b421d886f0a821a4a021c11f0a4a0dfc08d906700861f623f1c1250246049c090885b0ff214940218047000a03440a4887710ea21ec0998b7e8be701d45ec85f303d22fa20f8c64b049a07c23ecc125024e04843fc8015002600645a7811d17a6150426c88068be70a445d140c386320bd410180c28227044c5d144ff840a08240a243ed81960c3c7ef411397c601d45ec826b050a09ec148828b1792044c5618b2e82272fa405881e917c6047c22884550126023c5e7831504c20bd42d0816915f2030e102800880eb0fb406180751792044c5978233045e2f8c5bf8ac1174511ce18c803b01fd044e1f680c300ea2f240588093011a11cc23c8be304622dfc2f98113067a1f640828013006a00ec08e800909fe05dc81047d98632196e2cd814c822702340498125024e04843fc80a1006a044c3e6831d0cb517ce00d8b0487db09ac03a80d9842a2f22061c0750be62f2203ac0c300ea0364120824707da02c43ec808b160e1eea3ecc1250246047c093812110b61fdc19e833700ce0bd21f6c12502460484009833707da02c442d43ed824a049c09080850fb103660619015018601d43f180ed066611e45f180d9038e044c32d831107da02c43e643ed824a049c09083ed010e1f6601a87f887db048c08f81270242023440680b707d9036607687d901b211b4092811f024e0484187808705e21fe403686c08fb31f6407647e381da195c04e83370896004c3ecd06301b302c404640758186195c03a80ed05ae297406c8063038e1eec7e78be302261c3c069865b8246048432d8087115e231432e88c28cb704940908ff310f501d60618657024a0484123824f04362f8c3f084f500ea2fb406a87d9011602142258885111a044c32d888a8fb30494091812110b622cc46280890dae112c3ec88c68fc3086c0e387bb01161f7604e80da81a30c5408340c3965e030c11585e48187048c09080ed057603440618b4e81a303b406880d9024a048c09081c70136027442d40d181da195c16b80d10f7614843edc015020d11c623886ce89130a9c24447d38c96281213cc279048208923e8c1d913f51f3e0588a328f9b0234049852102091f2e32582268f8f346c6c084dd1b291f163e287c709b2136c7c247c79f0e13747c147c59c96390c26b8e408f7f1efc7048dff09ae37f23dfd00309ba136c75b46a58d4a3c5470984dd1e051a9635284db09ae3842352c6a51c391eee32b844c8f73174c4e847b7893e1ece14480a68f63194414386b48f531e9477b8efd08b237323d2c7a5205637423d2c46108ae3c4a17bc2b1013d0a6e17b829a8f3b195c112479b8ca208a23cbc52702091e3e290810285370a6c3c74795850a05423c6c20d00dd07c60f882268d9f192422642018676080417a42b38c8e1a1433e84c505661b3a3c5c58f0c7a0c6e30185ff0636147c387438d8baa0e323c3c15b02751e1621886028ee71dcc1cc4783854e028a3c0c0b501451dce1cd898f08991dc61688ee68ed30e641cb84b713611d162c887448ecf05f451f453784ba285a256c537095907d61b981f48e671ccc40a47178b221c5a3b2c64f0659039e2c780e68ec304b4095808f16590b1622882c48ebb0c3417547598e0e1bb23abc5971d051d4e0d788328ea3176c451474f806e00323a6c17d02951d2e1fe843d180a0e0c1e047498e0e3fea39fc22b06011cde1158fac8e6b407c342472782461c9a394c4570dfd1c9e092807c8e47115c4e5471d8ba63b6a0dec1570d5e1ac42a281bc8e2f) (ReplayFast.packedGroup 6 0x21dc05580f3061e0c7418a887d111a21ec0c3887901a221d40998b2b019e040403a8b9d04662b6c5cc40d18036017a055c041019a010c0208001024204940c28057010a21dc09387f9023e21f40c3887900a20aa4043c5a710fe006c1814085863206fa02bc1270242049400087f9008608140ff887710f2061c43e80cd00810006058800080a30cec1fd4003885e0fd2000c04f154e015c000804f008202140288a1900050146290810706da0c6400d806f02ee10bc3024003810a014402b80030002013c0208043030a0484043839518620e6402389c50b121674489892712460b5c08a84350b5624ca043c09b0156041c18c80cf0892021c21784628157026c292851b01ee11240438205037d021e090892f124e24a449880d912590216028805700060004027809b0556010408f831501a2271451a85750a420e54224808504be0a0417a8205041a1812042c085003612c2042c121125a05242cf819680a3015c0018001009e026c1558041008604840cf8051062a03444e28a350aea14841ca8449010a05242cf801b019a065c8358086810b047c090825f01560a0410d82f503fe0212028c05700060004027809b0082010c09081f3061e057c4a189471282061c49a8051073a25120f9c0570002067c0a28003009e01040218121020e27142ba8521072a02ac066801b20d602160f980850706021a0afc19f028a0484187815f1242257c0678133165601d411982cf17322b6c5ce415f861e067c0a2812104d6057c48b8133043201d20afc55b06b60d5c1a9818702021c0c3f2877703f604cc0af41fb8242246448a891d00a20e7448d4101833e051409082cf0db201d409980cf123d01d65c082d70b161624300801b02ed015e02782ab0082010c093812100ae206c03a8319061e0c7418a881f105a0484093881d103206142ad835b06ae0d4c067801b1056017c36c88170266057c3ba870280eb0cec08f8107138a080417a852703f6181202bc04f0082010c0908127013620a405c855b06a61554066881f030e206406783191056041c2908527104e20b421d86d909be1ed43ef8702809f0054020c0410086049408f81270242004c02780570ff2019c0268879030e21f4187848900e9015e027819f0082007c009804302420aac02b806700d2013400080030b0a0d3404280b101fe040418a8521028a0e5404380ab070607ce4a78187127102ae56f81a51709021e4aa81871279021649d818712a1015e0208013024e048402b88230a4a02c408040578242049c020804f0086004c042830f103e061c40d8057104a007c058809b020220a4290851b104e1604415843b077e3072042c5610ab60d5c1a98127024203fc0828071010a021c2928527103a209c411882d0cc202ac3f28feb0f5e08f423381330706205c0038820809f01040098043024a049c090804f0ff2206418c89990476208a027c041003e004c0218185024a047c0908067009e07cc18c899908e606fc51d810503ce166c293858505ea0cfc087848111062204443888d10fa1b642914481800202140a541f38082013c092812110ee000c0f9434d8a4a04041fa80870ab907ce09089271256049443b809b073a24ba0f6c5a1029101060f980b1008200d407f810106da15d40374041808207cc1558043030a049c0908819069a159404d80ff020220a41b0836d061e0c7418a85210a36207c416881d104e160441581870cc210ec36c881b187230cc0f681e2869b049c090834d007a208a1a6c1270242010440c81f3008606141a6881f06660c3c175821b103a159404d84811052148428d8827089220ac270843b102e05140998b8c8acb02c40f944e1824e048441383cd000e20841ca838316150d3602081f3008602c40908127030a20640c3881b00be205c19d82ab069a0db418a81dd103a0514142868a869b0f3408f82010d02040a020c1f30086049c090831913320104411803b047706142ad835706a6049c09080ff160e04140388085010e20ac293881d104e20b4330823b103e0ccc17882eb0da6083c3c48700847719842b0855b06ae0d4c2aa86d90e021f7c3f287b51fd61ebc11d8467059a0e0c56589d309c107ce092812702421fe40f98041863201042588575020907ce0938121024a1fe402181850aca0d6c1ab834d0aaa047c43b85f310fa061c43c805f067607fc0f181dd10ea182c36382f5062a21ec099815f0eee2a945a287f10f920b4c38d81f3111e187c44446c78242049443b8043054e09d44f2887b0d1704cc5a282cd170117ce0908125024e1fe4021818506660c3c175821b006a01d2258c0410ea910ae0c3887880eb12c407f4043808601d40108017003a17cc2158121024a049c3fc81770d1641a42ba842f020a0c6418e86048d17048409281270ff205dc002830314660db408285250d03149c302442b8be6010c00e80170042009403a8125024e0cf44f3811d0ad215b42a0854b20ce0414831836d063a01bc405810f0016201c40187ff0db210ac61583bf100117ce021801d002e008403a81250246049c090885b0fee0cf44f3811d02ee21cc2b6854b10e201bc435860d03fe18b458c4523877e30aa263c0090552030a258d063012510d65c88b39045e3002089c7790d8d01d602180b1012e026c091812100ea044c45e83a1162905de21a878c8227)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c3738a290f75077e0ef813f05420dd40978379025a2a4c00483b503060dc458441df80ee2c4c58683d503f904fe4c08077027e01640088129025a027c0ef821b0cb5077e1508baa80ef0164008836706de008c1788077025204b404f821f06e20dd4097837903be0024106818283bf176c7f1407786ae016602c801f058100b6469802d1061016603b8371025204b402c80a1091a13242208bb680b301dc1b88bb1025201dc1b8812d058202842218657099215fc2b8812f0b0615e41bc836700b2077c00d84fd0baa2a4c00487c3077608f47e0405982521324097805907ee0f12160c07704bf0dc457f412b8b32181a03bc2a100ee006c584407780ee0a841608a8d175501de1b7836705d60a845aa8bcb0ae20dd4094812b0af204b41ad8add071a04fc27e865307220d3459880df0142027c24f8443052626045c1825f034a233442f807711a50e465fb8add025204ac2c1857917ea0fd41ea83c7034a08345c1438d85422d542798c0905420dd40948367025a027c050849f052626045c18383834a02621adc2a100262c221abc38300210bbe0d28a14855717740cc81d31fe90a860968129054202841078367025e0bbc1ba809f093e0a4c005857f025e160c09682aa85df0a841078375025e04a41b3812d15260d3404f80090142056424f829313020d6c177801b06ad0bbe008836f06ce0bac17786531fce0e44226438386de0d9c011802505d50d6e1078375054204b4094809f06ce028424f8293130204bc0048159069a0d6c00f835686b70a841a6812d0252027c097800902b20284107837506ce127c149898106ae0a840968129013e04bc00480a1041e0dd41b3849f0526053c22385710b0615e400d805909fa101c2ea8fbc86af2bd42978afa869b04ac0968477011d0bb61f1862e85430a841608a8d176d0a8615082ed058204a4096809f05220d343b0423d8afe0dd42c183790776168411e42a185420b045468bc08543083c2bf8571025204b415080a109460d4e2e78188869b1144094812d08090bb6094812d0a660282150c2a100420a8401182ec867b05640c542a18ae20a82100c129025a0cf20a1c64d041904fe1008981027e08041ba812906ce04b404f80a10526127c354820d05d904fe0a18201025a04bc004813f0afe15c4094812d01420244251433d8512027a0a1c129025a027c1008657065a2cfc097837906ce077c2b88583080e050c57f430f8ae20dbc2bc8367061d0cb62e687a085db15c41b7857906ce0bb427b8010861f0bc427e801085b31954106c5cf0f4108061b78379037e08342cc8200841b0de41b781bf05b2080600a820d0b9e163410685710af2080432984f904090b662c7857f0b060eec549420d8ae215e427e820c855700240ba83ba847b060c4bd423b8c9a0e32106c01106de0d9c823420586de0d9c008801505d508062b8836f0af20d9c32a865709ee411c00841fd825e04b425741fb88f611f41bf41f38b2a1d320cbc6510449059e325900a82bf1474242414582ce0552099c5930b8d047e058875e822b03dc0ab834105e9041e2628fe482030a1c07bc15503fa055a074c5cf1fe903460b681cb02a5032e39687910a8a071a055c4bd0986112a04ec6510d5e1ec425d841a812f1944196408798860eea042c4b90775019e6a183fd1a91017e16982cf1bf1015e25b851f06fd013e00a801909f9010e19d833506c60d84134825f0c9608a2020c33d014500d616c8a52800300d404b8001006a2c541d080350002048c0908097013622f201ac001006a048c092812110b6027443681270fee010442f8205006e03a4181886b073a219a020c12502460004090885b008600d409387f7030a0104002843310ba013c0bb806f10e20db40ff8861030e219451380d31fbe15342a5821b10e618b4435886309fe18340998b94809f048c092812700021fdc090885b006a0cf400a80390032047443485410a9621bc43583bf1621010609281230002048442d8043006a0274436818510ce003c02f8861030e2194513854b073a21aa01ac123024a000409387f70242012c42d4001806a000419e811f009e0a9c18a82f50082019c064811d0ad20412020c04100020c54092812700860614043833d023e0a9c17a80850186015a043c21b07d9013e020800100860494093804f010e0c3c06880cb01560346043830f06da013c020803500020cf40218185024a049c068805f00ae01bc2b680d981920472068c041006a1562065c05300ad02ae0258000810f00040208035019201d2042c1fd001101d63e680fe80af1ff43fd81870ffd013e020803500020cf40218185023e0c64061837303ce06fa020c097000100d60008097002600d4000833d00860614092811f024e131c00487fb0552017c3fe81870ffe032c2c289e7023a082c2a0854b007a0064404862d100e200c4008611077e308a000c04f024e048409280010ff2010403a8877040a021c09281210002015c0f381270ff201d443b8205023e0c6417a833f00a221e4020800502fa21fc00d828f014205dc0748ae710aa2224441888b0c22169461f40758242049400080410086061403a80cd10fa03442154075833e015c02181e7024e048409280010ff2010408f8145062a014443c8187019a21f202bc1270242049400087f90082010c0c28057010a) (ReplayFast.packedGroup 6 0x1cc480644c39cf20eac73f43db84621992192cc9d0aa6332a14dc731064a0f6c14d41258cae0a1409241fb869a15ac2b683670ca607ea1eec3dd069912661d5898288674174125837111b10d9632385cf0eb10c2e090879c83f71274227412788ea1b3a092c2250243042c064c30b07f203dc06441038b2611ca01ac247006903c6078808c819329b417a4081845e020204bc49909420d32047c6f70baa193438f823b0dde132415d8a5b087d011e2ce8475073100060008ad700262c12000c047179e2e8c582800113662f7c041801f17a5020e1ea8f9480fb125c3c04047960a166403e839b079a011c5ec83c70ca6006c00f8bed169e1f545e9407f87321624225407d80fa2dfc03f804717b211dc23780010246049c0908ba3160a05a44da801b02a2040c029804d101901f60238bd908ea2f8c23b8b2f08a20494091807c80ff011c5ec847517c611dc5978451024a048c2d08b7f00fb08e40414047974616fc5e78439008e2cbc03f800100fa2f24044ca390162025c2618485141e0e6203ec00100fe011c597807d041e022451c80b1097a023c04f83150a8e03245a789c717a6417c00c801f06c60d940578260811301fc0239015165d01fe000807f008e2cbc2df8bcf08f610e4058808d0146027c06484890af2029203fc047165e16fc5e7807d024a048c09381210112022c43687f710b6151c0fd8433085e18ba023c07f16fe1c9c22885bf179e01c4023810c80ff01fc0aa812502460a145e4822f00f501fe03e85e50e4e11442df8bcf08720494093812100fe2f8c2ce8399000e00141d9880509121fe22f2c29102aa0564307407d89262fa45d1849102b201f459785e50c1e2dfa2f2cba3092614045f4407d89262fa45d18291091a28e2023c5a1024a048c09385e500fa08ac22889f9029a0e6c0038005008e1fda307c13b045608bc0488bc88c1b03bc2fac42f20d116fe00085bf0bea114422a8be3174612f6058809304b6095425e45f5800216fc53e8a388be7093c04845bf8b7e2cba2e2c24f14fd16fe22b87268b7b092c04845b788aa07a22dac725051a269a1d0c58902aa052c0a983a1029116ae0eb89fa8b4f14ec27e44358092181c00a843482f305e40a4453d8ca63f5a0a2c2750289137e11f803e80df05d403740978ca209e404b8287020208a426f8156884714f4211834c86e30ccc0a6814b05520dc22d2c5a108bd0d862ed874280df054c1da8687001a10bc026803900dd0c460e58150860b0fc434341dd86c20db40ee40cd88da0c1204ac64b0b3a1a143e58095062203343cb421d834a063210dc21b043a3fd22c2c0c9121d160e04982a7090d16064cc8525029a00f418a81048aff27ec1458341013d15e62a3805320b515d605883ba8acb02c4049808f14da15921ddc00f001210cc1dd438d816211342258093011e127418a851b04c20abc1c645718162121e24380928acb0c5413045618b12127c358455b86da0dcc13045558162023c04980f301920984153809e856f162424f82b71099152e833808e898702c42c484c314ed14ce06b83370f6d04761e58023023906fe10681be8a53283c27286531f610cae296832b0d1a1c645ff86c48a4f0b8437a833f0451148e1b0836d03c501be0ff806e8a4308bc1198e048a3b17fc571860282cf12e41a640118022059a27fc64908f2112a105c20b0b7a26da08ec541023913e61138292892b10ec2948494827f165c09f867c89ef193c24d844e89c3055c1a0836101ee29b426f82290c96055404f80b102d209a226fc30b066a0bd21f6c28507d9131e328889c898b085c21f86610dc10e8619d83a0898729b41428247097b045404f44bb88d20d32258c58f0db512be37181910e22070428644a3884a0d32244c547094512162a3809e8083010408e429f9b7208bc71d4113853e1f0432e8112890337a41188df287ff10441df83fe88e711dc1e3407589ea40f43f08a5c806f02c43e78037001100ee058808d00760c6403a40d78f6e127c16080d7038d119e2a08547038d118e05880a0888f05b40b882f4886b149c18e81028857192423a83c6883732340098d24880f194c39d44059cc20b3c71a43fb978a023a1e3c3c7089507c6114822507f20c2c17a4011802207c21f6c0110fa50f1e0088772874300443474051802201421cac0110ed107ee00881fa80af004402b411580220452061c01101850bee00882fa86ef00441bb41b7802206da1c8c01114050e360088a1286ff00444c74379802228221bac01112210dc60088988807f004401f436f80221cba1b3c0110d810d6e00886b286b3004434943578022183a1a6c01106fd0bd600882f4856f0a440aa86b10b6a0adc33a84c10da10c3e10389b685830a243cd42a183da165407785f50b89097e2ce8746847b173c7f4421f87fa27b2102c3e30ba217fa100c031018907f62cb874883bf069427d413f8b16181a097c2bb04561f2a096c5970e8104a62cb889c81c7193435840e18caa0b9c114407781c603843cc405988ae10f2008c05906e2004400e8afe80b30a84008801d161100461508059002201dc1028adc80ef01dc009825e80ef00441b88ad080230dbc02c801106ce01dc0ef801b05d60dc4094812d013e087c10d8201061e028409f857f0ae20dd4097857906f22a4c004835903060ed43e185bf0b6e)) (q (ReplayFast.packedGroup 6 0x27543ca40c981920892221c2e7058100f6292803d02090fce22183f28ac301ac0b680088a7732b465486931965059e29d81668a93158477a40a189ae137471a404180820282032c0b100c9138e2a484e28be30b3c262446788ce418226fc6ad0be21ad2210c42109bd04ae2e8812a863b0c743cb44038bae0f2c2008402886310c4176431b8b32174418d454388de0f9c1a68543089d120e234848280ff11dc03f44bb838e25d427784ba8e6311dc224472f9fda19ca251c59d0c9219cc28c812687630ec41a643dd87ba11bc30f84a3072d0f761f083dc8a8714ec2a183ca8e4f0704624471987d60ec431746b38c9204a2349c6b30d2632ac0f486b30d2632ac2288a61079a2b5438c471b874e4112359ccb10e3632d439386b31956124c4c889c704d640f463e4727994a32c46478c5d0d3a00741528ca28e3707fc658871b194a1acc655872589ae10fc228839b079a25c238dccb1191e08c45a0845107360f343ea871998ba006c63e469399621acc65285a10d2632d438c8159208a0e9c086845108ee2d041198c748e3305240cf81af0cd6328a349c5a10d251ace32b87190b4211cc1e38c7508a21acc5a047198cae323c38c845103fe0f1a38ccb41047231d40ff82488e13194c368c5991fc11ace11582390f3a03b41b88c8e8d4f118433446938b9e3f1a316c0b10c5913ae16984ea8d1718c47f8404b8c9e11ca005c2210162412c056804b001513ae26d86e289c71a9c4eb43e789d6138a1efc3e707be0d32284c5090b97172c16982cf1c61172e7ff8e2082f305e417a4379850a0de2190c24f0f95057e19086ac805f0e640af8396805700ac408802f11f100ae01580311091158678084d71ded155e2ab809e85ab0b54189819c8aaf26f405145518d661a2a157c451133509e60e482d505e907fe0ff82790b12161c3d08c930d82323a13cc2790b9609e42ab82af0aa21584143859919ad15860728550855f155c13c81ff0b2e0abc665869319e90abe2ab82af04f207fc29c8cc50d2633aa2abc2790aae0abc13c81ff0b2e15842db86c119890abe13c81ff0b2e0abc2b0c6c119950abe2b0859704f207fc2e586c1026216241d5849907120abc63c45cb83fe172a2b0c2790aaf1b042a8c1ff0b323302045c08b138509e62a885990b2e32c42ab8cab194e0eac2c4870904f232cc35c85b30b460e1213cc1ff194a165c2cc87090b46162413c80cd0da21582384cca71962126463a4561851215822abc539194d144663a838582b21b6a192c01d18b907fe19281ff0aae2a0c1928599194e09ac19281ff0aae08c41984325870a0c9413585970aae32c40aa815902ae0704636801d19760644108813a864b1c2428885890b0e1e842cb820f13360854228838d06491c261c2859719d21c2466f841f1912006c6364709803e31b21c2c5110b12161c3d08597041e0eac1c28499071211443848cab071a31d2384c5571506155c118826b0661155e28885890b0e1e842cb8557075632741078589070a12641c48c9718e60abe228838c81b302c42f2800f0412012c0c18363055e03640464303849e40520ffc5970b323352026c00f001201340ff83028a2f14fc28b83c8812b093c04a470189262882188c16d06211b9e143892485af091c16b46db819a15d2362ca1f0125172e36085ca8a23163c288460988aa1bfa288c5110b12161c65687a106a232622e5c58f198d16e62c78e148a23182436285cb0a22004c2f185b88d93024c363d06301191b1600f86088d830a1407246658cca0892175c3350a460baa359c2a9055e1e7209bc1a9026e1abe2e6858f0e791aa622381528d3b415400d801518b91a4e14380e483e31ae434a40e581ee162407281f08d1f00d417a824104ee2362345c17f05e9100e201834c8d0b0d5409e42b5856a278a340c67f1eee13747b1467f89b2136c7b6467d8b363a2a33bc4d90add19d631b82f489c7138c1a640458d92145c358833f0089130633f8685098241b2332c0c90451198663381a51a61089e14880a6832f089c1b881968b0311dc7fe425584aa1db2252c5a10b01080e252820280930c14024465d8c9e1ac2294c5690a510276143809c8cb717343c5457b8af62ae2293c6550a4d025623f80948c4f168431345178c8a1a72102c5990409021621280848847145c21143458a9a0d12313c11107e206ec030814104163fc42bdc1ed0b42310c07789fd0c0a181c2e6820a8a8b150c2a2862686ff0dfc3c2452b88ae07a21ffc52b07fd125638485788407140c24a400d840600321ffc3ff0a0a1eaa1fac4931c490d9e1b38fa08667151433b42938de614fc377421b84363fd41998292807f0cd401f437d8ae615ec1fa428d840e190a13ec5cf06f9092623b8657078d016e14482c1093e016c12441218eca0a1c09042498cae1ad2121c28d04fa0bd2087c24304920bd2065c4f520b22974174903d0cf6410c087833f0baa2e7c065462d849e11e4049461f8bb613cc1e5461187c6166417684bf07350c961078325046608c4639460f8c9e113a024c11107e205040dd806107620ecc043800500920c54045878e8bc70f542f183c089c30a1407b84e105e90a860be83b505410c3e383859d072e07f418785fe8bcb02c400545bf8c9e2272215c59d08550ca619481e48b27007c00c9069001515e616e86ee8aa7) (ReplayFast.packedGroup 6 0x1b4432a8e0d0462124c35c899107b63eac0f4826d04de0bf422888910f0e110458d852d0aa5112670d81331c2a37d4183804d0e12128c70c84b91c1a08c45a084510aba310c1e683ef07860ec4264849d089112e670a8e1b0cae146c6d58239168211442cc83c68267386c1838c3108a204cc0f48e1282670c1c6188451076a37d42c080471b56386411c86670d6e0cf4099415fa09628e406c84b9091103660af80d88c2f0fbc2a3c0b10a9503668258a390a8e036228dc65708ee3f344ba849d09fa146c532460f87fa24322e1c5990e81169e2cc889c894711d40f581270946169a1b3c45116810c1e7078e1b06ce0c1c02684671c3916c6325812888cf124c51143b9876e004c64543078772119a15fc231027a04ec0f7826d04de1e4c18382bf07b61a3436f4591896219c435745418b1e1d02289c213027a0aec0cf819c89c70f542074467809a119c70a883707aa4152270c013190513061ea883688cf0d9c0268e131c1638742338e170ede195c70682cf094306cc0c781c1033e04da233c3fd1a221eb40098c7c8817004c64343d7990e004c68f43b9803a34421dbc3d507ae0f0a191c22b06450e5622884c90f750d9e1b38e1a86f309f473743679c1e0de41b38e0f1c2a0eac329827d1c3241140ac86db093236aa1bcc40706cf384c13e85b71c310d160ac8bba848334540098c7e8413074c0d4c27309c606a20ecc4510b8500ee00b80b10076023404990630339030622884bc8147027c4e680a280f3189c2e68972809b384403c85a51c823844026850100f101360268e55018216dc72940c18b2201e60608e331bfa384403c83511ca5062e0588a39002615fc04f84a1081501e60608e331bfa384403c818b092200f40ac87788183384403c81d90ca202440608241048e13820ecc18b00f238441bc825e80f3013472a80791ca60764727818b0872166439d8b2704d636cc38c80b114721214507839480f3013472a818b0b3a00f46d981e908a20e6c68c83cd1bfa062c1f88c81003a388c0d2813d00f200ca0ecc761031737f4720818b1c82384402681d90412394c22a899b02ea393a154c651050e1992104c5970c8a07640ac82091c9e0eac132c38908a2144c09d420983b205d470841d9892238420c5cdfd03b20824729804d08aa38441c483a70276062c11582311b6638cc142800a841337f40ec859704fa395c1048e510b9a09947278139033e20dc1d583cd0b6218c430142659c2205d41544209809a395470887130412393c09d822b04ca38cc2978db30926266c336845104d612f2132c64b0f96089426082bb0dee1b7a083c4b1020e039a0ecc04d1caa0764729845502b20e241d38bbb164e36ca0ecc1591c2209f472b82651ca22f340a98e23038207340ec819105760b3c719810f0f950aa67088a9b1a31099670887130412393c0ac815302aa070413586168413384402689dd04d6124c336418388a207a201ec59d016211fc1cd8a6501260c5401e40b59776003c017c0b5005d05fe125803b157100e601c85e480d711fc049400980d605fc004415f8bca2eec10482a9030501ce327884d05220adc30786b500e6163209fc15f00e714fc3749060809b1dd4107804d027e393413285a11c2205a44da89f9074211cc0f5844b04c601cc3c142659c82013409f8e4d1c2205a409a83a11c9e0abc22541a7850a2cda028c24b06e1013672680510c9e04fc307844b08a20134727899b1c8207ac2348e1109be14fc83086e9056e163203ec1c712ea016c14487b7034e119a028cdfd1caa1dd40288e410ed2394c708806f1c9e1ae4118820f027e39341b38db304ca2b0c135807d014e1b2c500869114160d144d989e686cf1ddc398807f08c6162480e85410761014672a8775041e38447268381009a393c1d580511ca641140ac815504f60d9c24c8db286cf15d4058846d090d014609f8e4d0c9218cc225404d9bfa1dd470889dd04d61d647298ac31b66083c09f8e4d1f3231240ba89dd08c602c45dd8009009a014c24383b70772014400b80390a460d9c32d4759827e393427f8a971b65177e0d8819c86631504231413f9c9a127c2ef8e531caa04fc1988e11091a04d44c88e4e8bbf04fc2c8c59f08be384209fce4d093e04fc7278331091a39542ef87731caa04fc7278331091a16442efc9911ca516462c881590bbd16462c88e331bfa39342978db308f2170c09d45df8b2238cc72686491bfa04fc1c085df045e1b6c6d945df866208522e1c22b2029164670882850eb104fe3b28dfd1c220cc42468e4d1caa1dd40ba806f1c8204fc5418e52827f19242c8858d0d2e1adc2e185c70f7a0e9c1c4838708a20f342ef813e8eeb384472681251c650cc6708826b166e0cc4720826b0eea1d647268e1106be05540ac878108ee15c23c0cdfd1c661de62978db28eef11dc1c6477586621dce7208769885639323b0c06f1c210cc66fe8e4d07021d8472783ab0eca39541988e53092e41140ac8575130636ca3b2c49f1c990cc6726826b0eb238cc198822b045e36cc3a4c47920290cc61988e108ce71924339844d04fa1d223b0c26b13ba38423acce4d061638423a6c45116991116222861a8e93146427e43718f3a0dc4076473d9c062ba4687473b89262642356c15920890ec61d983b08563004c188844705ea0544158804c8d27))) (q (q (ReplayFast.packedGroup 6 0x11414b804d02e6013c02c804505520afc3948291014a028c0e080b11b7636b4163c2f303210afe57482d51cda135c81b840a82e705cc0228059009e0a5e00e804d05aa14c468f417380b2013c0b9804484e70a4414b41738c9a0aa416382bf0e3e05cc13e8291014a028c15a89a682e71c7c2e7864d0b1e09cc31e84b3039a05cc17a870d0dde1d7430042c795d20afe026827d05aa18247344059809e10e416380591c92124c15f87c508810afe022804f058e016406482759c6209f413a4059809a011415f80591ce6013417ec4d7078a0e8c511405989260bf42338e3f03d20d1c02c8451045640546dd42fd892607a45338457144636ec53c8e70857f0afc02242e7875620dc1df85c8857f0afc17e8e65009a0b541738e6a85fb14e41bc42e782ea2a6c69142d587fa1d2c37f843b07890afe15f8493003a299c13e8d20857f124c0f48a67060e09f415f42c7809e01346fd8e07058e119c70442c785fa07a213ac3511c8d080e0e98a80829f177417380e11ff219545298275029e054c16a8446809f013c1638e43008a277c72c804d0d120a441d58b6316be266c41b83cf1a3626cc72d83fd180a080c1e242c7809e0aae039804482670a1c0704073893e01ca027c045009e37fc0998e611a36007471282671c6a10143414267850a06a60ab8155026f07040ac81a882670324089ce35068e08c413e8e5c8193195414280c914e9013e089804f1c923994026883707aa322c0098d22809f04cc089804504ce013c7258137003a345a09bc1251c62172c71081910382054c0ac852f027636c41188e470c9211e4163404f808a044c099826703f2013c0268137003a20dc1ea801718b104de00e8d1c809f011402782ab026e162c2c4864906161ae411883db027a1bdc0cf8607079a20da185ce2b057f0eb464480131a4104de026804f057e0c2c09b834b86a2348209bc99b08a2113422584c9091a0d2c4d9826b20ea04da1a5c1871f3a39a2185c2af058f165c225849d0ce50afe1db841a8557387c1d68240809f38dc7338e27059e06cc0c781c1034a054c64281590a5e04ec6db822b04620d74731806309fe127402742679c1204946878267003a37da133cdf900be1a0a099c04d0266392432983b91a4508262728fce83f3049402241d1803a34520e4c3011799071e00e8d0e829f0724155870d05e904ce13e8045026637ec723812506a238c2099c113008a0134092827d0ca604cc1db814f038e0d4412041c79c76266c2dd8451071a36e20c3c3ab06f5053e73183511c6d04de71583511c3d04ce3298e011c0a1ae41d584990b660e146d44113808a0134163834f0266397c0898e25003a346a089ce61069638d420281b3031e07040cf81370226396a099c34f058e0114026814f1c92392c0c385410c92195c7238e31046204cc72283fd0889061e0928e310a12061c3598552830f049413385091c6239141fe83c50992154c7248e4b1c8a1c4c32486cf00c611c4227846b1b621274375822f069a290c4fb8641084a07e20a7c34f058e01140a78045030e150432486571c7a39bc1188045027605645878d22830f39cc71681251c7a0b3c3938190829f053c02685410c92195c0c385d30b4604cc1048e3916d62dbc7348231057e144c0e88d1e830f38fc1a88e70829f013422484a1038e044c4ee826b030e1acc0a7876e830f41d471c41138b461c4c18581c102ae054c13581590cda1a5409d8139094e061c4f886df0996044a185c3fd0c35071e2c786570ede0c2c13581c7076e0f5a0e3c5a30e2619b42468975038e1a5422884c90d6e129c1c583890dba0f4c1d381130602171a250c1251c3e082471486b31c5608c409d8159020f041c0aa44499c5e0eb420d41a983220aec09d822b0441053e083814f03510d4e0d2818f064604f21a7c2c704fa101c7218e5d009a01142c7834b1c6a08c409e813b033e05640a985910382396c1fe8f950c320f34345434b850a2772163c045009a381c6ff84071c120824701876f0cae37e4163834f1bed0b1e02f84a084130ff4393861a82670824492406584d619b2022c04d069601140328e1d0207135c4b883cd0b52310a032c045069637d40998e1300ca137c099853f0089019632786271786040c70c865b1b550116026834b1c3a37d40998e0f008a0b1c26b83531c1e19141d5899b106e115c1ea85971b5631f41328d1102b20192163ce131c1e04fe163899a808b383c026834b1c3a04cc02284d7027e0d4e7dd8e18827f191470e81290c1e385a022ce130266193c70a8df5008a386403e8e0d046216e409f858c808b04cc1a5864f0ede01121a5c1330c9a1b441a584491c1e09f429c8e18869704cc70985811bea11240998e0f06a6386403e8e0d04620b1c1a5444988923852338c2cb1ce1025623f809509fb0fc462144df8c9e213424f846f08d2113c26f84fc8a7f11d442644df8a7e137a05ac3b50169196e11c813f8c9e213424f813e8c4f193c23a80470e2e0ebc0f5844d0a32059a2c0c64d0da1154e7d58e46808b193c24f8045089d14b63278540827f114409f844e897308ac048444983ee04ca183c45504fa38aa04bc09714710bf622a827d1c0909be35b866280fb127c03e4133809a112470981331c3a119c70d41339c3611247098133060e01346fa8e1504fa38643698b490b32) (ReplayFast.packedGroup 6 0xf8c2cc85d10ca61d6c195856d0665120e21583e30ba201bc38c84830c5e310c1f3831b0796082c0a9c42702a507f62a2859903fa08f42ad83e3003e16bc62141fd83fa156c00f80231a6e343c2bf82cd09b613120fec3e30b3217442a787510df207f4218828c8a9f156c2e885990e8e008c2bf85610a9d16ce2ce864908e5150e23b8c4289d7343c69d854309d50fce1f982288aa7154c29f45af88a216a60f48d388aa7154c092855b09260f8c2cc8bc5073515fe00f8d3a8ad7007c69a4561803e1c4c2758d0e8ab7007c69845538552153e00f8d388a8b007c6944533803e14ca2a1cd3b0e2634e22a0ce7b0a7f007c693405b8cae127c02d844e8a43153c61b8de48a3311542fd44ad895a031a28bc3511b21145600a801b18cd144e20b804489e31164278450987aa25c2281c3511af513fe2cd875689e308cc5a044b3896639ea270c0dd14c9137e264843e8967105c74644a785ea12860e789fa85b717540e987d105b61aa2243c57f0ac20bd216dc2db0bbd11c606f84dd018911ae7608f4503be338a232c4dd05a63ee21efc2390d4d0f761ee822f07bd11260f88f2a888b412427a81f88843153c1a3441b845e0a72208c64f0b19102e1359074880b08bc6e743ff86a2361a1fac7dd04510fce1128a2d04d20d8c17843df84663a0a1eecdbd0462375a0e6c2f5039a1aa21ebc74d078d0efe1db8c5c86f70e9c1bd43b98c420e560ac86310b5d0e361188b40825b192409643798b36117a1bbc03702910d96381878720a50d3e1fb89ec86970f543ea433388d20f72195c4690a85053e20883fe826704cc0a7431b87c60c6a06bc0d70a2d065e328819685330a641954327884203b2095c9b705d9035e28a83f280fb035c03e412387c604aa045c315011501de091807684370a9c10d4089850a0222187c3630b690c2e2e7830e8613137434f4307834a07fa163c27d1d990aae13e8f4080ff173c03f429f8042011214bc01319b909e600d804483030604184427583a207ea137c6ed06661bca120c5fb072a40da116c493138d084e6038ad4841313247ce40f1816203c2075c1a507aa40dc09e803307160e1c2818231045a03ac25585fd08c907e656d833306c907ae1b6855b0f990746329820880731a1c1da80388337066c160419384de064a004c65501621d7c004868e838f195436841bd932a187c24b849d07bd06ce32a828305c208a20d8c4f10805066e14480ac83171c1c134417388de100a0b6c3df0bda1512089c3a70b9103960d2818f027a0aec1158a5280ff0fc4187404f8382011e53b873f0f290116022804702e614c4022804f008e05cc0f5897f00fe062c089809d1a2a01342cc87190b761afc2e98491052202940ac816d06ee19c432181b10c060f340518971016236d204ec651050e03940ab81551f9606f40e7837703361f5c1118327013a15ac395418b855605ce0d981730226011c022804d038e00740c581d30bb22f34492815904d614bc10a822b007633da0d9c047008a013c089817303d600742518d0f041e0164185418b9a4a347c3078d1a82e7011c0e88047009e01140fc89a50d820a140ab815501ee073c05182b504f20bd43eb80b1005f001c017411380fe013c0238045022617743a1801d0695044e06481d080ff071c023405f86be269a023c047009e011402680a500e6070403f8581022605cc0d982a9014a070424881590522017c83b818b191905ce154858102e638fc3078e3915d234520b9c2a91c69044e7048dff121a0ff439e4103986e0ca203fc045008e01cc027804d1c4a1604717890d009a344c1fe8ae91c51017e2dd82c7060d011e0268113009e011c739810302e6011c71e8e07008a397c13a8113009e07ac2514047808a05cc0268113009e011c03f837900be01bc1c68241052e0a7c1098306848338fc71d860f0e7638e413589b31a29017e21c8df91c12381402f87bf098901fe023811302e60114027834f00fe0ee4183824104260a7a120c2411c750ee603f83b900b239841098e5c8773016471a4241860e0904109c231059e06cc54f8212848336bc0b1824080ff37e47048e051bfe017c0378e01032207040a9815702b209ac8228ac313220e9c6d4848d00fd0d3e6fb8e251c3e16ec02c8dac808f044c0b98045009a013c1a78047007a119c183438d88ce399a023c34f022605cc0278045008e07ac01e84a31c6a10143b18db483d70114037804e808f16747128e1f0c9207ac23a80470946049c1d781670a321cd43979050869f044c0268e0908ce013c0228dff00de128a183cdbb0b7638fa0b9c11302e60134022834f060d0de621c83f5144638ba1a7c28502ae099c1a7435d850a19921a7ce2f0c1e344c0ed8e28860f01340228e090c1e343c70182bf850a26ca0b9c04502e6049415f8e2485e705643d142bf850a055c0e08d1b043a13820b9c045024a37fa089c04f008a044c0b982bf1c0e38f413e8274857f0afc13e82f3060e0c2e1a8829f853e0d1a183ce3b164e36ba179c27d052d0afe6fc827d1c0a0a5c6d4852108b22d040378e00852f18dc05881e908a2121a13ac3511cdd05ce06480448227013c02280c90e12044c6ff405988ee1592027c17300b2013c02282751c9601341488d17121a26cc1fe8e4484eb05cc14b8dfb04ea011214bc059055201120b9c059009e)) (q (ReplayFast.packedGroup 6 0x316a07fc03501fe0b1c38480cc858f01641fe83bd006a047c010804513da34ea02cc11f00b234ba066c0cd03fb34d408fc01d006903fe00e8d2c819b00d4066801d1a6103360128021003a011437d8d2e80f7136c16889f080b3009401ac0cd006a01ec02c8d351d5e007c0098ebb19360f5441b84071d91033603d8059019a049474040cd80f63a4c7688ea30d7a3a02054cdbf15863a5203dc07b1a5201ec0548035019901ce00d8072819b3a34745801301063242054c54500f700d402c807b019a03fc6968653080e34cc1d58f9d099202a207fc0cd1a4e016409280cd006a01ec1fe83bd1a5a34ec69582cf13da13540228d33002a0eac4e98c5a817b127c0528491044e0d0405e40cd80f6016408f80cd024a03fa066c11f00f6016401a82f1019a03fe1fe87ad01fd033600980cd0106324a066c01b077a01cc066808303f903361de80130036011416680730ca60ff426a82c704fa0744066857503f605641e0806907aa179464c871b19390bc6009811f00f6006c17883bd008a0ff44f68e8685e30ef402283fd05e227b475442f1859a0ff44f68ca109aa0f5441b8eca858f0824158c5cf0ca63e84158844c823f01ec1fe83bd00b200d408f8657003601144f68e791d6a0a14199411f80f60ef402c80351d36047c00d8045059a39e403984d50412173c7568eb30ca63e8422681f904de114475886f70d72198a08fc3fd077a3ad406fc01b13da0112054c633089901ee03d8d2f00f602a474e8e7b024a0162054c07b0036011416684151cf501ee02c8019003e008c163833705e2349c19b8657050a29dc08f809f0456316c67c8d0f0152037c03d42f180b6195c2ed84f30eb62654693826f093a0a1453b84090cf628c48258268858f349c01182c684c305c418e870d04c20232163c4191a550ac6137851f0e0e116a08fc657050a042c516811f05e1016602c803505620b1c7618ea31d023abc14282a913ba3b3c76482e789260b9c22042c780b23a0402c8ec31d2600d475786bd1da20b1c37f42b180b20ac475d42c788aa0b1a158c0590ad507f664f80131a7103fe69380f38026323a02cc0591cfa016474780f31bfe07f414282a91d8a0ac475b83fd061203fc7638333845228b47fc82bb088e1a4a158c0590ab507f602c8e9f01e639f43618dfe81e7016424140ad883e011202cc03500b20ff416a86f11bf6006c6964059806a01640568eab1cf60a144ee8eb90a721ca475e85c51b8102b62a28059015a0aa42a040ad806a0164079853f0046007c14281fd015a29d4275410f821e29fa0fec72919f103ce00f8d2c80b301642a28e8c80b301640798e9d09660112079c3330a7e007c20c405983fa008c6978e7b022e016407987291b8103ce08b80b120960a2c13d80d107f603cc17a41898ba206220fec03500463aaa05ec523088d01662468493044e3afa01ac0bd03fa00d4749805905623a0202ccea300b211ec6e28525002634d223dc04508563f4476640bd806a3b0c0fe8ebb00b2380c26c8381096a3f0a02cc01b1a6900d602c80351d1202f474782b11ce90ce626484f6817b07f401a8e8d07fa02f43788044806b00d40fe80bd008a0ce423d848900fa3a1418487091d0d122601a8339056310ac32b8a77050a1b04516824904d20d8c1b9899f0562078a23dc035067207f473d842b1d7a01bc0908eb91d7e195c53b86c107ad0ce60fe80bd006a016473b8e9d008a01cc3848ea706123aa205ec035003602f4693842b0d82092432b8a77050a042c51680d3081209a205ec01b00b234aa01ac03500b207f423d8e9f1cfa0ff424180ff011202f469840ff8caa153a05ecdc3008a004c64b80df050a0aa47628a77045228b415880ff1ff20ce476387bf017a1c4c4854089850a0aa40444483803634c223dc56109061312044c089209628e423d84888907006c6958a6f0c1e34ea105d04b091228e202aca6f008900d602c81fd1d3a39ec75b806f05520a1475c8ebf0926082c75e86b900aa2a547608d2f1b8200d446c8ff90561082e1548ebf050a192c53f8a2d04520aec697801b05623fe476087bf13e101660fe820b00b23a341fe820f08563a546948e750026006c037852500e63a446df8e97078208cc5a083cd08a2310a02cc483041607f402c856d008a15fc0098d268aff083c292857f1b791496215847701621ddc532854b0b1214941cd457f88563f44741456d83fa082c24180590036349a02cc05907fa10ac69b83c1079a1c246218d3b08ee0b3c7d38cf880b30ff4107801b085601144f6856d00b21c246e3456d88561c247e88ed2890707f473d8d2f0036105c026420b8906082c73e44838416120c0fe85619a4e006c262c6fb0089120e10581fd1cf5082e0fe820b1d1a3a3c1fe86f11bee006c694420b890607f475b84c507fa34c42cc8eb70036011416683c10322086427d83cd038209ac0cf839702a2082c7f844c58d7a3b1a241c59903fa120c1fe84c5047a154c3788045003634e22a9c5990926060c58d44c589060ff40fe890d07fa13142a7c7bf0789131600d8d3a890716640fe84831d7a131411e8ebf03d2114422c8d2f1886370400d83ef07e2151a262c6bd1d81120e13e81fd1d820b3c2418ebf13aa0292241c2cf13e2183c3df801b1a5d07f62b5855303fa0cce00f8d2a83fb07f429f84830657) (q (ReplayFast.packedGroup 6 0x8761c0842b03860b4410f8fab043908d61048062844f376c041801318ed04260098108843b3d442158f34838b00041de821c83870d447ab41099eaa32fc0418f3881a3007400083bd00b226cc135801b008a19bc10c40cd89ba0c42000c01f01a20074053801f019a101c084801b008a1b4c15f8f4317aa000479e827d1e8208c4541838d1f5640bc18f826d0a160af41b24109819a029c203801f1d7e016475c8a9b0a7a05642f782ff0bd1033600f80cd01a33a74113801d1e45033600f80cd13660074135801300360114591846a819b007402c8351003e029c02c828d1e8216ec0688ddd04b61d22053c01d014e032408480cd03863c9474f8a9b02b2004c83b8cc483870334084828d1d1e2a6c0ac83fb05963d22066c109019a070c79283ad0665070e0e18109003e0a347a38f3b063a160405341c38212033400f82991e4a3d8c7b881c31eba020c19941c39ec63dc41fe8f7517fa2fec05380130b3233140d280e91ee63e741e082c90a0a0f341e88237046a006c1cb818d008a0e9c0e281c309a6301424787988533042400f828d1e8e3cec14c831d9e66020c0098cb6853304241468f4b003e3cec7a383fd014e173c06686d30b320c747a482311f3a0f041e6813d033e181c7f886f70c622a0c1ed902f0c2a1aec14c428d803e087600d851281d31c1c32389eb20ee087415d8159038203a40a84109803e0a341a783f915d2006c022840902123c8a204c0130036011454d8159044e136483b89ab19990fee053864702510fe61a7828d014e0fe474d831d1d4a16dc5748ea687f326cc1358599186e07947528ea70e7601bc750435b9f8a01121a7c34f003e0cda1a7c28d019a007c79182278026089a146c01f051a0cde00d80ac863b09f4053424385ba0d6c121835e81a303442d5867485571c342bc428d803e029c18e864d0da20a3479882ab0712277c2e042ab88aa0aaa18ec01f014e0a347a18493063a029c00d801304fa3d040f4859908a211641cd86171bb90c76798827d14ce3d02146c01f051a006c0538045057f0b34009827d1f5627ac66f428d803e033457480cd051a3a3474b84930036271c022428d936609ac00d8fb30089048e091828d040907f62498856814f007418e801b014e007c02281fd066e0afc1fc834f1e8e087c79d434f87f2004c1a743f9866e3d3400981a919d90cde19b8013153605644d9826b07f20fec5918f2487f709ac1699077043233121fccf4d20ee33b219bc01307f20cdc1a78cb71e8e020c79d43f9866e0d3c7998f2505a23eac01e8f48869f0e0c66d821f19cd0cde7a68ced03be3dda18ec01b014e007c02280cd003a26cc13582851d8e3a3c16982191d3d0c461a784ae856b0a4425e4227875a330a063c2cf13d5029e053801b003e031c02282bf134a0aa40098227056a1c047a1860f1ea50ad615482b507061c043078cf2856b0b4c38089eb19c1089e19b822709b208b41fc422799c606a61799076818f029c15f80cc80cb01940d440a7803a0c4400d82b5003e004c05381db1366011413580c716463c8c0528109845a3cb2063c01f008a26cc13580c707062ba43808ccc818f0b4c10c40a780360ad400f80130622029c02280c71e52183c79140c7818e02940298227091a2882063c3411e7e01ec7a140a7808a029c0638383043e3322063c2d313d6330a053ca2105a6136c063848d0212102c0534311803a006c00f8311066e38ba188c01b003e0c444d9804504d62ba47d98f6d045a3e02188c0450a263db437d8f7c856b007418882b485e30f343ea42b580360ad41788e970e0237da178c01b056a007c06689b3008a09ac38090751d4d0ad670480591366007c76089c709260a4476a4171834a2872007c2b514da05c4007876d097e0eea0fec01d003e006c17882a9008a0c740fe8e8f1bbe3d3420d8f2483fb007c18e801b03f90cce0098cc4863b006c00f82f1008a0aa418e8311066e0ccc1a0c5e113d90cde20f8f44863b007c00d82f10622011418e841f05520cdc35e8de6866f0e0c00985bb19850c76154841f1eda16ec6f7431195d20332178c01b003e0c44022831d1d1e3cec6ef8f4d043e3d1c4d9828505e10c7600f801b062207f60228337063a0d044d981fd002609ac1c19075050a33120fec26b050a07f47bb43418682004c10f838319cd0d066f882671eee0b343b1431d9f160b4c18e828515110cde06689b304d60a1476390751d3d0c4600d801f06220cdc02283fb13660d041168de30b760a1479643fb868208b47a9860f1eb10d067a187011e890cde188801b1bee3a5c3808e988623007c00d833706820afc00f801b066e0d041888045045a0fec3078383002633ca1fdc4d907f33e747c94311809a0c447c88ded09b615bc1f68f8e86231c046f786c10622004c67181e9034a11448048f9686830d044d9804504d6107c7d98f6b0e023db21a0c0ad009a0d0433f8f6b1ece1a7c7b6434186823e4420d8dec8683124c5108def045e004c1648ce2866f006c00f8045083e3b043808ebe866737742dd8f22863b3e2c6f58f63045e15da188cf911f0a14ac6f743098e4e2392178c5bb1e490b1e18882f483fb16ec6f890751bbd07862cc851c8317182c02c4043850a2a040f083f90086088208fc317031503fe26c8fb880b307f402c811f01fe00d400b83fd0f5a) (ReplayFast.packedGroup 6 0x35fa0c6c27d0a0504266ba8d17021235fc0b98d53004a0d046b94173882e345a084c1091ae9056e00c8c628213107c6b980251aa60b347d5827d1af5039e0ba89dd189212c40738591055a070419d83a7033e06dc4e9818d196d02a64ef810680d701bc035871902b6359c074821100d616640ad8d67021216fc6b7806f1ad21c640748d650a7a35c43598d6d0faa0f340548c4306aa0d9a084c06b00de056c6b3871901d235944f08109008a0054010842b18c2354416483c106aa0f342a1410993da1c246b840e9821203a20adc06b02b605cc108c045004235440e8c01504d905ce20f8d6482b71c64037801905da18441f1802518c2021c6a881a508a207a4139406b80d605cc035842b025601ac0ad81c9002e14941aa4183804a0a640e4415b80d6056c0b9c015004210ac1a88c6d1aba031c0b9415b82b60ef4035804508560d446ce83fd13da05ce3848da482b701ac0ad80150042008c2158c651aaa0fa46c3415b80de01ac38c80e9008a056c6c385b30b76340a0adc7090916362a095c3511a42048e1a884171ab90426176861107c6021c1f3817281d30cac21582ed0c220f8c09180870a3e1c3c18d836d025501ae08483bd00d603a42e6803b1aae105c02283ad0a2900ee0108bcd03a605640e4852f045600ec68240e980de060c6ab8d8f07fa0ef40ad8045002a319c33082c9018e157c1188d9501d236420c1cd8f07fa01bc1de829f02b736342cc89ed078236541e6823d18860c2c6c98451071a3642035c10903a2166405680210c1601bc2dd8351068e08ac03584150d7a3f0c10884cd030630dc2be8d9b164a0aac6d3907709261a640ad829a830716646d28d09047a15540c18da280d70bfc67e80b100d502b61de80ac83a3042403781d10b3200841468fc309ae0acc1fe83a31b4210f400a845118d609f42aa81a50d090ace2cc8fc309ae0f041e6862f074e1724159823d0b760d44180877d1b490ace6d3830b002a368c1f48c6e851b16646ad83fd0e4a35847ca823d079a357c089862e83a316641de835a82130424011801518ca00846aa80c705920bbc6c582311a06173c1598d868213042400c8045002e105c6aa41098212346c6c08c6703a200946ab82cd018e3eac6ca8c371b21074603780251aae0a940638d9103a23652084c311021200942cc83e3188611441468c591a26031c692823d03d2348a146c3e3188611443088a0d0b760a340f4830086230c44084c04518ca166418e8d03007a04246c3431d8836362c11e827d1b122c9c6c3431180de00941888c591a26031c1648d2504620744690431187c60094188877d082e317c0848d5c86230f8c6218451004a01bc1878311045e28346864311853a31c41648d60851b0f8c621845105190c3e38c82ed0c220f8c09181d1010e1c2c81142278b2e1acc11343098b7633f211dc53d0cf208ea180cd0d0b02342a17fc0211ab90b762c3858b08e50b2e07d858c8567191c0ea847f0b3a097c5e1870705650afe633807b18dd045608a904a857b018c23c80cf14c903f6532854b01fa28ea10ec0210439001600284348557005463842998462361a146c43f08fa1324201427395220a446b7426d875a3182130c6470929041e0ba810684b7114421d837b0ab908de35b80e6844f08f422241fb8e3e0c3c0fd84470e7207320fdc5cf055507e616e81cc83d7005402241db86e6078a0e8c7190e0e048a0e2c8a50561070e0588637090d042605880290cb208c40f583010ab103461b687cc814b09cc05240a988ee16cc2b24081814e0004039c01f00e501a65748001803a01a405380d10ca60204796800103b62a6c29e85a7189205647908f27075641143114081814e004c03480d10002076c54d853d18920564040907703fd02063298ea71d421acc2d38ea505fe3a6a000c001014e004c03480d100361c2432984070b9e07147ce84c91f420ac413786db016207e41304069814e0344000806903b626cc54d826b02b2004c00d80810a5e0ef40228fb3042a08c432980a904fa3cdc1db8cba81531b4c2928520810331241de8045082e3a44648808109823a2a040cc370a4a02a2034c0d10002029c009801b00d20ef40228035010204247a78cb909821c2479a4109854a0b344f5827d19e10206329806f13ba09ac7d98cb9076e3cd2034c3bd014e006c02280350ca63e742648fa1089a123425b8451180a0e9c20b81090102089c0e881fb00d21792084c42b1f9a1082068c01d021200041de80d1014e070c11b81db13662a6c00d826b02b20114009825b1e5e3cb479389ed07ee143435987110891096e12d82d30199096e83b8cce846f070c0848001077a0344053801b008a004c12d8237038a087c7bd8f610982333a11bc3bd094608da12dcf2f043e3ca211bc3bd008a08dc7be8383199108de1de8045043e333c7bf82c90a4a058c24041c59ef233242608f5e8387042400083bd01a2029c7548ea71d4201644d98a9b003609ac0ac804509ba1acc75283c513220e748224109989600041de80d10212006c02284dd1f3a0c24794410981a200047be801300de333c0418f6081a300740e28109136609ac0688001077a029c00d80450d66086416881c2843b08c414e80448213000406883bd014e07142dd801b008a087408482d109ba087c3ea86e11f56031479a83d50e65))))) (q (q (q (ReplayFast.packedGroup 6 0x1960328d5480ab001c04e8d89083e015204ec00714de16640f4845107360fc40134087800e021c32882870202055c0aa81e302b20cd42d68222810f008c04383e3188611440f48da7141a348a043c06f000e0224187407b80de001c010807b004a01140e3841f1b121c046c540659b0a01946c5407b850e1b9c070809c80d704cc003405f82ae006400386c107c60784218842707960bb408e901d02ce2762021c00715020a141af8523022a010a020c0c9000f003c695800f00f634a4020800f00b2017c29e80071a5e01ac20386b31a6620dc07d83d518b5017e0078d3100be34a4020800f1a62003c035827d0c1234da035c00f00d634ec007807b0d7a34a2035c00f1a5a01ac69880590ca6169a03dc00f000e01640108925008a09ac03d8b231a7501ee00782db00b101ae007806f1a66017c6948041001e016461b81031a6e34e40f4825b1355017e007800700b2008402285311a72124c51082db1a75001e00780251a520104003800f00b200940358d310ca613cc02f844f1a721234203827d1a66061c69b406b800e003c02c827d1a6e0ca422a85a8800f003c0128d29000e010635e8d3a800f003c696800f00b216640f287190baa01bc176861107c6008c043806b0ad2139c28f852900820f2c102800702a501ae0d883b080771c64074400f801e01ac6a8803b1ae202946b2807b03a2011203dc21f05a603346b5406b8076003c6b8806b1ac602946b2829f09ba40dc03d40a5804a35446b880a503a23452052c2d313d60064630400f801e00ec05e80c100d602940738015017210e42dd80f101ea1acc05480eb18be13046ac40f58182003c01d80bd00d60294073801501e216ec05c843901ea03ae07586bd18e103d66ad808318bd03c66aa83ad18c9039e02280e70d66048a052cd7f1aa605cc00a80a4818302f401d800f00d603042e98b9b053e03c41a88d9d1b0e087c6d240f18152060a060cd7f0ba62e6c10e8d7a817b003c01285d11736008c09540a5818e318a01dc03b001e01ac6b180a51aa2194c1d68c610b9e09f416540a5818235ac0128d65010601ee00b8c608077003c01d807b056e14f202fc71f0a7a194c01184f30eb6265411d84a913ba017a03dc07b001e00ec29e865300d6029405e812901f607fc078905908a20eb42fd8d5481e303ec01340bd8a7a175432984f30eb6265425b876f02da187c2018401010a147c2c986ed0136276c0ab407b801e00ec29e82b700d6003c01d853d1afa02946a9841700f60d442f540a585b600ee035800f007602f482c845100460054203899b014902f6010807b017a35f203dd05908a2101c1138d77071a35ea01dc00f00f6011401d80e7882e048c0738d5b046a3552073c417061100ee03d806b001e00ec329841d001e005c09681ff076e0ffa052cd971b06020c634407b80d6003c01d80250bb613cc3298995003201ec4ee8c4913fe0bac37a407b8bb6194c4ca875b0c7613cc03d80a509520c1c54840a584de1e7c095407b8eb611444cd8d58807735e468b803b1ae616ec1a88d01046a35ea01dc03b004a354a01dc2cd13d6056a007c1090076003c6b3807b1ae200846a880a51aca119c28487291ade318467f89df038603d46b482af14c9029600c826c80f7003c6b3803b0212029403d817513ba09ac4ef8d6f092608dc34b407b801e00ec0848d67014a17543e88637039a01ec38f864d052209844d3407b9ade16dc03d40a59ad6008c16a8d64801f00ec0848021001e02946ca86bd1aad029601080a513be008c4ee826b01ce41d41d682aa81cf35546b084671abd02962dd80e7014a03c41a383ad04561af437f82c518e103c60c68d591336114415a40a5814a33f2073c0230b7607641a383ad0456084407880a58d7a3432007c03b014a0084084806b004605bc6c080e700d6042401d80a5004605bc6c6899b0b761144682827d001e15c20b7c1c913be2774135816f0b7617540e081f90152191c10c83ad057600540fe8c6e83f300846af81e913560d4422884c91aba09541b741c19a1616dc0e041c98baa00840e4800f03f209cc38f864d0dde1c1c0fd427383b20eb400a821083f30b8c0fc421198d231941738c6e83b335546ac82e71abd07262dd8351038309f468440a5807604240528023039200840e083ad002a09cc16a8c64814b00ec0848023014a07266c78d8107fa1eb400a8c66814b042401d802304fa02920e0cd5b05aa3552052c3511b3a0b546c3403b821200ec05240c1804a2f346b28175002e35a42608c60814b34546b380a51ae2136c20f8fbb0e0235946b681891add02966b3860900f709f46b6403b80f607040528d950d7a355c2ec803a814b02940608044814b009400c80a51a260eb462c40a58b76105c0e480a519f907266b087011abd060e0e48231002e060c63684c11b3101ee08481c100f601140608d8f1b021f1c7ce40c1883e362c20d829d141a0764681407b80f6346c6ca82d104323eac1358d91083627746828d8d0182266a03dc01904220094139807b1a2631640638d2480f717442cb874700f60b344f582bf18e101ee6b0807b1abd09ce6ad8da1018e31aa108c019004a18246ae8da5018e31b20e0c1c1008a084413e8516842309f41a8841f1b0d0706012827d025506366ac85391ab904260358d63021200846a9818d0d7a) (ReplayFast.packedGroup 6 0xb0a004c037000e002413e8d4a801300dc003865300aa178c62e80151a22005c69e83810cb20a940188d3f023a02cc0db806d08a2266c1c48d47073e1dbc00481c480db173c1de8037000e194c226844b099213942768497078a0d3417d83f700ce01b41bf863f086d00de32983790e12350401b845120b2113468884e50b360b6413e8d3f1a9611845358cfb1a7a02c400b854a806f0de401b8d4307120e2c1d383ab07aa351c0818c5c806f166c0b68379004a0cac6a080eb09e6176c0a48037001a0ac20b6c3790eb611441958d4102fa0b0a0b5c1690295059e166877082b709f43d4406980d2049403241578caa04740948390826f09ec09b406980d2001a0aac2a705ed03f605880fd0f7502ce1b182770166155a0a9c6570edd053e0c58e8080af05940b483a1179a005c03d8aa302aa073c0ca819905ea2a9418b84911fe900b6329802d07261132016c653089a3e841e48056805700ac01689ba826f0a2c1c8413386f201aa096c0231a2103460d2802920ee04f40ac822b01a21562042c01f1a9d00361c0875b0ca6006400f899509e612dc29e876f02da187c2018401010a1c2c37686f30c3a18143aa830d001a06fa01dc3e30d0e00ea095c0651ce902de05b87cc824f0134089c01b1a8503ee0108d3c817f0e3c4fc40a38756124c21e845308820e940a78386809700746a5403181f63502007c0bf006225fc0074031822600c40128110806304b405f804b014616641fe85dd077a04c401886f1053d028e09383bd0262005c01080450df63bdc0418caa809704b405f804b077a04c437d829e8097174c0958599006300c402580a2825704ac7808f150a5a21341578f18825704c41de821f053d049e104805c817f02fc09880010227007469f40bf8262000405f801d1a9902fe0128131000204ac093812d022202fc2ee82dd003a353c3078d44817f0ff400e80bf1a9616cc0ea81131a8902fe1188a83027a09ac0cf8021017d049e093812d803a3522093c1270aa60442093c1110ba600c601880a3803a3512018c12d07fa04c47ca83c50992049c1ee8215042e04f413582bb033e00c4010801d033a028c4e48cfa825b005c192412b82620004012812b1e0e3bec2f18017195d04ae0988001025600746a0412b802e04c4000812b01060c92095c001022300746a1406182f6094a002c5a100c206ec03c83f10222173c0024129847e079c112411b8b36046c58181b30179048e1228b16823b0b841408ff6823708fc4df41198b422ae41dc8148817b166c05e41158b421dfa087c4dd07860f34084c099033e15ea083c22b0c49040e0be874f207d040624e84ba809f0a0c24d804e81eb0a0408540f188a20f8c1cd40eb89e6017206ac01900ba127c07580d508c503ae02e884d093e0cc4830409f81620a3c3e68119013d03a60be84b081cf0b3c53440e585020bd2070c2971b050336329820c8193092c0cb40c187aa07fa05fc0b1014602fa05ec39102360bd205dc1af207d012600a8048816b0e440bc40af8b320922054c5890eed025e0218719012d029e1f583af0c5d02962d0817d01690276535804c811f1684392404f809e1e72044c0af000d021e299807c80ff0074003407b83ea001a037c0651cf9003e098800e80d7020400340018002001a020c13100810196053800680ab001c69340438b320fbc23e839a805f10f4047848d0325001e0038043005d001e020800700aa04946984055800e0aa4020800700aa34b469c87d1050a03dc08785b71a6d00be02a8041000e34c40178d2f00ca34ec26b82850fa202ec0878d37011215bc67c4065838e001a02fc4d70add00be0118055000e0a1436087d1017602240aa8157021e00bc051405580820162027c97502d61972023cfdb008d01060208043824a001a020c007008601046c08285009e363c492815502ae04dc6ab404f8552364c14283fd009e3654543861a809f0a1432a8a7501c20aec0278d568083001c020805500be019403782a909ae0a143918fbb1a1617146d1406588ce16dc032405f8086001c0208d8b050a0aa46c4805f1aaa158c38081eb18c9017e010806a80870154003805f008601ec1548d9280f700946ab807f050a1f4405d8019021e01ea03fc5d70d121d14083407b875a339467483ab05e6411202fc055000e010c133805e80df0aa46d3406587da369202fc05f0552080c6af405f8b6e0a143e882030176043c6ae404f809e0642021c0250085015602a8d7500be01546b9806f1af20194003406f800e0ff430786f11afe29bc68b406b8e02011202fc0551aea0154003805f055235f202fc00700be0196142820302ae055409b8d5280bf001c0648d7f092635e4336805f04d6354c2b1815a80bf1c040108d1680ab0154003805f0b623644142808902aa0cf4682405f80be355c0038d8f00ca36040358d95043e346c00a81a918cd01ae037805f000e1954142808914de29dc7fc8a2d004e111c03f879503b609a2032c0190046198468d806501323652032c01901ca319a02fc0070042080c0358d8f1b2a346c10f80251b01015600380550406169c2d8865500be099c6b08d551aba022426b856f19f9017e003820300de173400382850fa2017a02ac00700f60aa4043805500ca369c6cf860f1b11019604380550b32001c249806503d2288c2288b1b1b41)) (q (ReplayFast.packedGroup 6 0x3c2c2de82c11b9e001454a804d091a034c3d9400b9e061a2439d8b2704d6373c51c80b10496002c2428a0e827f04fc0088f08827f3bd4782813f1e06195c03e8f0b0756260c82283851b9d04fe77a85391e09035e0088f090b42195c03e80d6800b3c2405c80051e1a04fc78186a50add00163848f0900e23c0c22c800519523eb411582331572055c775413f9e120a8408286a31dd504b60b18114823b05c408ac01d1db5041e22b8ef51dd6192c0b885c31db5041678286570b320f1c228807d1e162d04115823906e239ea080c99b1e0903ee1248dce81e3044476d40ed803a003206cc01b0019035e1b883d71e150356009800c8153101477540919dee0eac787406784fe08a2017c59b0d4100360068d450122350c0548d4101aa34fc06b8d4f01b2019c22a81e91a9a00bc16a8d4881b303b406bc00d1a8a024417e8d4281ab02a46a0800d1a8a035406c8cfb0122350c06b80ed84fa353a06cc0a91a8202446a1800d1a8a115c08380911a8600346a280a91a82115c06c83691a2103660548d41001a351422b82e901b2019c26f8ada81b302a46a0800d0c123512054c00d1a8a02446a180a91a9e135c01c859d01b102a613e803980ce00e4048c00d1a8a02446a780a91a8203b402a859b004600946888d3d09b629ac7dd810481db02446a78023004a00646888d3d07063172054c023001a35140488d4f0b3202a40338d1109b628342b7845119f60f941cd83e10a8d02a62ce80f1001a35140488d4f141a04b2048c0a9004600946888d3d01da1684535809081db008c688801918ba009469e80a91a8203b40cf859b14d6053469f822b0496093467d862500cd03b6006818f09f60aec69f905d14a6004467d87a90e6d024669f8091022902a600c8c5d015234fc02a8023004a34440ef8d3c8153024402a8023001a35146a681151a8202a4080409181f601540488025045634f416480ec81f703ec1b08067001a35140118d110b4200640648c5d19f6116425c8fac81f700346a28d410312035201ccd43001a351408e8cfb027e353c26b80391a2203ec3078d48807300e40068d450cb211041b48b79091a114451c80b10336160a07dc00d1a8a135c01c85a70ca234fc2f880fa827f047467d8581007104760068d451a862c9c02f8d4d0b02353a08acd4d001a3514249836100ce00e454a8cfa81b300347e18d44807300346a28d4d092600e46a3873b04d6047408a8d43138e344405880d90bca0054306411d801a0ecc1054115807202c406c85e50b2610bc07740399a9a00e46a0800d0b6e351201cc687076a00e42f280b10be9041e4e58d4e820b34fc00880668207287c04841018a5633ea076c01918b9035e0068d450be6119c6a640d58c12019a068c58f0cae1dfa059c00d050a2cdc003406780ce02cc0328d4a816702cc2d28d4a80cf02cc0688d6d00ce16846a5803f86e2051457c81690f2a00fc19340d1841e00246d280b31a96001c0b485a101ce27e40f689a906ee35740d6807b80f6098a059c0b31a96140400340b39a96001c0598d911b46124c6bd8b21163a05a409a8d9903d2114413880a30e9615d40588a651b0e15cc04983150032008c082405780ae001a059cd7b00ce352c0b481351b320e841d5838908a2112c24b81470775019e0038d4a801b02cc32b806700aa003406881151a81034600680b30046344403380550b36014467d801918ba00441b881071a9502ce69f80b300460032059c06700aa0034688859b004a29ac69e4067801a00246a780670cae192469f8d4b04620a740964067801a17440598067001a08e467d80230151019e00685d100ce02ce5cd8d4a80cf00342e88037027605647f1806681530064058802518ba034469e40679a82351c24c86db19f500de01d800d806e344400a800d1a7e195c0338d41006e34442cc8719078e11a42378101069900360598d4b006e34440048d4f041e003467d8233004215dc69e400d80ce35040598d4b006e34440068d4d08ee30c46a380a9074e411405881590aaa28cc0f640a988ee0e6408680a880cf02cc6a580371a22350c033865701aa31741ea89d3106e103c1c583a71a8e33ec2288bbb02fa155206ac037002a3442059c0b308563502059c64900cf00dc6888d43002a0efa01bcd43006e34fc033862d19f602cc6a086570012353c26e8b01076e31743ea83c5002e0f4c1cf8d3d07120b4c0c8845d095902ce2158067806e34fc0048d4f1a8613746a580671f3a054c6a44067806e34fc32b80b91a8600346a680091a9e351c036806719f6146c6a083ab01070e14822406789ba3e746a487d5079a12640338d4080db0aec076810b045609ac81786d703e1019e03884dd0dc211c437b8c5d0b9a16643038005033e40d402a40379a8600246a7803700ce1acc6a5406785a213747d580550faa1b842cd83cd0dee039c3dc8d3c806f350c03389ec806340fc0cf866a801b00340048031006e163c20885d1109a017406a801501ae4182018c00d1a823174018800d1a82193c3b7858f082235242e880831a8500de0068d41006304fc6a3400d8c9e00ec38c85990b7e350c1e38d4908d211bc7ce83390699002601b800700121c246a04009806e001c0048d43132a1274075802509e6176c1c081bd001a103421284290bca0ac2004c037000e0024426845103ee) (ReplayFast.packedGroup 6 0x17b400d817702b600aa049c5cf005a02a42cd8065013e297481e82a70b2e09a408f83130042008c32a82e90c0a0df421182c10436006c0ee80928153173c52e903d054e008c16c809f023e0054052831304fa09a2052c6070c0210b44c6409f8b9e297481e82a70caa0ba456d86f50de6149c385870d04d2166c3ed804b85d2036c2a6869b05821cb2016c65505d2032c27a802d0de500e6215804b0cae169c6ea803b000a0ff43848dd90cb200e44f6801b1b5500de76b8709013e0f34779803700361f54706409f885600e4779801b02123832049c5d50c5502362d18ed9093216dc1d58dc901063b72030c09f0097018406c8e1900963bf40498f1b0a7a3c7c00680131962007c1a5800480c3029427f404b814a3a0c2d080931e36012c0f28f1d011a3c4c0308b79000a07a41f18b70811b1c24025c08d1e260184025804d000a0294741807919623c7c77182d309ba02a47dc8dd68153013400280a51d060bc454c408d814a023474140a5812e02940548f1300963b8c006801b1c32004c3848cb107063c7a054c41f00c1029677e800d0026178c65840938126027e7898061001a007c20f80048127024c06a8cb08127012c771806101263a0c0d2835309f63bba030c0610019027601180048127024c04bc04d0009024e00680931dfa3e541ea80968127024c04e87091e250276006801f000a2de40304097802632c2049c00d0126025600f80048127003478f801b043e3862046c04d000a023c78f406180363862026c01f0019002e0118e12800b002c78180050ca6195c3248f0d1dd6035465480271cf602540638ef51db60084082402781aa002c78180050c9e3c2c3248f090ca616242c580bb01ea3c1476d86b9035e03e2002c0271dd6024c0028ef500163c0c01380af1dd500160138eeb00163c0c00280fb1cf5009e093802701aa32a2013c0271e1202340058f03005203f407840278cb2009c77a80951cf6035c006402780163c0c1ba8dcf04660a743848f0c8017013477a800b1dd6009c05d81071cf5009e0268ef500c2013477a800b1dd6025c73d802700423b6c00a83e91951025e0058eeb009a3bd4782809d013e08541358451012e373c530904b147229942c284a4813f114408683a70456197c05f409d813a07a4785409d887e10e404e81130d49027602685811de9025e0058eeb046613c42b78ac308b22a543338669042e3c2c135848d0d6e1b640718f0c8017002c049ce7b000b02ec002400b809a3bd404e804d1dea002c6e78f0908b208e40f48f0b0ca2199c21e86b7091a0a24358408d813a3bd2030c09d1e1101360498061017639ec04a80a5009a027c04b82e91e1a1ca46e780d50119025e03080bb1cf6025404b8092813f018405d8e7b012a024c052804d05ca025e19080a88127018405d80971cf5023676d80d3017639ec4f58ca880c3044473d810108aa3c240088eeb022239ec78280610756179c6e780b104ba20cc3a98093011a067c76d845101860c6427d81e9009a3c2c00a809e8223025c04a8f051336114422b83031b9d02ee0888705017632a2088d03f0e0a06bc08840bb81763c24781860905423bd205dc029013a3bd405d8edb01ea3c0c0be853701531ca46e7409d8b3a02a473d80111dd6003400e801b013a3b6a088c0f51db502a621580a91b9e002c775810781b2009a054c107045e009c0888ca9004202a2088c015004d041e78180d902223b6c08a8107002e32a208acf0304fa1a9421f411182223baa082c0271dd603ec0828edb0223035408841058016373c7818f0908b207a4785856f08861a92013c04d0172041408a8edb007a01346e780d5004d04561078f03001e176412f8c371e161a944d540b9822a11d427e80b8822b013407d8eeb020b3c2415280f081f7002c2158dcf1e12041418280b981f603c2013cca9004e077c7754027817232a40d28185004e04f40c7812d025e3c22088cca90016373c0b18f09034a0b2411589970f9503ee65480fd1dea16640888f09001a006c02681df1dd6058c07d411181fa10ac77a40fd81ea39ec057809681eb03d4775859b14d6049a07ac005030a40fc0f9819f036a03f47758357031e0aec07a40fda07e067c27d812681f303e408c8ef481f30eac1c7814881af007476d80cf8b3629aa054c2c91db5025e04b8f0301aa32a400680a9034a0452054c7291b9e02c437f84510d89025e06a8ca9019e02a404b813c819f02540318479016229940498315147502be04a864901aa32a408e800c812b025406a8ca9012f069407840959e1202547818455071202bc1d383450271025678480af027a08c47758095012e3c12057cf091b9e40d47848dcf08c20e241d4838b047204ec33381ef033e0f34230899b1e0a0a8c0b0877b0f4e0f7c37b850f07b2163c0d2871d0c0d029606a80b90e52373c058824f0d920c8204bc657010e02c43af8097074e06045dd855105ae28b412380f901fa1b1c27c409780163bd432b838908a203542268a65019e03f204ac00b1dea18b478486570b460eac04386db0d5a3c2a005c00b015e3c0a005c0951e1610e400540958ca20dd40058f0b0512025a005cf030926025478480d51952044476d80a51e0a264413586890016057a052c0a5076a39ec1a2907681a70aec16783211dd50016782813f01ae00447818f090016))) (q (q (ReplayFast.packedGroup 6 0x3c09880810081003e00785a500d5003e01d8005004600b400682a1000201e42158029007600142cc8017001e006c2e684110a76039c70584dd02ce0f0c1e684710a863722016c03b000a008c000802900aa01ec009801b059e323c022818f09ba08043ea4023802e00dc73b40018ca61b442e786530f420002004c59b02d200b2000c00100ae39e4004805700aa00043298059012a1dbc1ea802280af015c004800100c6017407584c9206e0012031c0010012015c0318653076e001404a84f3132a06f4158849d081a10a421285e480c7015c00080030ca61dbc03180451c2a266c228875a80c7000413e80610ca61dbc02b8009076e001431a84f3037a1d6c042840108a209d41c483ab1ba5015e004801700023b640d280031c1e09f403082a51dd2063c19182c88013173c329858d03fe004c0044001800e01cc000865306b9014e0028ee9206e004c652403181ce3b62016c1491352052c09b801d82a2026c0298154801f007400b800f006a03342cd805101ce3b8476c803b000a006c10f8e0a803b005c00780350026007c00285e3195e328c7ca80c1019a0222007c01f041e04c40358017000a02ac0168061003a178c0078ed9045e06946e684fb057a011200ec0ab041e04c40358057041e04c4035802d00c219242cb827d00a200c416787630c5211e400e80628063083c098806b00fd00b6098820f00d602ac0028fab0462003c00980310142083c098806b002e329c6578ca3005a0b3c05a400f826201ac2f1800e8157083c098806b000a00c405080170856004c030853b1f5608c41648ee11dbe3b947ce902f0e121b6402840a180e6028402e84c91f3a0252050c07300ba1324327801f0036004c0028e17195e028481b8efa8143005c77082cd06ea3ee46ea40318156028401880b7801a01fe0268013000a005c2f18ca280630284026801700fe00d405080ab000a40fc018819f00a2194c27d83b70d3901fe050800d014202ac03f8013195e178c04a407f8b460034009809507fa178c1e28ad3159e132405b822f046201fc63a40b7827a04ec10a82170346068414a832e8157028400680ab00b2028400b80b71db23b84343801b003e0f347ca80b8816f02ac02c80a1016e10ac00d801f00c20a9402240b7815601640508efb003e006c0028045054a087c06980608157028400b903f033e003400d82a11c1e13ec76c40a1841e04d4035409b8396075c17a408981ce0142017c149072a00ba03fc06300c101de008806900ee10ac00b8ed91cf219240b88057016501de03b80690c92001400b83b7016601f60098ca280ef18b4034807d0c92001403f80450166165c3b7809b06a6022413e80510026137416983ab18ea2b4c659818f0dc61f544cd83c504ca068438a8535079e11740ae80770189026e034842b0c921dbc261801313a6323a044c013195901fe00d80b280f7005c73a40578026329a012c6d50089008600980b2803b132431c401780fe03b400b8ac902ca00740d584a6803b03b403f8165002e2b24010814d04b2129a00bc021016e01fc07681a7002e00740b589b500f5008603f85950b3e03b400e85a10b12161c05b8165004a005c01080d703a6073c0ca80db011205a45528057166e08ac135809b0156124405082151bce3d947b48f5b0d9a3daa055c0ab0685028610a80a081b71624076807f02ca051409182f481af01fc55180ec816f005c01080ed00fe035c05b81ab154902de03f80d7016e03b40b284a6816f0dac05b40d781da01fc0b2825104ae035c17a40a193c20f1405086811c7d035e25080ec80ff01fc07640d384fa0142065c72500a102ee0098cb2810b15cc226844f08da116a00ac0151955014605d8029818610ac0068061003a004c7738cb500a23a1c01481631bb1014604280050b420142061cf15010a0014006801b083e387205dcf010176021405fc5e3000902ee06a8cb4816b0ff43d68013196902be2c780b480a30034009801b003a32d470e8ee7015e29ac779837100a2195c1158dd90daa0f1a057c41f1e2900a6014804308ee003400d85468153146403040a58006383a04fc2cd08e23c52049c56f00c101d62d280648097007c6a0402d8ca60e046598cad075609f403089830a224112001c00301b100ae304802a801f003c1648ed8804720dc73f4003805a000c02583790045012e00185cf0b12166c2fc8065000213d482486f30dda1aac07b8242805b000c016859b00ca000427a805c805b000c57c8022805709f40304023847a0002001c6550da200ac03a82e920ba019400a8a5d04560084049802d005601d4174905d00ca2a840308023000a000c00a8a5d207a08ac01083d5018232ac02586f72061012e32a85cf0de61bbc05285ff067e081c1ab402d805601d4174905d00ca005455080610042008c0028a5d045619542e7809f00960f0c0ff84c90de61bdc818806f0bf600b422884e0813f01940494003805601d4174905d00ca2a8400a8a5d045600842e783cd0006018402580939cf23b641648ca6809701940108023000a2974115865505d20f0c26486f50de6149c02586f701ba40c40378cab005b40c476e81a50065000e011802b002a0df417486550b9e17dc379829309d20d6400185e48057005452e903d054e02a42cd85cf0b2e09a41898315005a019417c81ff0126) (ReplayFast.packedGroup 6 0x5c000859b031e067c0a6824b01ce3bb2011c01700020bf41de86d31c261a943ea82d3130a239404c89ed079a1b84309819f0b361bdc37e8f10803b015400d800100ca150400080651bea000420f806e802f005c000800702560de400e8023000a178c03e800c80470de4026401d8002008c0038e8f1dba069c000800700463a3c79985a11dba3c940b5822b136a05a410a826b003a355a011c0230052001c745845f1db100a601180070cf9008e000800700461684095402380460096010800c8047008400f801b000a3f147054007800204c403280070046000c02882fd0139001e0008007002e0092011c001000e005c0118025804a3b72011c02d026202b2003c00d005204c413c8029000a107c000802f0002005c76e81a5041e040c0118006805f03546554025804a00b60028029803e001a012c02500023bb400083bd0262035465580070bc63bdc00d8045054a0d24030822f007a3742012c3bd0262107c13c8006801f107c706400980020024032801f000a0cdc0114009801e008c00f8009000a00a45d48ef1175a00b40128ee8805b006c5bc8e0c805300440308029005a006c5bc8e1a805b14e477f40298022018424985b7164e271c023801b02fe36aa012c2d50145003e011801f0052003c2838025026a3de400d8e370df63d92007c0290046007c002800f00360a842d08fc51c29003e00f80050052008c00780bb1dfe00b4778400f8026003c6528ca7002216dc030400f8002124c0178ee9138e3834284800e805f124c00880610b6e3be43b38a951b9900b600880a88053000400f8065000a008c014801b008a13644d5800100ca084c78b40298002007c0328005005202ec2f18efe80530004032801f000a008c20f804500020194011801f000a000c23380508047007c000801300463bb47ba8f63198a01940b48507026a3dc47b7801b07fa38d44f68f770f5a3d744fc822b00520f34530845104fa2d047b94029800201947b185071f2a3dc2011c0010026008c0128cab017e3bda012c001034e0192011c1c70002006c00980170046069c0028edd1c26043c02840238002005c032806f008a3b74655838300a100860008074801f000c061400780820032000c029000e003c01b8077004a00840a7803b00020d4c0098cae800300dc00283fd0076008400080df00a100860078011000f00fc018802100460de400b8035000e00e401b802f001e195c000804f19a23364669821f0059013e0128353001d00c60188023804200dc01780250072003c32b800100a201840028eff194e05c473c804f1df617340a980231df1013e000800f00a2087c05980478036383a01cc00f024a003c32b83750b32008401b802500020144030800500a60dc41e3822b007211440238059009e1194150805680b300842cc800f0cae014c1b883c7011611441ba8039045604a401b800500c2016c02c853a80b7003c32b8599078e11bc2348371048a029c057834d09760b7c27783f4808f1664007865700a60dc41e3845106ea00e41158037000a01843058153008e0166000800f004a014405984650036015e70d8b411c29014e0078037000a008400080510166014c29d81530036013a029c00f0cae009400280b3000201441ba81711b7a006c2328044808f008401b800f0a76054c657403b8166003a017c00f007600a4010802f001e195c1d585a30702009403080fd09320edc63a808319650086010800e805f00bc0078153008e049400786570002014400283b70166006c009804f995e087c63e404781a2003a017c02f006f00ec007402f801e009432b802f000a03840b883791d7100be007802f00520084656402d805a0112017c241001d009600780370cae00bc012803f810e003a012c017001e00dc0a98edf004a195c772808d00c201dc01dc01f016500de0008017006e011c0288ee1007e00ea023c00f0166005c32b8001034e0a140168059145a011c0854037802e00dc00786570002013c0908f590166004c0168cbd1c5a0d2c00f8f42809f005c007805b1dc900fe007848d12ea11445158036807700dc00780170cda09ac059810b00260aec65189f109921eec228838b07aa025201bc025001e005c0928ed8804b003c32b80170b32009401b85a7006a00fc0074037801e195c2cc8017004a39d41e3846908de11441b88245045604a42158061017a0a8438c8edf069a2d040278ee4804b10ac007865706ea166400b81310166004c01b803b00c237246518239003600941e34037801e02cc098865706ea10ac000801700360a141f94031801e195c017c32d00d100b60168a77050a045c0aa8a2d058d00b616f8066805304940074023804601b47d240238b3600ba007c1330052008c007804d005a01540028e790bc603ca016c001002e166c0138051001a00c42cd80130002014400b85e301ce328a014c133012e00040998051001e3ba40068013003632941a58e0c8047008c000813100d601440078029005a001400680d91c1a1374029402d826201ac0264029800201441678fab00c215dc115822f018e0034009874918e9008e098806b001e005c05b8ed8801f000400b800f004600ec0148ed70856018409880171f5600340b382788053008c0008029001e00ec098802d001a004c00d8ca507060112016c42b00c2000415c80288047)) (q (ReplayFast.packedGroup 4 0x11442a54011802e000400885a10042002e776800d0036002a008c021041e0024006400580020154001801f00360114010806f1d0a08b4002400b94d6384a001c01d06f2000400e800b002200640a080231dd21b941258dcd0052383c0018549002900a6000801100463ba437281410496373400c80051dee136400a4023802205041158023042d004600b859b002200a200ac00101263bda008c0010576008c774801500c2012c0028ef70056373402f8677002100ae0118ee90576166c125814d044206d40dc81e701c900a60148a691dd100a6000804b000a166c0148f010a92000400b8ef7031e06444b883c50dc61b840cf83cd0c261bdc37e8efa805300040258005194e166c77b80030866383c07f8dcc8047005c16782cd00230294780400b803a004400080c30056002c002800101aa32ac1ea89d31f2a0e9c04880e91e21002e00080c30002002c00b800105b2033c77640118022007200ac24d0f950046008804d004d00460008017002a008c391859b13961e9400880e71b95008e00b8001002a37440118eed0aee08cc030859f01cd008e000801500221ea40308dd109c632ac1c487050121005600b800105fa2ee45da8071004600541ea903713a60e2c1e084cb09a212ac209859b0ace1dac01482cf099e3bb480880328053) (q (ReplayFast.packedGroup 3 0x9c2d080050002003c08d80ca8003000400b800b003a000c0108009004e1684002808f018619342e78fc31f2a29a426483cd05761bcc0778ae10e161c841d8400f8016007400180210012009c00d800e8023000c00e80210016002404780268017005c000801d000600842d080050022032400540118002005c00e8003004201246558009004e00146e880110036384c0098eed0286027a009c001003a000c0108009004e168400284c71e22087c08d80c280230094001400980060084026400580060084002800d0002004401080090036007c009802705422de40478e1b1c2a030c13e806109e236ac0f480b10086) (ReplayFast.packedGroup 1 0x380030042003400d8001000a004402840058016007400180210012009c2d0800503ca2de470b40018006002c00e80210012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32728 : (runProg 6 (evenMask 217) (s32728,get4 s32728 0) p32728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h53 h57 h68 h69 h73 h75 h99 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s32728 := ⟨⟨⟨⟨⟨⟨(R u68 Z184 68),Z4742,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1236 96),Z5640,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2006,Z6509,Z2006,Z2006⟩,⟨(R u118 Z2782 118),Z7405,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4928,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u75 Z1398 75),Z5816,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2183,Z6938,Z2183,Z2183⟩,⟨Z2995,(R Z7497 u19 19),Z2995,Z2995⟩⟩,⟨⟨Z719,Z5171,Z719,Z719⟩,⟨(R u32 Z1531 32),(R (R Z6119 u7 7) u19 19),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2347,(R Z7043 u7 7),Z2347,Z2347⟩,⟨Z3181,(R Z7596 u19 19),Z3181,Z3181⟩⟩,⟨⟨(R u68 Z1035 68),Z5342,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1712,Z6357,Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R Z7145 u7 7),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3533,Z7732,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4774,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5692,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z6608,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2823,Z7424,Z2823,Z2823⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5050,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1430 32),Z5854,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2234 75),Z6958,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3032,Z7516,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5206,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1574 32),(R Z6159 u7 7),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),(R Z7079 u7 7),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3249,Z7633,Z3249,Z3249⟩⟩,⟨⟨Z1096,Z5404,Z1096,Z1096⟩,⟨(R u35 (R u3 Z1774 3) 35),Z6400,(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,⟨(R u113 Z2558 113),(R Z7169 u7 7),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3656⟩⟩,⟨⟨⟨Z287,Z4854,Z287,Z287⟩,⟨Z1336,Z5730,Z1336,Z1336⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6660,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u118 Z2878 118),Z7445,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z634,Z5069,Z634,Z634⟩,⟨Z1475,Z5930,Z1475,Z1475⟩,⟨(R u112 Z2280 112),Z6982,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3074,Z7545,Z3074,Z3074⟩⟩,⟨⟨Z924,Z5236,Z924,Z924⟩,⟨(R u96 Z1606 96),Z6228,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),(R (R Z7097 u7 7) u19 19),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3331,Z7664,Z3331,Z3331⟩⟩,⟨⟨Z1148,Z5502,Z1148,Z1148⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6438 u19 19),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2675 u115 115),Z7207,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z4907,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1355,Z5767,Z1355,Z1355⟩,⟨Z2156,(R Z6890 u7 7),Z2156,Z2156⟩,⟨Z2965,Z7473,Z2965,Z2965⟩⟩,⟨⟨Z677,Z5127,Z677,Z677⟩,⟨Z1505,Z6062,Z1505,Z1505⟩,⟨Z2319,Z7014,Z2319,Z2319⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7574 u19 19),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5267,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R u96 Z1643 96),Z6322,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),(R Z7117 u7 7),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3439,Z7696,Z3439,Z3439⟩⟩,⟨⟨Z1197,Z5561,Z1197,Z1197⟩,⟨Z1955,Z6480,Z1955,Z1955⟩,⟨(R u118 Z2763 118),Z7235,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4747,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1244 96),Z5649,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2025 u99 99),Z6530,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 Z2786 118),Z7410,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z501,Z4933,Z501,Z501⟩,⟨(R u75 Z1402 75),Z5826,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2187,Z6943,Z2187,Z2187⟩,⟨Z2999,Z7501,Z2999,Z2999⟩⟩,⟨⟨Z724,Z5185,Z724,Z724⟩,⟨(R u32 Z1535 32),(R Z6126 u7 7),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),(R Z7050 u7 7),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3191,(R Z7609 u19 19),Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5369,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6364,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2508 113),(R Z7150 u7 7),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,Z7756,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z247,Z4778,Z247,Z247⟩,⟨(R (R Z1306 u73 73) u81 81),Z5704,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z6624,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2835 u115 115),Z7430,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z565,Z5057,Z565,Z565⟩,⟨(R u96 Z1444 96),Z5861,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),(R Z6963 u19 19),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3041,Z7521,Z3041,Z3041⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5213,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1578 32),Z6174,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R Z7083 u7 7),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3260,Z7639,Z3260,Z3260⟩⟩,⟨⟨(R Z1121 u54 54),Z5411,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u35 Z1819 35),(R Z6405 u19 19),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2647,Z7188,Z2647,Z2647⟩,Z3679⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4869,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1340,Z5743,Z1340,Z1340⟩,⟨(R (R Z2131 u73 73) u97 97),Z6692,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2927 113),Z7451,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u69 Z646 69),Z5077,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨Z1481,Z6036,Z1481,Z1481⟩,⟨Z2295,Z6988,Z2295,Z2295⟩,⟨Z3080,Z7553,Z3080,Z3080⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5242,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1628 32),(R Z6297 u19 19),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2435 112),(R (R Z7103 u7 7) u19 19),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3339,Z7670,Z3339,Z3339⟩⟩,⟨⟨Z1175,Z5513,Z1175,Z1175⟩,⟨(R u69 Z1906 69),Z6449,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R Z2679 u115 115),(R Z7215 u19 19),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z386 68),Z4912,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1359,Z5777,Z1359,Z1359⟩,⟨Z2164,(R Z6895 u7 7),Z2164,Z2164⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7483,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z693,Z5139,Z693,Z693⟩,⟨Z1511,Z6080,Z1511,Z1511⟩,⟨Z2331,Z7019,Z2331,Z2331⟩,⟨Z3145,(R Z7578 u19 19),Z3145,Z3145⟩⟩,⟨⟨(R u68 Z1018 68),Z5298,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u96 Z1647 96),Z6328,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R Z7122 u7 7),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3456,Z7709,Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1203 32),Z5565,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1960 118),Z6485,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2770 118),Z7247,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4761,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1255,Z5658,Z1255,Z1255⟩,⟨(R u48 Z2032 48),Z6548,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2797,(R Z7415 u19 19),Z2797,Z2797⟩⟩,⟨⟨(R Z508 u73 73),Z4971,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u75 Z1406 75),Z5831,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2201,Z6947,Z2201,Z2201⟩,⟨Z3018,Z7506,Z3018,Z3018⟩⟩,⟨⟨(R Z747 u11 11),Z5192,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1549 96),(R Z6137 u7 7),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),(R (R Z7069 u7 7) u19 19),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3211,(R Z7614 u19 19),Z3211,Z3211⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5374,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1752,Z6377,Z1752,Z1752⟩,⟨(R u113 Z2550 113),(R Z7155 u7 7),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,Z7817,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z267,Z4806,Z267,Z267⟩,⟨Z1316,Z5713,Z1316,Z1316⟩,⟨(R u112 Z2073 112),Z6640,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2840,Z7434,Z2840,Z2840⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z5061,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1451 96),Z5866,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),(R Z6968 u19 19),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3049 u115 115),Z7528,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z883,Z5217,Z883,Z883⟩,⟨(R u32 Z1582 32),Z6190,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),(R Z7088 u7 7),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7644,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u118 Z1130 118),Z5427,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u68 Z1857 68),(R Z6418 u19 19),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7192,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3715⟩⟩,⟨⟨⟨Z336,Z4896,Z336,Z336⟩,⟨Z1347,Z5748,Z1347,Z1347⟩,⟨Z2136,Z6705,Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z7464,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z654,Z5093,Z654,Z654⟩,⟨Z1485,(R Z6050 u19 19),Z1485,Z1485⟩,⟨Z2309,Z6993,Z2309,Z2309⟩,⟨Z3104,Z7563,Z3104,Z3104⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5259,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1633 32),Z6302,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2457 48),(R Z7107 u7 7),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3394,Z7682,Z3394,Z3394⟩⟩,⟨⟨Z1186,Z5540,Z1186,Z1186⟩,⟨Z1928,Z6456,Z1928,Z1928⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7220 u19 19),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3832⟩⟩,⟨⟨⟨Z459,Z4917,Z459,Z459⟩,⟨(R (R Z1381 u11 11) u19 19),Z5786,(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,⟨Z2168,(R Z6900 u7 7),Z2168,Z2168⟩,⟨Z2984,Z7487,Z2984,Z2984⟩⟩,⟨⟨Z702,Z5144,Z702,Z702⟩,⟨Z1516,Z6098,Z1516,Z1516⟩,⟨Z2335,Z7031,Z2335,Z2335⟩,⟨Z3155,(R Z7586 u19 19),Z3155,Z3155⟩⟩,⟨⟨(R u68 Z1023 68),Z5306,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u96 Z1651 96),Z6336,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),(R Z7127 u7 7),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3463,Z7714,Z3463,Z3463⟩⟩,⟨⟨(R u32 Z1215 32),Z5597,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1969 118),Z6492,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2774 118),Z7277,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4769,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5679,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2044 48),Z6561,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7420 u19 19),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 Z545 75),Z5011,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1420 32),Z5836,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2225 75),Z6953,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7511,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 Z762 75),Z5198,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1559 96),(R Z6153 u7 7),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R Z7074 u7 7),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3234,(R Z7622 u19 19),Z3234,Z3234⟩⟩,⟨⟨(R u69 Z1082 69),Z5391,(R u69 Z1082 69),(R u69 Z1082 69)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6389,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7160 u7 7),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3619⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4827,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨Z1327,Z5724,Z1327,Z1327⟩,⟨Z2083,Z6649,Z2083,Z2083⟩,⟨Z2865,Z7440,Z2865,Z2865⟩⟩,⟨⟨Z618,Z5065,Z618,Z618⟩,⟨(R u96 Z1458 96),Z5871,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z6978,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3054,Z7540,Z3054,Z3054⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5225,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1602 96),Z6209,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),(R Z7093 u7 7),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7651,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u118 Z1139 118),Z5459,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u68 Z1864 68),(R Z6423 u19 19),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,Z7199,Z2671,Z2671⟩,Z3759⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4903,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1351,Z5752,Z1351,Z1351⟩,⟨Z2146,(R Z6886 u7 7),Z2146,Z2146⟩,⟨Z2946,Z7468,Z2946,Z2946⟩⟩,⟨⟨(R u69 Z664 69),Z5101,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨Z1499,Z6054,Z1499,Z1499⟩,⟨Z2313,Z7000,Z2313,Z2313⟩,⟨Z3115,(R Z7568 u19 19),Z3115,Z3115⟩⟩,⟨⟨Z989,Z5263,Z989,Z989⟩,⟨(R u32 Z1638 32),Z6310,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2462 48),(R Z7112 u7 7),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,Z7687,Z3433,Z3433⟩⟩,⟨⟨Z1192,Z5548,Z1192,Z1192⟩,⟨(R Z1948 u54 54),Z6465,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2720 113),(R Z7226 u19 19),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3862⟩⟩,⟨⟨⟨Z478,Z4923,Z478,Z478⟩,⟨Z1390,Z5801,Z1390,Z1390⟩,⟨Z2172,Z6906,Z2172,Z2172⟩,⟨Z2989,(R Z7491 u19 19),Z2989,Z2989⟩⟩,⟨⟨Z714,Z5158,Z714,Z714⟩,⟨(R u32 Z1521 32),(R Z6112 u7 7),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2343,(R Z7039 u7 7),Z2343,Z2343⟩,⟨Z3164,(R Z7591 u19 19),Z3164,Z3164⟩⟩,⟨⟨Z1028,Z5330,Z1028,Z1028⟩,⟨(R u96 Z1655 96),Z6344,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),(R Z7133 u7 7),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3512,Z7719,Z3512,Z3512⟩⟩,⟨⟨(R u32 Z1221 32),Z5613,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u35 Z1978 35),Z6504,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u118 Z2778 118),Z7400,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z185 68),Z4743,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1238 96),Z5644,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2017,Z6512,Z2017,Z2017⟩,⟨(R u118 Z2783 118),Z7407,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R (R Z485 u2 2) u138 138),Z4929,(R (R Z485 u2 2) u138 138),(R (R Z485 u2 2) u138 138)⟩,⟨Z1399,Z5823,Z1399,Z1399⟩,⟨Z2184,Z6939,Z2184,Z2184⟩,⟨Z2996,(R Z7498 u19 19),Z2996,Z2996⟩⟩,⟨⟨Z720,Z5173,Z720,Z720⟩,⟨(R u32 Z1532 32),(R (R Z6120 u7 7) u19 19),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),(R Z7045 u7 7),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3182 u54 54),(R Z7605 u19 19),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1037,Z5362,Z1037,Z1037⟩,⟨Z1723,Z6358,Z1723,Z1723⟩,⟨(R u112 Z2485 112),(R Z7146 u7 7),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3534,Z7741,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4775,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R Z1302 u81 81),Z5697,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2058 112),Z6613,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2827,Z7426,Z2827,Z2827⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5053,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1431 32),Z5857,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2236 u99 99),(R Z6959 u19 19),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3035,Z7518,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5209,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1575 32),(R Z6160 u7 7),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),(R Z7080 u7 7),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3252,Z7635,Z3252,Z3252⟩⟩,⟨⟨Z1100,Z5405,Z1100,Z1100⟩,⟨(R u35 (R u3 Z1783 3) 35),(R Z6401 u19 19),(R u35 (R u3 Z1783 3) 35),(R u35 (R u3 Z1783 3) 35)⟩,⟨Z2628,(R Z7170 u7 7),Z2628,Z2628⟩,Z3658⟩⟩,⟨⟨⟨Z288,Z4855,Z288,Z288⟩,⟨Z1337,Z5731,Z1337,Z1337⟩,⟨Z2110,Z6664,Z2110,Z2110⟩,⟨Z2891,Z7446,Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5070,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1476,Z5942,Z1476,Z1476⟩,⟨(R u112 Z2281 112),Z6984,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3075,Z7548,Z3075,Z3075⟩⟩,⟨⟨Z927,Z5237,Z927,Z927⟩,⟨(R u96 Z1607 96),Z6230,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),(R (R Z7099 u7 7) u19 19),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3333,Z7665,Z3333,Z3333⟩⟩,⟨⟨Z1152,Z5505,Z1152,Z1152⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6440 u19 19),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2676 u115 115),Z7208,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3764⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4908,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1356,Z5774,Z1356,Z1356⟩,⟨Z2158,(R Z6891 u7 7),Z2158,Z2158⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7476,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z678,Z5133,Z678,Z678⟩,⟨Z1508,Z6064,Z1508,Z1508⟩,⟨Z2326,Z7015,Z2326,Z2326⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7575 u19 19),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z1015 u4 4),Z5272,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u96 Z1644 96),Z6323,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2468 48),(R Z7118 u7 7),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3451,Z7705,Z3451,Z3451⟩⟩,⟨⟨Z1198,Z5562,Z1198,Z1198⟩,⟨(R u118 Z1956 118),Z6481,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2764 118),Z7236,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4749,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1245 96),Z5651,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2027,Z6532,Z2027,Z2027⟩,⟨Z2787,(R Z7411 u19 19),Z2787,Z2787⟩⟩,⟨⟨Z504,Z4934,Z504,Z504⟩,⟨(R u75 Z1403 75),Z5827,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2188,Z6944,Z2188,Z2188⟩,⟨Z3005,Z7502,Z3005,Z3005⟩⟩,⟨⟨Z740,Z5186,Z740,Z740⟩,⟨(R u96 Z1546 96),(R Z6129 u7 7),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),(R Z7051 u7 7),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u118 Z3192 118),(R Z7610 u19 19),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5370,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6372,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2515 113),(R Z7151 u7 7),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,Z7802,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z261,Z4779,Z261,Z261⟩,⟨Z1307,Z5706,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6625,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2836 u115 115),Z7431,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z588 u11 11),Z5058,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1445 96),Z5862,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),(R Z6964 u19 19),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3044,Z7523,Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5214,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1579 32),Z6177,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),(R Z7084 u7 7),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3261,Z7640,Z3261,Z3261⟩⟩,⟨⟨Z1126,Z5414,Z1126,Z1126⟩,⟨(R u35 Z1821 35),(R Z6406 u19 19),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2648,(R Z7189 u19 19),Z2648,Z2648⟩,Z3684⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4875,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨Z1341,Z5744,Z1341,Z1341⟩,⟨(R (R Z2133 u73 73) u97 97),Z6696,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2928 113),Z7452,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z647,Z5083,Z647,Z647⟩,⟨Z1482,Z6041,Z1482,Z1482⟩,⟨Z2303,Z6989,Z2303,Z2303⟩,⟨Z3099,Z7556,Z3099,Z3099⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5247,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u32 Z1629 32),(R Z6298 u19 19),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2436 112),(R (R Z7104 u7 7) u19 19),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3341,Z7671,Z3341,Z3341⟩⟩,⟨⟨Z1180,Z5531,Z1180,Z1180⟩,⟨(R Z1918 u97 97),Z6450,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2680,(R Z7216 u19 19),Z2680,Z2680⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4913,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1360,Z5778,Z1360,Z1360⟩,⟨Z2165,(R Z6897 u7 7),Z2165,Z2165⟩,⟨Z2978,Z7484,Z2978,Z2978⟩⟩,⟨⟨Z694,Z5140,Z694,Z694⟩,⟨Z1513,Z6088,Z1513,Z1513⟩,⟨Z2332,Z7020,Z2332,Z2332⟩,⟨Z3147,(R Z7580 u19 19),Z3147,Z3147⟩⟩,⟨⟨Z1019,Z5303,Z1019,Z1019⟩,⟨(R u96 Z1648 96),Z6333,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R Z7124 u7 7),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3458,Z7710,Z3458,Z3458⟩⟩,⟨⟨(R u32 Z1209 32),Z5581,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1962 118),Z6488,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2771 118),Z7265,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4763,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5661,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2035 48),Z6556,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2807,(R Z7416 u19 19),Z2807,Z2807⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5001,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1408,Z5832,Z1408,Z1408⟩,⟨(R u35 Z2203 35),Z6948,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7508,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z748 u7 7),Z5193,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u96 Z1556 96),(R Z6138 u7 7),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R Z7070 u7 7),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3222,(R Z7615 u19 19),Z3222,Z3222⟩⟩,⟨⟨Z1070,Z5376,Z1070,Z1070⟩,⟨Z1755,Z6380,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z7156 u7 7),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,Z7851,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4812,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1317,Z5714,Z1317,Z1317⟩,⟨(R u112 Z2074 112),Z6641,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2846,Z7436,Z2846,Z2846⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5062,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1452 96),Z5867,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),(R Z6969 u19 19),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3050 u115 115),Z7529,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z894,Z5219,Z894,Z894⟩,⟨(R u96 Z1599 96),Z6193,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),(R Z7089 u7 7),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7645,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u118 Z1131 118),Z5430,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u68 Z1859 68),(R Z6420 u19 19),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7194,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3719⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4897,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨Z1348,Z5749,Z1348,Z1348⟩,⟨Z2138,Z6708,Z2138,Z2138⟩,⟨(R u113 Z2936 113),Z7465,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u69 Z658 69),Z5095,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1486,(R Z6051 u19 19),Z1486,Z1486⟩,⟨Z2310,Z6997,Z2310,Z2310⟩,⟨Z3105,Z7565,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5260,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1634 32),Z6304,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2458 48),(R Z7108 u7 7),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3395,Z7683,Z3395,Z3395⟩⟩,⟨⟨Z1187,Z5541,Z1187,Z1187⟩,⟨Z1929,Z6461,Z1929,Z1929⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7221 u19 19),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3859⟩⟩,⟨⟨⟨Z471,Z4920,Z471,Z471⟩,⟨(R Z1382 u19 19),Z5787,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2169,Z6903,Z2169,Z2169⟩,⟨Z2985,Z7488,Z2985,Z2985⟩⟩,⟨⟨Z703,Z5145,Z703,Z703⟩,⟨Z1517,Z6100,Z1517,Z1517⟩,⟨Z2338,Z7032,Z2338,Z2338⟩,⟨Z3156,(R Z7587 u19 19),Z3156,Z3156⟩⟩,⟨⟨Z1024,Z5309,Z1024,Z1024⟩,⟨(R u96 Z1652 96),Z6338,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),(R Z7129 u7 7),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,Z7715,Z3465,Z3465⟩⟩,⟨⟨(R u32 Z1216 32),Z5601,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u118 Z1970 118),Z6493,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2775 118),Z7291,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4770,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1281,Z5681,Z1281,Z1281⟩,⟨(R u48 Z2045 48),Z6568,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7421 u19 19),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 Z548 75),Z5028,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1424 32),Z5837,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2227,Z6955,Z2227,Z2227⟩,⟨Z3026,Z7512,Z3026,Z3026⟩⟩,⟨⟨(R u75 Z763 75),Z5200,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1560 96),(R Z6156 u7 7),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R Z7075 u7 7),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3235,(R Z7627 u19 19),Z3235,Z3235⟩⟩,⟨⟨Z1083,Z5393,Z1083,Z1083⟩,⟨(R (R Z1763 u66 66) u97 97),Z6392,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7162 u7 7),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3620⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4848,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨Z1330,Z5726,Z1330,Z1330⟩,⟨Z2084,Z6650,Z2084,Z2084⟩,⟨(R Z2866 u54 54),Z7441,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z621,Z5066,Z621,Z621⟩,⟨Z1466,Z5872,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z6979,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3055,Z7542,Z3055,Z3055⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5226,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1603 96),Z6212,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),(R Z7094 u7 7),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7660,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u118 Z1140 118),Z5474,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1865 u99 99),(R Z6424 u19 19),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2672,Z7201,Z2672,Z2672⟩,Z3760⟩⟩,⟨⟨⟨Z353,Z4904,Z353,Z353⟩,⟨Z1352,Z5760,Z1352,Z1352⟩,⟨Z2150,(R Z6887 u7 7),Z2150,Z2150⟩,⟨Z2958,Z7470,Z2958,Z2958⟩⟩,⟨⟨(R Z667 u73 73),Z5104,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1501,Z6056,Z1501,Z1501⟩,⟨Z2314,Z7009,Z2314,Z2314⟩,⟨Z3121,(R Z7570 u19 19),Z3121,Z3121⟩⟩,⟨⟨Z1002,Z5264,Z1002,Z1002⟩,⟨(R u32 Z1639 32),Z6318,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2464 48),(R Z7114 u7 7),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3434,Z7689,Z3434,Z3434⟩⟩,⟨⟨Z1193,Z5550,Z1193,Z1193⟩,⟨(R Z1950 u54 54),Z6468,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2724 113),Z7228,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3863⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4924,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u75 Z1394 75),Z5810,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2177,Z6914,Z2177,Z2177⟩,⟨Z2991,(R Z7493 u19 19),Z2991,Z2991⟩⟩,⟨⟨Z715,Z5160,Z715,Z715⟩,⟨(R u32 Z1522 32),(R Z6114 u7 7),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2344,(R (R Z7040 u7 7) u19 19),Z2344,Z2344⟩,⟨Z3165,(R Z7593 u19 19),Z3165,Z3165⟩⟩,⟨⟨(R u68 Z1029 68),Z5332,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u96 Z1656 96),Z6346,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),(R Z7134 u7 7),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3514,Z7722,Z3514,Z3514⟩⟩,⟨⟨(R u96 Z1229 96),Z5614,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u35 Z1988 35),Z6505,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R u118 Z2779 118),Z7401,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z186 68),Z4745,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1241 96),Z5645,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2019,Z6520,Z2019,Z2019⟩,⟨(R u118 Z2784 118),Z7408,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z497,Z4930,Z497,Z497⟩,⟨(R u75 Z1400 75),Z5824,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2185,Z6940,Z2185,Z2185⟩,⟨Z2997,(R Z7499 u19 19),Z2997,Z2997⟩⟩,⟨⟨Z721,Z5183,Z721,Z721⟩,⟨(R u32 Z1533 32),(R Z6121 u7 7),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),(R Z7046 u7 7),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3184 u54 54),(R Z7606 u19 19),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z1042,Z5363,Z1042,Z1042⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6361,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2487 112),(R Z7148 u7 7),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3540,Z7747,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4776,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5700,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z6616,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2833,Z7427,Z2833,Z2833⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5055,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1432 32),Z5859,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),(R Z6960 u19 19),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3037,Z7519,Z3037,Z3037⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5211,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1576 32),(R Z6165 u7 7),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),(R Z7081 u7 7),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3255,Z7636,Z3255,Z3255⟩⟩,⟨⟨Z1101,Z5407,Z1101,Z1101⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R Z6402 u19 19),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨Z2645,(R Z7171 u7 7),Z2645,Z2645⟩,Z3672⟩⟩,⟨⟨⟨Z289,Z4857,Z289,Z289⟩,⟨Z1338,Z5733,Z1338,Z1338⟩,⟨Z2112,Z6668,Z2112,Z2112⟩,⟨(R u113 Z2921 113),Z7449,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5071,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1479,Z5943,Z1479,Z1479⟩,⟨(R u112 Z2285 112),Z6985,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3077,Z7550,Z3077,Z3077⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5239,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1608 96),Z6293,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),(R (R Z7100 u7 7) u19 19),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3335,Z7666,Z3335,Z3335⟩⟩,⟨⟨Z1163,Z5507,Z1163,Z1163⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6444 u19 19),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2677 u115 115),Z7211,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z380 68),Z4910,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1357,Z5775,Z1357,Z1357⟩,⟨Z2159,(R Z6893 u7 7),Z2159,Z2159⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7477,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z679,Z5137,Z679,Z679⟩,⟨Z1509,Z6070,Z1509,Z1509⟩,⟨Z2327,Z7016,Z2327,Z2327⟩,⟨Z3132,(R Z7576 u19 19),Z3132,Z3132⟩⟩,⟨⟨Z1016,Z5280,Z1016,Z1016⟩,⟨(R u96 Z1645 96),Z6324,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2469 48),(R Z7120 u7 7),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3452,Z7706,Z3452,Z3452⟩⟩,⟨⟨Z1199,Z5563,Z1199,Z1199⟩,⟨Z1957,Z6482,Z1957,Z1957⟩,⟨(R u118 Z2768 118),Z7237,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4751,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1247 96),Z5652,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2028 u99 99),Z6540,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2795,(R Z7412 u19 19),Z2795,Z2795⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4935,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1404,Z5828,Z1404,Z1404⟩,⟨Z2189,Z6945,Z2189,Z2189⟩,⟨Z3006,Z7504,Z3006,Z3006⟩⟩,⟨⟨(R (R Z745 u7 7) u11 11),Z5189,(R (R Z745 u7 7) u11 11),(R (R Z745 u7 7) u11 11)⟩,⟨(R u96 Z1547 96),(R Z6130 u7 7),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),(R Z7052 u7 7),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u118 Z3193 118),(R Z7611 u19 19),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5371,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1749,Z6373,Z1749,Z1749⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7152 u7 7),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3575,Z7805,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z262,Z4782,Z262,Z262⟩,⟨Z1312,Z5707,Z1312,Z1312⟩,⟨(R u112 Z2070 112),Z6628,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2838 u115 115),Z7432,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5059,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1446 96),Z5864,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),(R Z6965 u19 19),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3046 u115 115),Z7525,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5215,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1580 32),(R Z6182 u19 19),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),(R Z7085 u7 7),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3262,Z7641,Z3262,Z3262⟩⟩,⟨⟨Z1127,Z5417,Z1127,Z1127⟩,⟨(R Z1844 u4 4),(R Z6407 u19 19),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7190,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3708⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4882,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨Z1342,Z5745,Z1342,Z1342⟩,⟨(R (R Z2134 u73 73) u97 97),Z6700,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),Z7461,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u69 Z652 69),Z5089,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨Z1483,Z6042,Z1483,Z1483⟩,⟨Z2306,Z6990,Z2306,Z2306⟩,⟨Z3101,Z7561,Z3101,Z3101⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5253,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u32 Z1630 32),(R Z6300 u19 19),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2437 112),(R (R Z7105 u7 7) u19 19),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3392,Z7672,Z3392,Z3392⟩⟩,⟨⟨Z1181,Z5534,Z1181,Z1181⟩,⟨Z1924,Z6452,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7217 u19 19),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4915,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1364,Z5780,Z1364,Z1364⟩,⟨Z2166,(R Z6898 u7 7),Z2166,Z2166⟩,⟨Z2979,Z7485,Z2979,Z2979⟩⟩,⟨⟨Z695,Z5141,Z695,Z695⟩,⟨Z1514,Z6090,Z1514,Z1514⟩,⟨Z2333,Z7021,Z2333,Z2333⟩,⟨Z3152,(R Z7581 u19 19),Z3152,Z3152⟩⟩,⟨⟨(R u68 Z1021 68),Z5304,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u96 Z1649 96),Z6334,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R Z7125 u7 7),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,Z7711,Z3460,Z3460⟩⟩,⟨⟨(R u32 Z1210 32),Z5583,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u118 Z1966 118),Z6489,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2772 118),Z7270,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4767,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5662,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2038 48),Z6557,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7417 u19 19),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5007,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1418 32),Z5833,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2212 u11 11),Z6949,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7509,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5194,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R u96 Z1557 96),(R Z6140 u7 7),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),(R Z7071 u7 7),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3224,(R Z7617 u19 19),Z3224,Z3224⟩⟩,⟨⟨(R u69 Z1071 69),Z5381,(R u69 Z1071 69),(R u69 Z1071 69)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6385,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2552 113),(R Z7157 u7 7),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4818,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨Z1322,Z5716,Z1322,Z1322⟩,⟨(R u112 Z2076 112),Z6644,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2847,Z7437,Z2847,Z2847⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5063,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1456 96),Z5868,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R Z6970 u19 19),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3051 u115 115),Z7530,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5222,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u96 Z1600 96),Z6205,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),(R Z7091 u7 7),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7648,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u118 Z1134 118),Z5453,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u68 Z1860 68),(R Z6421 u19 19),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2669,Z7195,Z2669,Z2669⟩,Z3733⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4900,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨Z1349,Z5750,Z1349,Z1349⟩,⟨Z2144,Z6710,Z2144,Z2144⟩,⟨(R u113 Z2937 113),Z7466,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u69 Z659 69),Z5097,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨Z1497,(R Z6052 u19 19),Z1497,Z1497⟩,⟨Z2311,Z6998,Z2311,Z2311⟩,⟨Z3108,Z7566,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5261,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1636 32),Z6306,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2460 48),(R Z7110 u7 7),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3397,Z7684,Z3397,Z3397⟩⟩,⟨⟨Z1190,Z5543,Z1190,Z1190⟩,⟨Z1931,Z6463,Z1931,Z1931⟩,⟨(R u113 Z2718 113),(R Z7223 u19 19),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3860⟩⟩,⟨⟨⟨Z472,Z4921,Z472,Z472⟩,⟨Z1388,Z5788,Z1388,Z1388⟩,⟨Z2170,(R Z6904 u19 19),Z2170,Z2170⟩,⟨Z2986,(R Z7489 u19 19),Z2986,Z2986⟩⟩,⟨⟨Z705,Z5146,Z705,Z705⟩,⟨Z1518,(R Z6102 u7 7),Z1518,Z1518⟩,⟨Z2340,Z7034,Z2340,Z2340⟩,⟨Z3157,(R Z7589 u19 19),Z3157,Z3157⟩⟩,⟨⟨(R u68 Z1025 68),Z5311,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u96 Z1653 96),Z6340,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R Z7130 u7 7),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3509,Z7716,Z3509,Z3509⟩⟩,⟨⟨(R u32 Z1218 32),Z5603,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z6494,Z1972,Z1972⟩,⟨(R u118 Z2776 118),(R Z7398 u19 19),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4771,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,⟨Z1284,Z5684,Z1284,Z1284⟩,⟨(R u48 Z2047 48),Z6601,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2821,(R Z7422 u19 19),Z2821,Z2821⟩⟩,⟨⟨(R u75 Z557 75),Z5035,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1425 32),Z5849,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2228 75),Z6956,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3029,Z7514,Z3029,Z3029⟩⟩,⟨⟨Z774,Z5202,Z774,Z774⟩,⟨(R u96 Z1561 96),(R Z6157 u7 7),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),(R Z7076 u7 7),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3236,(R Z7630 u19 19),Z3236,Z3236⟩⟩,⟨⟨(R Z1090 u81 81),Z5394,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u35 Z1770 35),Z6397,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u113 Z2556 113),(R Z7167 u7 7),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4850,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨Z1333,Z5727,Z1333,Z1333⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6652,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u118 Z2867 118),Z7442,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z622,Z5067,Z622,Z622⟩,⟨Z1472,Z5879,Z1472,Z1472⟩,⟨(R u112 Z2275 112),Z6980,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3056,Z7543,Z3056,Z3056⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5228,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1604 96),Z6221,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),(R (R Z7095 u7 7) u19 19),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7661,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u118 Z1141 118),Z5484,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1871,(R Z6428 u19 19),Z1871,Z1871⟩,⟨Z2673,(R Z7202 u19 19),Z2673,Z2673⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u7 7),Z4905,(R (R Z375 u4 4) u7 7),(R (R Z375 u4 4) u7 7)⟩,⟨Z1353,Z5764,Z1353,Z1353⟩,⟨Z2151,(R (R Z6888 u7 7) u19 19),Z2151,Z2151⟩,⟨Z2959,Z7471,Z2959,Z2959⟩⟩,⟨⟨Z671,Z5116,Z671,Z671⟩,⟨Z1502,Z6058,Z1502,Z1502⟩,⟨Z2315,Z7010,Z2315,Z2315⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7571 u19 19),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1004,Z5265,Z1004,Z1004⟩,⟨(R u32 Z1640 32),Z6320,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2465 48),(R Z7115 u7 7),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3436,Z7690,Z3436,Z3436⟩⟩,⟨⟨Z1195,Z5558,Z1195,Z1195⟩,⟨Z1951,Z6472,Z1951,Z1951⟩,⟨(R u113 Z2725 113),Z7230,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3864⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4926,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1395,Z5813,Z1395,Z1395⟩,⟨Z2180,(R Z6933 u19 19),Z2180,Z2180⟩,⟨Z2993,(R Z7494 u19 19),Z2993,Z2993⟩⟩,⟨⟨Z716,Z5164,Z716,Z716⟩,⟨(R u32 Z1523 32),(R (R Z6117 u7 7) u19 19),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2345,(R Z7041 u7 7),Z2345,Z2345⟩,⟨(R Z3179 u54 54),(R Z7594 u19 19),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u68 Z1031 68),Z5336,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u96 Z1657 96),Z6348,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),(R Z7135 u7 7),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3528,Z7729,Z3528,Z3528⟩⟩,⟨⟨(R u96 Z1232 96),Z5624,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u35 Z1989 35),Z6507,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R u118 Z2780 118),Z7403,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z187 68),Z4746,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1242 96),Z5646,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2024 u99 99),Z6524,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2785 118),Z7409,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z498,Z4932,Z498,Z498⟩,⟨Z1401,Z5825,Z1401,Z1401⟩,⟨Z2186,Z6942,Z2186,Z2186⟩,⟨Z2998,(R Z7500 u19 19),Z2998,Z2998⟩⟩,⟨⟨Z723,Z5184,Z723,Z723⟩,⟨(R u32 Z1534 32),(R Z6124 u7 7),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),(R Z7047 u7 7),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u118 Z3189 118),(R Z7608 u19 19),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z1044,Z5368,Z1044,Z1044⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6362,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2507 113),(R Z7149 u7 7),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,Z7753,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4777,(R u69 Z244 69),(R u69 Z244 69)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5701,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z6620,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2834 u115 115),Z7428,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5056,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1440 96),Z5860,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),(R Z6961 u19 19),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3038,Z7520,Z3038,Z3038⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5212,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1577 32),(R Z6168 u7 7),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),(R (R Z7082 u7 7) u19 19),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3258,Z7637,Z3258,Z3258⟩⟩,⟨⟨(R Z1119 u54 54),Z5410,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1818,(R Z6404 u19 19),Z1818,Z1818⟩,⟨Z2646,(R Z7172 u7 7),Z2646,Z2646⟩,Z3677⟩⟩,⟨⟨⟨Z293,Z4858,Z293,Z293⟩,⟨Z1339,Z5740,Z1339,Z1339⟩,⟨Z2121,Z6672,Z2121,Z2121⟩,⟨(R u113 Z2924 113),Z7450,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5072,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1480,Z5951,Z1480,Z1480⟩,⟨(R u112 Z2287 112),Z6986,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3078,Z7551,Z3078,Z3078⟩⟩,⟨⟨(R Z931 u81 81),Z5241,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1627 32),Z6294,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2434 112),(R (R Z7101 u7 7) u19 19),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3337,Z7669,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1173 u7 7) u19 19),Z5508,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨(R u69 Z1901 69),(R Z6448 u19 19),(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R Z2678 u115 115),Z7214,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z385 68),Z4911,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1358,Z5776,Z1358,Z1358⟩,⟨Z2162,(R Z6894 u7 7),Z2162,Z2162⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7478,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z680,Z5138,Z680,Z680⟩,⟨Z1510,Z6072,Z1510,Z1510⟩,⟨Z2329,Z7018,Z2329,Z2329⟩,⟨Z3140,(R Z7577 u19 19),Z3140,Z3140⟩⟩,⟨⟨Z1017,Z5293,Z1017,Z1017⟩,⟨(R u96 Z1646 96),Z6326,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R Z7121 u7 7),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3455,Z7708,Z3455,Z3455⟩⟩,⟨⟨Z1200,Z5564,Z1200,Z1200⟩,⟨(R u118 Z1958 118),Z6484,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2769 118),Z7240,(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4757,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1254,Z5653,Z1254,Z1254⟩,⟨Z2030,Z6541,Z2030,Z2030⟩,⟨Z2796,(R Z7413 u19 19),Z2796,Z2796⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4936,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u75 Z1405 75),Z5830,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u35 Z2197 35),(R Z6946 u19 19),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3009,Z7505,Z3009,Z3009⟩⟩,⟨⟨(R (R Z746 u7 7) u11 11),Z5191,(R (R Z746 u7 7) u11 11),(R (R Z746 u7 7) u11 11)⟩,⟨(R u96 Z1548 96),(R Z6132 u7 7),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),(R Z7068 u7 7),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3207,(R Z7612 u19 19),Z3207,Z3207⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5372,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1750,Z6376,Z1750,Z1750⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7154 u7 7),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3614,Z7815,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z263,Z4802,Z263,Z263⟩,⟨Z1315,Z5712,Z1315,Z1315⟩,⟨(R u112 Z2071 112),Z6632,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2839 u115 115),Z7433,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z591 u4 4),Z5060,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1450 96),Z5865,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),(R Z6967 u19 19),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3047 u115 115),Z7527,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5216,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1581 32),Z6185,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R Z7087 u7 7),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3264,Z7642,Z3264,Z3264⟩⟩,⟨⟨(R u118 Z1128 118),Z5423,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1856,(R Z6412 u19 19),Z1856,Z1856⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7191,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3710⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4884,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨Z1343,Z5746,Z1343,Z1343⟩,⟨(R (R Z2135 u73 73) u97 97),Z6704,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),Z7462,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u69 Z653 69),Z5091,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨Z1484,(R Z6049 u19 19),Z1484,Z1484⟩,⟨Z2307,Z6991,Z2307,Z2307⟩,⟨Z3103,Z7562,Z3103,Z3103⟩⟩,⟨⟨Z967,Z5258,Z967,Z967⟩,⟨(R u32 Z1632 32),Z6301,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2456 48),(R (R Z7106 u7 7) u19 19),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3393,Z7674,Z3393,Z3393⟩⟩,⟨⟨Z1185,Z5537,Z1185,Z1185⟩,⟨Z1925,Z6453,Z1925,Z1925⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7219 u19 19),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3831⟩⟩,⟨⟨⟨Z403,Z4916,Z403,Z403⟩,⟨Z1373,Z5785,Z1373,Z1373⟩,⟨Z2167,(R Z6899 u7 7),Z2167,Z2167⟩,⟨Z2982,Z7486,Z2982,Z2982⟩⟩,⟨⟨Z697,Z5143,Z697,Z697⟩,⟨Z1515,Z6092,Z1515,Z1515⟩,⟨Z2334,Z7024,Z2334,Z2334⟩,⟨Z3153,(R Z7585 u19 19),Z3153,Z3153⟩⟩,⟨⟨Z1022,Z5305,Z1022,Z1022⟩,⟨(R u96 Z1650 96),Z6335,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),(R Z7126 u7 7),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3462,Z7712,Z3462,Z3462⟩⟩,⟨⟨(R u32 Z1212 32),Z5586,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 Z1967 118),Z6490,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2773 118),Z7271,(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4768,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5671,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2039 48),Z6560,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7419 u19 19),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 Z544 75),Z5010,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1419 32),Z5834,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2219 75),Z6952,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7510,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 Z761 75),Z5197,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1558 96),(R Z6148 u7 7),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R Z7072 u7 7),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3228,(R Z7621 u19 19),Z3228,Z3228⟩⟩,⟨⟨(R u69 Z1076 69),Z5389,(R u69 Z1076 69),(R u69 Z1076 69)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6388,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7159 u7 7),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3618⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4825,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨Z1325,Z5720,Z1325,Z1325⟩,⟨Z2079,Z6648,Z2079,Z2079⟩,⟨(R Z2864 u54 54),Z7438,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u68 Z605 68),Z5064,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1457 96),Z5870,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6975,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3052,Z7539,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5224,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1601 96),Z6208,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),(R Z7092 u7 7),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7649,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u118 Z1137 118),Z5455,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u68 Z1863 68),(R Z6422 u19 19),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2670,Z7196,Z2670,Z2670⟩,Z3758⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4902,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨Z1350,Z5751,Z1350,Z1350⟩,⟨Z2145,Z6712,Z2145,Z2145⟩,⟨(R u113 Z2939 113),Z7467,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z660,Z5100,Z660,Z660⟩,⟨Z1498,Z6053,Z1498,Z1498⟩,⟨Z2312,Z6999,Z2312,Z2312⟩,⟨Z3109,(R Z7567 u19 19),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5262,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1637 32),Z6308,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2461 48),(R Z7111 u7 7),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3399,Z7686,Z3399,Z3399⟩⟩,⟨⟨Z1191,Z5547,Z1191,Z1191⟩,⟨(R Z1945 u54 54),Z6464,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2719 113),(R Z7224 u19 19),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩⟩,⟨⟨⟨Z475,Z4922,Z475,Z475⟩,⟨(R u75 Z1389 75),Z5795,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2171,Z6905,Z2171,Z2171⟩,⟨Z2988,(R Z7490 u19 19),Z2988,Z2988⟩⟩,⟨⟨Z707,Z5147,Z707,Z707⟩,⟨(R u32 Z1520 32),(R Z6110 u7 7),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2342,(R Z7038 u7 7),Z2342,Z2342⟩,⟨Z3158,(R Z7590 u19 19),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z1027 68),Z5312,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u96 Z1654 96),Z6342,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),(R Z7131 u7 7),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3510,Z7717,Z3510,Z3510⟩⟩,⟨⟨(R u32 Z1219 32),Z5607,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z6502,Z1977,Z1977⟩,⟨(R u118 Z2777 118),Z7399,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4773,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨Z1293,Z5686,Z1293,Z1293⟩,⟨(R u48 Z2048 48),Z6604,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2822,Z7423,Z2822,Z2822⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5049,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1426 32),Z5852,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2231 75),Z6957,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3031,Z7515,Z3031,Z3031⟩⟩,⟨⟨Z777,Z5203,Z777,Z777⟩,⟨(R u32 Z1573 32),(R Z6158 u7 7),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),(R Z7078 u7 7),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3248,(R Z7631 u19 19),Z3248,Z3248⟩⟩,⟨⟨Z1095,Z5396,Z1095,Z1095⟩,⟨(R u35 (R u3 Z1772 3) 35),Z6398,(R u35 (R u3 Z1772 3) 35),(R u35 (R u3 Z1772 3) 35)⟩,⟨(R u113 Z2557 113),(R Z7168 u7 7),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u69 Z283 69),Z4852,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨Z1335,Z5728,Z1335,Z1335⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6657,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u118 Z2869 118),Z7443,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z628,Z5068,Z628,Z628⟩,⟨Z1473,Z5895,Z1473,Z1473⟩,⟨(R u112 Z2279 112),Z6981,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3073,Z7544,Z3073,Z3073⟩⟩,⟨⟨Z920,Z5230,Z920,Z920⟩,⟨(R u96 Z1605 96),Z6224,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),(R (R Z7096 u7 7) u19 19),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7663,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1142,Z5487,Z1142,Z1142⟩,⟨Z1873,(R Z6436 u19 19),Z1873,Z1873⟩,⟨Z2674,Z7203,Z2674,Z2674⟩,Z3762⟩⟩,⟨⟨⟨(R Z377 u7 7),Z4906,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1354,Z5765,Z1354,Z1354⟩,⟨Z2153,(R Z6889 u7 7),Z2153,Z2153⟩,⟨Z2962,Z7472,Z2962,Z2962⟩⟩,⟨⟨Z676,Z5122,Z676,Z676⟩,⟨Z1504,Z6061,Z1504,Z1504⟩,⟨Z2318,Z7013,Z2318,Z2318⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7572 u19 19),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z5266,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨(R u32 Z1642 32),Z6321,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),(R Z7116 u7 7),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3437,Z7693,Z3437,Z3437⟩⟩,⟨⟨Z1196,Z5560,Z1196,Z1196⟩,⟨(R u118 Z1953 118),Z6477,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2762 118),Z7231,(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4927,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1397,Z5815,Z1397,Z1397⟩,⟨Z2182,Z6935,Z2182,Z2182⟩,⟨Z2994,(R Z7495 u19 19),Z2994,Z2994⟩⟩,⟨⟨Z718,Z5167,Z718,Z718⟩,⟨(R u32 Z1530 32),(R (R Z6118 u7 7) u19 19),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2346,(R Z7042 u7 7),Z2346,Z2346⟩,⟨(R Z3180 u54 54),(R Z7595 u19 19),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u68 Z1034 68),Z5337,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u96 Z1658 96),Z6353,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),(R Z7136 u7 7),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3531,Z7731,Z3531,Z3531⟩⟩,⟨⟨(R u96 Z1235 96),Z5628,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2001 u7 7),Z6508,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u118 Z2781 118),Z7404,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z4740⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32728 ok32728)
