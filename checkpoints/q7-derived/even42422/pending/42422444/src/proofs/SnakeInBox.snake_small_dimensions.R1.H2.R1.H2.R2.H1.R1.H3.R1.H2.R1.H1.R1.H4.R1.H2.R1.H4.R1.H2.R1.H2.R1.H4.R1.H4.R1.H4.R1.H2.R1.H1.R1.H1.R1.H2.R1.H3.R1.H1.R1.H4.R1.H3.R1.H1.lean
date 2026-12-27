import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s41856 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359023) (lf 747682207921127450) (lf 90117)) (node (lf 1523884) (lf 981886979388424227) (lf 1523884) (lf 1523884)) (node (lf 6241755211) (lf 8855355982071061905448) (lf 6241755211) (lf 6241755211)) (node (lf 128108474212521) (lf 1157515274522755098) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171471) (lf 3318163) (lf 8560235096289913225252) (lf 1171471)) (node (lf 64325255864371) (lf 1135039060579942512) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605361377491) (lf 9371909855430677545006) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 1157536166854606898) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905031) (lf 3408255) (lf 135253218738246) (lf 14429905031)) (node (lf 67623924949019) (lf 9371765728147973521432) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564270233) (lf 9371909862027747311674) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979499) (lf 1126035157578367094) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319057) (lf 927828389891956766) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 9297942726354516951070) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 9150666042126304673878) (lf 14967070927) (lf 14967070927)) (node (lf 3162371) (lf 7453223274187839537166) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3473719) (lf 8560181047596826542106) (lf 1171591)) (node (lf 61026049777679) (lf 1080976068271767587) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 9298140890235679752232) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255266891) (lf 1157559254988521498) (lf 8255266891) (lf 8255266891))) (node (node (lf 113809185431687) (lf 3309929) (lf 115459861659686) (lf 113809185431687)) (node (lf 16443154597) (lf 6198817656675055681552) (lf 16443154597) (lf 16443154597)) (node (lf 16443416787) (lf 8855419039062914973748) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040563618513076) (lf 14094180434) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50031738740763) (lf 837748700024881168) (lf 16375513198) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 8043492070646436053020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 9371873840927309676616) (lf 121510733373595) (lf 121510733373595)) (node (lf 138005018534075) (lf 6125057699778824273932) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 125906229502117) (lf 981877083783626787) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 9371783745845017919518) (lf 581699) (lf 581699)) (node (lf 1827025) (lf 17247879201) (lf 1827025) (lf 1827025)) (node (lf 3547567) (lf 7453286324582622838798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728896516) (lf 3260743) (lf 91270471270436) (lf 1188989886728896516)) (node (lf 3288703017) (lf 1080977167783411779) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378695822) (lf 9298140892434703007788) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69826438324303) (lf 1157552658589745188) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 1125991174495911974) (lf 82209907429036952849072140)) (node (lf 135802505322675) (lf 7379472327789397770256) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804250415303) (lf 9150512902146787754038) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672183) (lf 108859033698337) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10478164998020239958042) (lf 711652308504789016) (lf 9224480031222948347974) (lf 10478164998020239958042)) (node (lf 12685058221) (lf 7379535384781250838556) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 9371900864724097204300) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 801717706868277260) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 127005338443943) (lf 1144008871808360492) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007083520135) (lf 9298140884738121613342) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892581) (lf 141296640311308) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 9076689875064563744782) (lf 3375385) (lf 3375385)))) (node (node (node (lf 81000834017446539126980612) (lf 3162451) (lf 127554355527716) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1144031961552699459) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 7600977388355065577518) (lf 14027448465) (lf 14027448465)) (node (lf 140753663295664) (lf 1157540564095877158) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14295670941) (lf 3539321) (lf 7748542335944778924082) (lf 14295670941)) (node (lf 3825541145) (lf 7896134284241535614992) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 8855337977568157040698) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 141301337931858) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844549646) (lf 981891931620196380) (lf 1126035154961088622) (lf 10551960982613844549646)) (node (lf 8523341855) (lf 9298140883638609985564) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 9371909873022863589454) (lf 16980353237) (lf 16980353237)) (node (lf 140204578889951) (lf 909804097925365772) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 89464347826477860678582308) (lf 1144009971319816227) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127557845983430) (lf 8855256902879259574312) (lf 127557845983430) (lf 127557845983430)) (node (lf 15503777959) (lf 891801246435426318) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 6125057707475405668378) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1161964990027087876) (lf 3506479) (lf 97866870046746) (lf 1161964990027087876)) (node (lf 3020201997) (lf 1135009369000796218) (lf 3020201997) (lf 3020201997)) (node (lf 120960239378634) (lf 8043708250025619996712) (lf 120960239378634) (lf 120960239378634)) (node (lf 136904835670185) (lf 1157522971104264218) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43432789811215) (lf 3473761) (lf 9003056033251550101540) (lf 43432789811215)) (node (lf 11363716799950966136868) (lf 1135043453861691427) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970819895490) (lf 9372026949020989390894) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1675405039931916340) (lf 1157559256599134258) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 117659959230598) (lf 119859854393379) (lf 13556891722) (lf 117659959230598)) (node (lf 12685107379) (lf 8855419023669752184856) (lf 12685107379) (lf 12685107379)) (node (lf 67626206978075) (lf 9371927876426256826426) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732002875) (lf 6567680478356856487948) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1351717) (lf 981891931754414110) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 6863008537417445982238) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 9372062999808240975958) (lf 17114587351) (lf 17114587351)) (node (lf 3227907) (lf 9002749776382260445198) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1630343) (lf 3391803) (lf 9224281848650087874586) (lf 1630343)) (node (lf 11879702695) (lf 1135019264605519939) (lf 11879702695) (lf 11879702695)) (node (lf 100949364644900102929432590) (lf 9372062974519473537064) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389533741) (lf 801730904430362660) (lf 8389533741) (lf 8389533741))) (node (node (lf 113811198828687) (lf 3244397) (lf 135251071254566) (lf 113811198828687)) (node (lf 65424633258023) (lf 6862900443329807499280) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 9298239976024551850036) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298276040562678857908) (lf 17248878696) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008792731) (lf 927820693310562320) (lf 137455463252086) (lf 102815008792731)) (node (lf 4094124061) (lf 9371657643955939688476) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066907) (lf 8855419050058031251528) (lf 122610245066907) (lf 122610245066907)) (node (lf 1135045111048782010) (lf 738667312084975628) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1026919682631073957) (lf 783720897659125804) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1663171) (lf 9150485867354883948574) (lf 1663171) (lf 1663171)) (node (lf 1810641) (lf 738678858970333196) (lf 1810641) (lf 1810641)) (node (lf 3326217) (lf 108861181181966) (lf 3326217) (lf 3326217)))) (node (node (node (lf 5033271307) (lf 3424585) (lf 747687705479266340) (lf 5033271307)) (node (lf 7583703081) (lf 1135020368882270286) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 9372080991117006307372) (lf 5436465225) (lf 5436465225)) (node (lf 13503584177088541573198) (lf 1125990077601628196) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 936836693155233932) (lf 3309941) (lf 115460666966066) (lf 936836693155233932)) (node (lf 12819292327) (lf 9150368766067990708240) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068499) (lf 8855401025763917086774) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310421687) (lf 1157560357452955718) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12684861595) (lf 1134990677303123992) (lf 9076743951245441122378) (lf 12684861595)) (node (lf 16980091053) (lf 9150422815860589019164) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 9298140910026889052236) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609204125884) (lf 111060070252556) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 127005875364007) (lf 918829986596020270) (lf 127005875364007) (lf 127005875364007)) (node (lf 7896134315035445444742) (lf 9298275992726942973982) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892547) (lf 1125988426924900364) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 909805197436993550) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112709673787525) (lf 3293523) (lf 137449960325156) (lf 112709673787525)) (node (lf 1378133375302656034) (lf 1117012562409111587) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948553) (lf 7822347324439237607470) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 141298385141798) (lf 16443662547) (lf 16443662547))) (node (node (lf 116560313417880) (lf 3219847) (lf 9076707909254282559538) (lf 116560313417880)) (node (lf 12416639145) (lf 9298239956233342550032) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 9298077849736501100602) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445145505848) (lf 141302814326888) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 122606218076303) (lf 1134992876326379548) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 6862945487022662680606) (lf 17114325179) (lf 17114325179)) (node (lf 16980353181) (lf 9371927887421373104206) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099733975230) (lf 1098955282677874700) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128105521160359) (lf 1135006070465789987) (lf 128105521160359) (lf 128105521160359)) (node (lf 99740291233317385855918146) (lf 7600896320263237877800) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642281) (lf 945844441963970574) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 7453223280784909303834) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 13020217476) (lf 3277107) (lf 111061009776666) (lf 13020217476)) (node (lf 12684992677) (lf 981894683016511560) (lf 12684992677) (lf 12684992677)) (node (lf 120960038027404) (lf 9371873823335123632168) (lf 120960038027404) (lf 120960038027404)) (node (lf 9150634525732254580904) (lf 1157533966220705818) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43433863536651) (lf 3162467) (lf 1125990074984284196) (lf 43433863536651)) (node (lf 12685058227) (lf 1144052852273938499) (lf 12685058227) (lf 12685058227)) (node (lf 64327672045651) (lf 7600878312461798129716) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028021) (lf 13288128545) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1515673) (lf 711647908310794256) (lf 127557442535506) (lf 1515673)) (node (lf 12819325107) (lf 6346391615862070296604) (lf 12819325107) (lf 12819325107)) (node (lf 67626072694811) (lf 8855355999663247949896) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243499579) (lf 8559928838321111941132) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10773132748219717271556) (lf 1144001175226703902) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1515697) (lf 7379535385880762466334) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 9372063002007264231514) (lf 17114587295) (lf 17114587295)) (node (lf 3293443) (lf 7453232281387094294542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2751668229) (lf 3440961) (lf 9076743924857162055706) (lf 2751668229)) (node (lf 11745419407) (lf 954876376337989699) (lf 11745419407) (lf 11745419407)) (node (lf 122609439695047) (lf 7527172396562072010796) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441600843820) (lf 11006910500) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 927837191354318991) (lf 3244399) (lf 909818391576526886) (lf 927837191354318991)) (node (lf 11437512784544570728486) (lf 8043492064049366286352) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65426781003847) (lf 9297996782744185028662) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 16509747233) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102265185861787) (lf 981863889644314640) (lf 9076707920249398837318) (lf 102265185861787)) (node (lf 8389107765) (lf 8043555121041219354652) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 9372026963314640552008) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084797) (lf 91268860657676) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1368103) (lf 927836086473162787) (lf 1368103) (lf 1368103)) (node (lf 12027664488512367419458) (lf 7896134291938117009438) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105561) (lf 801729253753634828) (lf 2105561) (lf 2105561)) (node (lf 3211535) (lf 9530359822) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155085) (lf 3244363) (lf 97867541135396) (lf 1155085)) (node (lf 11879702673) (lf 1080980466318344259) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 9150404811357684154414) (lf 7583965261) (lf 7583965261)) (node (lf 13503584176538449985582) (lf 11140382753) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10537345157) (lf 3309943) (lf 137450899849266) (lf 10537345157)) (node (lf 1515577) (lf 9371765723749927010320) (lf 1515577) (lf 1515577)) (node (lf 16577650899) (lf 9150566945342316298294) (lf 16577650899) (lf 16577650899)) (node (lf 140204310192311) (lf 1157540566511796298) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117414157133615939724) (lf 756690503801831452) (lf 1107996566927294538) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 7896107269240841109532) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 9298276018015710412876) (lf 8389369933) (lf 8389369933)) (node (lf 69827243728959) (lf 134149814779916) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1035923583082487942) (lf 963865983540813870) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 8043564134837543878696) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 738678859104550926) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 8560235084195285319694) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112710479093893) (lf 3490133) (lf 891802893555384356) (lf 112710479093893)) (node (lf 133603213631667) (lf 1144034160575987747) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 9150512897748741242926) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1157560355305472038) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282224793) (lf 3342715) (lf 1044932977467654194) (lf 12282224793)) (node (lf 12416622745) (lf 5829873772398985314328) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 9150512904345811009594) (lf 14564384981) (lf 14564384981)) (node (lf 136905641238745) (lf 1157562558757945448) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1318945) (lf 774706000279396382) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 6862963501421172195358) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 9298276019115222040654) (lf 6376087583) (lf 6376087583)) (node (lf 1056895) (lf 84671925010446) (lf 1056895) (lf 1056895))) (node (node (lf 8560118009301034123428) (lf 963870381587324982) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416455883) (lf 7527172394363048755240) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 88520216395790) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260711) (lf 9002749782979330211866) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 2483134469) (lf 3424565) (lf 134150754304026) (lf 2483134469)) (node (lf 846773498580074636) (lf 1144024264971190339) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523106831) (lf 9150548923247225389096) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007723) (lf 1157540563290570778) (lf 1007723) (lf 1007723))) (node (node (lf 9961593105863934074890) (lf 3309923) (lf 801732000519438374) (lf 9961593105863934074890)) (node (lf 12416622757) (lf 6198808649475800924176) (lf 12416622757) (lf 12416622757)) (node (lf 134704738771155) (lf 9371864822732938641460) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461493) (lf 13556596769) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 32437673631771) (lf 783705503086960656) (lf 137453047332946) (lf 32437673631771)) (node (lf 12550824091) (lf 6862900449926877265948) (lf 12550824091) (lf 12550824091)) (node (lf 121510733439179) (lf 7896134315027861192776) (lf 121510733439179) (lf 121510733439179)) (node (lf 13946297033705294348346) (lf 6125012663782550487052) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 125905692598437) (lf 900812289283219496) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105521) (lf 8043618172535514284062) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 9372081028500401651824) (lf 729121) (lf 729121)) (node (lf 3416479) (lf 9076545759876487626766) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4899282961) (lf 3547567) (lf 9224416956638909235226) (lf 4899282961)) (node (lf 3288719405) (lf 981897974504865827) (lf 3288719405) (lf 3288719405)) (node (lf 999913480378728646) (lf 9371864818334892130348) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 62129856929871) (lf 909817295487451172) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 26939175854093) (lf 3342703) (lf 9002956955159259398182) (lf 26939175854093)) (node (lf 12416639143) (lf 9371657637358869921808) (lf 12416639143) (lf 12416639143)) (node (lf 12618104422856248672326) (lf 9371864823832450269238) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1684412239320891446) (lf 17249026170) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 119859250970779) (lf 1134986279256350736) (lf 1044943972583931974) (lf 119859250970779)) (node (lf 12685107381) (lf 8043591149838238384156) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 8855365009061525962828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389566525) (lf 747674511339733004) (lf 8389566525) (lf 8389566525))) (node (node (lf 1324087979945549858) (lf 1080958476085461027) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 118211393167559) (lf 8043735266125826129950) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 909815644810723340) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375377) (lf 7453376396575170412558) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42333143965709) (lf 3359055) (lf 801730901007810596) (lf 42333143965709)) (node (lf 16174686381) (lf 981902379597906006) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 9371783754641110941742) (lf 7583965201) (lf 7583965201)) (node (lf 7584210993) (lf 891803996489564198) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295441541) (lf 3424633) (lf 891810590136778802) (lf 14295441541)) (node (lf 8120639543) (lf 7896107262643771342864) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 9298276005921082507318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957968232630) (lf 1157560357721391178) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 52231030431771) (lf 918820090991108124) (lf 1126015363751723090) (lf 52231030431771)) (node (lf 4228309023) (lf 8043735265026314502172) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 8043744299713359953998) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634747966) (lf 891789699415851020) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2751782949) (lf 1080959575597277230) (lf 2751782949) (lf 2751782949)) (node (lf 128107668906183) (lf 9371729708147047514152) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 801729253887852558) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 9003056021156922195982) (lf 3408159) (lf 3408159)))) (node (node (node (lf 918820095555379332) (lf 3473751) (lf 909817292064899108) (lf 918820095555379332)) (node (lf 133053390684339) (lf 1117024657037197379) (lf 133053390684339) (lf 133053390684339)) (node (lf 1522266157712302146) (lf 9371900848231422787630) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9224480056519836713138) (lf 17248436274) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905049) (lf 3506557) (lf 115462009143366) (lf 14429905049)) (node (lf 16711622809) (lf 6862900447727854010392) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 8043744288718243676218) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 141304022384750) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270353) (lf 878304192522305566) (lf 270353) (lf 270353)) (node (lf 516157) (lf 7895990176750040891422) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 8855419057754612645974) (lf 8523604047) (lf 8523604047)) (node (lf 2105599) (lf 9224065669270903930894) (lf 2105599) (lf 2105599))) (node (node (lf 1044936280432255140) (lf 1144014369366499382) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 119860593516738) (lf 9298059825442386935848) (lf 119860593516738) (lf 119860593516738)) (node (lf 136904835915945) (lf 1157560353694859278) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457321) (lf 7305658335394219212826) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 9002758790178584969242) (lf 548869)) (node (lf 1523886) (lf 981886979388497978) (lf 1523886) (lf 1523886)) (node (lf 5167996941) (lf 9298077839840896450600) (lf 5167996941) (lf 5167996941)) (node (lf 136905372803273) (lf 747686059164614682) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 25839664226315) (lf 3375457) (lf 945846089083928612) (lf 25839664226315)) (node (lf 64324987412517) (lf 1144046255204073507) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206034056162730178) (lf 9371927869829187059758) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329169461) (lf 1157540564901183538) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100066162573446) (lf 3473791) (lf 137452242026566) (lf 100066162573446)) (node (lf 11584834534455804051482) (lf 8043618169236979400728) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711884953) (lf 8855419042361449857082) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979483) (lf 1157562559697469558) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 303139) (lf 954849988058832926) (lf 303139) (lf 303139)) (node (lf 1564849) (lf 9371729702649489375262) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 9298239994716249522262) (lf 17114587355) (lf 17114587355)) (node (lf 3187075) (lf 7748371179367729233934) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 891797395997245466) (lf 11208351879)) (node (lf 61027123585039) (lf 1080976068271767619) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028197523471) (lf 9371927866530652176424) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389533803) (lf 1157560354500165658) (lf 8389533803) (lf 8389533803))) (node (node (lf 113811198713999) (lf 3342697) (lf 127554489745446) (lf 113811198713999)) (node (lf 9002857885867424759972) (lf 6420178585559972954128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449557) (lf 9150566944242804670516) (lf 16443449557) (lf 16443449557)) (node (lf 9298276040563618382004) (lf 14093918290) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 50031738707979) (lf 900799095143686160) (lf 16509747310) (lf 50031738707979)) (node (lf 1548349) (lf 8855148809891132719132) (lf 1548349) (lf 1548349)) (node (lf 138003542139035) (lf 8855401035659521736776) (lf 138003542139035) (lf 138003542139035)) (node (lf 1144052860663513306) (lf 90169349013516) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 125905692565637) (lf 1080956277062393896) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 7600959365160463040542) (lf 614467) (lf 614467)) (node (lf 2105567) (lf 725157614727577612) (lf 2105567) (lf 2105567)) (node (lf 3178761) (lf 7748434229762512535566) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188989886728962052) (lf 3293511) (lf 7305658340891777351716) (lf 1188989886728962052)) (node (lf 3288702993) (lf 1117005965339246659) (lf 3288702993) (lf 3288702993)) (node (lf 999912930287337614) (lf 9150666019036560490540) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69826438324271) (lf 141298250924068) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 97316511015053) (lf 3539313) (lf 9224471006431507546150) (lf 97316511015053)) (node (lf 12282388647) (lf 7379481334988652527632) (lf 12282388647) (lf 12282388647)) (node (lf 14564384967) (lf 9298086854736732602422) (lf 14564384967) (lf 14564384967)) (node (lf 136905775440087) (lf 108860309094470) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 85837127663781805736280076) (lf 756688304778575896) (lf 8560235117180634153034) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 7822257242551085383708) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 8855401037858544992332) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606975676) (lf 9002812825677532119052) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 127005875314855) (lf 819750794189783086) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023109831) (lf 9371927861033094037534) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990885) (lf 1157559254048997388) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 9224263827654508593166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 81000834017453136196747268) (lf 3195219) (lf 11006754852) (lf 81000834017453136196747268)) (node (lf 32439284441139) (lf 1080983764853276707) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 8043699246124900122670) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 1044926383820439590) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14295670917) (lf 3162491) (lf 8560199075189475590194) (lf 14295670917)) (node (lf 8120639529) (lf 8043708236831480463376) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 9150485882748046737466) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393833) (lf 1157559258746617938) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10671579279) (lf 1080949679992627228) (lf 10671579279) (lf 10671579279)) (node (lf 12819325111) (lf 9371927859933582409756) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 8855419053356566134862) (lf 14832803997) (lf 14832803997)) (node (lf 140204578889919) (lf 9002920912068589207564) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 97318121824421) (lf 1144009971319988270) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874766045382) (lf 9150404808059149271080) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1108013067185733798) (lf 1157533965415399438) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3227941) (lf 6567779565245240213530) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 7748434236359582302234) (lf 1106053)) (node (lf 11068316686594672459788) (lf 1144016568389681187) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 990906280989769868) (lf 8855364989270316662824) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579048063176) (lf 10805788698) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 43433863553039) (lf 3490145) (lf 9076843009546522525732) (lf 43433863553039)) (node (lf 101716973740197) (lf 1135043453861691459) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089990970954113218) (lf 9298276001523035996206) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1675407238955171892) (lf 1157560356110778418) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 117659959279750) (lf 139651063988259) (lf 134153975529546) (lf 117659959279750)) (node (lf 12685107355) (lf 9372026936926361485336) (lf 12685107355) (lf 12685107355)) (node (lf 52232909905947) (lf 9150666026733141884986) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727731871803) (lf 78074720927756) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 88253503491431971867082756) (lf 1080950779503992862) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548465) (lf 8043600158137004769310) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 9150666044325327929434) (lf 14967038111) (lf 14967038111)) (node (lf 3252619) (lf 9076536752677232869390) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 8560235090792355086362) (lf 13356032135)) (node (lf 11879702671) (lf 1144026463994478627) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300615) (lf 9372080988917983051816) (lf 114912858300615) (lf 114912858300615)) (node (lf 7583932461) (lf 1157522971775352868) (lf 7583932461) (lf 7583932461))) (node (node (lf 783713206245908614) (lf 3342701) (lf 137450094542886) (lf 783713206245908614)) (node (lf 65425170161703) (lf 7379409277394614468624) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254343) (lf 9372026952319524274228) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1319022) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 954842291477438480) (lf 7748542346939895201862) (lf 120407194837147)) (node (lf 8389107771) (lf 6862945485923151052828) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356811) (lf 9150566955237920948296) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052310303523002) (lf 9002749775282748817420) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1026915284316102788) (lf 900814488306475052) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1728707) (lf 8855355976573503766558) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 747674506507853836) (lf 2105565) (lf 2105565)) (node (lf 3178765) (lf 111060204470286) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1812062219) (lf 3457353) (lf 9002758795676143108132) (lf 1812062219)) (node (lf 7583703057) (lf 1144027563506122787) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 7600869301964008489006) (lf 7583965263) (lf 7583965263)) (node (lf 13503584177088541573166) (lf 1157562554194542628) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 7674638256168252850316) (lf 3211639) (lf 127555295051826) (lf 7674638256168252850316)) (node (lf 16577454263) (lf 9297942718657935556624) (lf 16577454263) (lf 16577454263)) (node (lf 14967038163) (lf 9150548930943806783542) (lf 14967038163) (lf 14967038163)) (node (lf 135805995245751) (lf 1126008769299300422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14832345243) (lf 1143997876692082712) (lf 1044946171607187530) (lf 14832345243)) (node (lf 16980091037) (lf 9297996768450533867548) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 9150666036628746534988) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 115458116829196) (lf 2089087) (lf 2089087))) (node (node (lf 127005338427527) (lf 927837185984806947) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486430125394151096454) (lf 7379481348182792060968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 1157562552583929868) (lf 1990851) (lf 1990851)) (node (lf 3277083) (lf 9002920913168100835342) (lf 3277083) (lf 3277083)))) (node (node (node (lf 95118293082253) (lf 3342675) (lf 7453376408669798318116) (lf 95118293082253)) (node (lf 1378133375436873762) (lf 1117012562409111619) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027399313) (lf 7896134300734210031662) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 1098969579348983846) (lf 16443662515) (lf 16443662515))) (node (node (lf 116560313385092) (lf 3244411) (lf 9224281861844227407922) (lf 116560313385092)) (node (lf 12416639129) (lf 9372026932528314974224) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 9371864826031473524794) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955257345633878072) (lf 1157559260223012968) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12819095695) (lf 1144000075715076124) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 7379454321087469649950) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 9150666037728258162766) (lf 1826911) (lf 1826911)) (node (lf 1153061709118423230) (lf 1125976880844750860) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 128104984289445) (lf 1135006070465912884) (lf 128104984289445) (lf 128104984289445)) (node (lf 99740291179273090748661770) (lf 8043618178033072422952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 1157540562485264398) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 7748371185964799000602) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1089541) (lf 3309875) (lf 115459056353306) (lf 1089541)) (node (lf 11611185293) (lf 1080973869248479299) (lf 11611185293) (lf 11611185293)) (node (lf 120960239378572) (lf 8043735271623384268840) (lf 120960239378572) (lf 120960239378572)) (node (lf 9150666052579047833768) (lf 909815645750247450) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43433863667727) (lf 3195235) (lf 9224480012531250675748) (lf 43433863667727)) (node (lf 12148170917) (lf 1144052856904466556) (lf 12148170917) (lf 12148170917)) (node (lf 12544308438262711230546) (lf 8855256909476329340980) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641205973) (lf 13288874054) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1777817) (lf 711647910458277904) (lf 14093762642) (lf 1777817)) (node (lf 12819325083) (lf 6420178592157042720796) (lf 12819325083) (lf 12819325083)) (node (lf 67626072629275) (lf 9150503904843137646664) (lf 67626072629275) (lf 67626072629275)) (node (lf 67627146502203) (lf 639588120282644492) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 10773132750418740527108) (lf 1144001175226966046) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1515681) (lf 7527109338470707314718) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 9372081016405773746266) (lf 778329) (lf 778329)) (node (lf 3318163) (lf 7748380186566983991310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899282949) (lf 3473729) (lf 9224317877447106904090) (lf 4899282949)) (node (lf 12819226767) (lf 963883575726948387) (lf 12819226767) (lf 12819226767)) (node (lf 113813078204559) (lf 7600977387255553949740) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639371844128178220) (lf 17248321572) (lf 1639371844128178220) (lf 1639371844128178220))) (node (node (lf 927837191354310790) (lf 3260783) (lf 9002920926362240368678) (lf 927837191354310790)) (node (lf 101717107957927) (lf 8855148803294062952464) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 8855337975369133785142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 16510099574) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119857371906203) (lf 1080943082922598416) (lf 9224281872839343685702) (lf 119857371906203)) (node (lf 4094009373) (lf 6862972507520915324956) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 9372062992111659581512) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615709) (lf 7305658327697637818380) (lf 8389615709) (lf 8389615709))) (node (node (lf 30239724216359) (lf 927836086473351212) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468216364308684866) (lf 8855364983772758523934) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1777825) (lf 10805673996) (lf 1777825) (lf 1777825)) (node (lf 3244303) (lf 134149948997646) (lf 3244303) (lf 3244303)))) (node (node (node (lf 15944059559947) (lf 3260747) (lf 7305712384087305895972) (lf 15944059559947)) (node (lf 16174686383) (lf 1144030862041055299) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 7600896323561772761134) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 11141390374) (lf 1974385) (lf 1974385))) (node (node (lf 12147990681) (lf 3342711) (lf 7453376416366379712562) (lf 12147990681)) (node (lf 3825655861) (lf 8043618164838932889616) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 9298140897932261146678) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 1157552661139882058) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302559) (lf 783712101566103580) (lf 1126010965705211978) (lf 1302559)) (node (lf 4228341791) (lf 8043681221830785957916) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 9372062994310682837068) (lf 6241755165) (lf 6241755165)) (node (lf 69827243663455) (lf 135249326424076) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1035927981128999046) (lf 981880382318559267) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7047028807) (lf 8855220874082240544808) (lf 7047028807) (lf 7047028807)) (node (lf 16443547813) (lf 747686058359308302) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 945833994456023054) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112711552835717) (lf 3539285) (lf 9076689887159191650340) (lf 112711552835717)) (node (lf 102266796671155) (lf 1144034160575987779) (lf 102266796671155) (lf 102266796671155)) (node (lf 50033618231379) (lf 9298086850338686091310) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 1125991177113255974) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429708441) (lf 3391869) (lf 9076843017243103920178) (lf 14429708441)) (node (lf 16711622837) (lf 6198808653873847435288) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 9298086856935755857978) (lf 14564384969) (lf 14564384969)) (node (lf 136905641107641) (lf 141303619682414) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270367) (lf 783713199668355102) (lf 270367) (lf 270367)) (node (lf 17114325167) (lf 8043555122140730982430) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 9372062995410194464846) (lf 6376054863) (lf 6376054863)) (node (lf 1056893) (lf 7305604285601620901902) (lf 1056893) (lf 1056893))) (node (node (lf 1044931881915957412) (lf 981884780365135907) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 981897982156300482) (lf 7600959370658021179432) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1621357445551554600) (lf 141296774529038) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309863) (lf 9076536759274302636058) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1155205) (lf 3359031) (lf 135250265948186) (lf 1155205)) (node (lf 1433647) (lf 927853678659469347) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 9371909852132142661672) (lf 61028197556295) (lf 61028197556295)) (node (lf 876619) (lf 1157552657918656538) (lf 876619) (lf 876619))) (node (node (lf 9961593105864873598986) (lf 3342691) (lf 9076599816266155704358) (lf 9961593105864873598986)) (node (lf 16443187381) (lf 6862891436130552741904) (lf 16443187381) (lf 16443187381)) (node (lf 14564368595) (lf 9150512901047276126260) (lf 14564368595) (lf 14564368595)) (node (lf 139104664330421) (lf 13557047370) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029859676187) (lf 783705504496336912) (lf 15570157672) (lf 50029859676187)) (node (lf 16845856947) (lf 7379409283991684235292) (lf 16845856947) (lf 16845856947)) (node (lf 138003542139091) (lf 8855365006862502707272) (lf 138003542139091) (lf 138003542139091)) (node (lf 13946306040904549089338) (lf 6567734521552385032204) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 99517145063557) (lf 927833887450095656) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105505) (lf 8855274911780210950174) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 9372081032898448162936) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3449251) (lf 9224119712466432475150) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899282969) (lf 3162439) (lf 1107970178648227866) (lf 4899282969)) (node (lf 3288719401) (lf 981897974504865859) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 7896134299634698403884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 1157536165915082788) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473615) (lf 3375473) (lf 9224317884044176670758) (lf 3288473615)) (node (lf 16577405111) (lf 7379454313390888255504) (lf 16577405111) (lf 16577405111)) (node (lf 119311441748167) (lf 7822347328837284118582) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684415537855774774) (lf 1157536168196784198) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1286173) (lf 1134986279256612880) (lf 9076843028238220197958) (lf 1286173)) (node (lf 12685107373) (lf 6863008536317934354460) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 9150512914241415659596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 9224119711366920847372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1324087980348203042) (lf 1080958476085649452) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127007486189767) (lf 8043744273325080887326) (lf 127007486189767) (lf 127007486189767)) (node (lf 876611) (lf 945844441829752844) (lf 876611) (lf 876611)) (node (lf 3440913) (lf 7748524301755060109326) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42334217707533) (lf 3440975) (lf 108862657576996) (lf 42334217707533)) (node (lf 11879653521) (lf 1080981565829988419) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 7600959373956556062766) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991730552880) (lf 1157533967026012198) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14295670937) (lf 3449251) (lf 9002902918560800620594) (lf 14295670937)) (node (lf 3825639465) (lf 9150485859658302554128) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 9372062982216054931510) (lf 1777753) (lf 1777753)) (node (lf 9150697582724241866934) (lf 1157562556744679498) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10551960966121102983182) (lf 927827290380328988) (lf 1108013059601711208) (lf 10551960966121102983182)) (node (lf 8523341879) (lf 8855401011470265925660) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 8855401038958056620110) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186634616894) (lf 9224263826554996965388) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727112241189) (lf 1116988373153112110) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874766045382) (lf 7379517376979811090472) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15638257831) (lf 1157522970298957838) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 9076842997451894620174) (lf 3490079) (lf 3490079)))) (node (node (node (lf 918828891648401540) (lf 3539287) (lf 9002920925262728740900) (lf 918828891648401540)) (node (lf 133053390700723) (lf 1117024662070427760) (lf 133053390700723) (lf 133053390700723)) (node (lf 1522266157846519874) (lf 8043744282121173909550) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2007157) (lf 891810593559330866) (lf 2007157) (lf 2007157))) (node (node (lf 12282224775) (lf 3539325) (lf 127556637229126) (lf 12282224775)) (node (lf 1531963) (lf 8043492068447412797464) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 8855401027962940342330) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302006923448) (lf 1108019659557224564) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319071) (lf 900806791725080606) (lf 1319071) (lf 1319071)) (node (lf 516153) (lf 8043564129339985739806) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 9150566962934502342742) (lf 6375989279) (lf 6375989279)) (node (lf 2105597) (lf 6125057700878335901710) (lf 2105597) (lf 2105597))) (node (node (lf 12550791341) (lf 1144021519950659638) (lf 12550791341) (lf 12550791341)) (node (lf 1679437) (lf 9371846801737359360040) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 1125988427059118094) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375405) (lf 7453232287984164061210) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286731) (lf 3440943) (lf 9076545766473557393434) (lf 286731)) (node (lf 1417261) (lf 981891933633462330) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9371864816135868874792) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 1157516374034399258) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43431850270731) (lf 3408225) (lf 9224317882944665042980) (lf 43431850270731)) (node (lf 11363464596172608782372) (lf 1144046255204073539) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 981902380739748034) (lf 9150666020136072118318) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1675407239156768852) (lf 1157552659529269298) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 117658348617862) (lf 3506559) (lf 115462277578826) (lf 117658348617862)) (node (lf 11585104751533025091634) (lf 7527172385566955733016) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1794139) (lf 9150566947541339553850) (lf 1794139) (lf 1794139)) (node (lf 69827377979451) (lf 6051171644292049518604) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 319523) (lf 963857187447791646) (lf 319523) (lf 319523)) (node (lf 1564833) (lf 6862999530218191224862) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 9372026971011221946454) (lf 14967070879) (lf 14967070879)) (node (lf 3195139) (lf 8560027918612425900046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 9076689881661633511450) (lf 13355835527)) (node (lf 11142112670088899641358) (lf 1117004865827602467) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100949364644900102929465414) (lf 9298239969427482083368) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584178221) (lf 1157562553523453978) (lf 7584178221) (lf 7584178221))) (node (node (lf 96217938911367) (lf 3178861) (lf 11140972582) (lf 96217938911367)) (node (lf 1499191) (lf 6641539514444890226704) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716114) (lf 9298140896832749518900) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9150688575524852891828) (lf 17248698450) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10404369013426366930954) (lf 918813493921341456) (lf 16778215534) (lf 10404369013426366930954)) (node (lf 4094124085) (lf 9150296715071022415900) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066955) (lf 9150548940839411433544) (lf 122610245066955) (lf 122610245066955)) (node (lf 1144052860663513274) (lf 7453223273088327909388) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 125906229436549) (lf 1116985074618228776) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 7896107270340352737310) (lf 680003) (lf 680003)) (node (lf 1826977) (lf 725164211797442572) (lf 1826977) (lf 1826977)) (node (lf 3211529) (lf 801718806379905038) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006739467) (lf 3342663) (lf 7453232293481722200100) (lf 1006739467)) (node (lf 7583703085) (lf 1135020364117164067) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 9372026947921477763116) (lf 1712209) (lf 1712209)) (node (lf 61030076637231) (lf 1157559255659610148) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 114910844559501) (lf 3178869) (lf 108863597101106) (lf 114910844559501)) (node (lf 135801968418983) (lf 7895990169053459496976) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577667287) (lf 9371873831031705026614) (lf 16577667287) (lf 16577667287)) (node (lf 136905775308983) (lf 141300532625478) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164998020239958028) (lf 927825091357073432) (lf 945866979804856394) (lf 10478164998020239958028)) (node (lf 16980091061) (lf 8043618171436002656284) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 9298122895628379537484) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345000124) (lf 9076599801972504543244) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127004935774343) (lf 837765192699297838) (lf 127004935774343) (lf 127004935774343)) (node (lf 127007486173319) (lf 9298239963929923944478) (lf 127007486173319) (lf 127007486173319)) (node (lf 1876163) (lf 1107974028415385612) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 7748542316153569624078) (lf 3424537) (lf 3424537)))) (node (node (node (lf 86321394720901) (lf 3227987) (lf 134151425392676) (lf 86321394720901)) (node (lf 11289668611578937106466) (lf 1080983764853276739) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 16174948557) (lf 9298077843139431333934) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 1157552658723962918) (lf 16577896691) (lf 16577896691))) (node (node (lf 98966516727940) (lf 3187075) (lf 909824988646293554) (lf 98966516727940)) (node (lf 8120639513) (lf 9150512881256066826256) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 8043699252721969889338) (lf 5973385289) (lf 5973385289)) (node (lf 66528440393785) (lf 1157560358258262098) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12819095707) (lf 1116978477548462108) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 9298239962830412316700) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 9150566958536455831630) (lf 16980353229) (lf 16980353229)) (node (lf 1153061709118619870) (lf 9076842996352382992396) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 101716168335525) (lf 981883680853491747) (lf 101716168335525) (lf 101716168335525)) (node (lf 127557846040777) (lf 9371765736944066543656) (lf 127557846040777) (lf 127557846040777)) (node (lf 1908841) (lf 909815644944941070) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 90170288537626) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 801725403449671706) (lf 1597573)) (node (lf 11879686309) (lf 1144016568389754938) (lf 11879686309) (lf 11879686309)) (node (lf 114362968260748) (lf 9150512894450206359592) (lf 114362968260748) (lf 114362968260748)) (node (lf 9150666052579048063144) (lf 17248239642) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 25840603750411) (lf 3514795) (lf 9224416962136467374116) (lf 25840603750411)) (node (lf 12416622771) (lf 1144050653250650179) (lf 12416622771) (lf 12416622771)) (node (lf 1744981) (lf 9372062977818008420398) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 1125997774183022642) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1253401) (lf 684626312694005776) (lf 135253487173706) (lf 1253401)) (node (lf 16845873339) (lf 9372080980121890029592) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694859) (lf 9298239979323086733370) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243630683) (lf 7305550241306580729868) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 10773132750418941878306) (lf 1080950779504255006) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1548449) (lf 9150404802561591132190) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 9298239996915272777818) (lf 17114587343) (lf 17114587343)) (node (lf 3260675) (lf 9224110705267177717774) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1677860869) (lf 3375425) (lf 945840591525789722) (lf 1677860869)) (node (lf 97318524477583) (lf 1144026463994478659) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 9371765739143089799212) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389238829) (lf 11006148641) (lf 8389238829) (lf 8389238829))) (node (node (lf 927828394321764486) (lf 3162479) (lf 891803993067012134) (lf 927828394321764486)) (node (lf 11437260579666835947558) (lf 7600770206279531741200) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 52232641470535) (lf 9372062981116543303732) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827109511255) (lf 2105454) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073885339) (lf 963849490866397200) (lf 8560199086184591867974) (lf 120409073885339)) (node (lf 4094074925) (lf 8043537106642709839900) (lf 4094074925) (lf 4094074925)) (node (lf 122610245001371) (lf 9371927884122838220872) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072701) (lf 9076536751577721241612) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682362613892) (lf 918828887084204067) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630279) (lf 9298077834343338311710) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 747686058225090572) (lf 1810593) (lf 1810593)) (node (lf 3244301) (lf 115458251046926) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5033287691) (lf 3162443) (lf 9076545771971115532324) (lf 5033287691)) (node (lf 11879702701) (lf 1144027563506122819) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 7600878309163263246382) (lf 5436465169) (lf 5436465169)) (node (lf 13503521126143666798638) (lf 801732003941990438) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 936845490254913678) (lf 3252619) (lf 11946278962) (lf 936845490254913678)) (node (lf 16577388711) (lf 9371729694952907980816) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 9298122883533751631926) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 1157562556476244038) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 121508719730843) (lf 711654507528044572) (lf 9076843030437243453514) (lf 121508719730843)) (node (lf 1564735) (lf 9371783744745506291740) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 9298239989218691383372) (lf 8389369941) (lf 8389369941)) (node (lf 69827243729007) (lf 127552744914956) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 819750800968704134) (lf 927837185984978990) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8486466154191170060422) (lf 7600842277067709333544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 133056343867586) (lf 725164211931660302) (lf 133056343867586) (lf 133056343867586)) (node (lf 3293467) (lf 9076707889463073259534) (lf 3293467) (lf 3293467)))) (node (node (node (lf 112710479126669) (lf 3391829) (lf 7748524313849688014884) (lf 112710479126669)) (node (lf 102816619602099) (lf 1135026961187029027) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948497) (lf 8043708253324154880046) (lf 16174948497) (lf 16174948497)) (node (lf 16846348531) (lf 1157559255793827878) (lf 16846348531) (lf 16846348531))) (node (node (lf 116560313417860) (lf 3277179) (lf 8560235103986494619698) (lf 116560313417860)) (node (lf 16711622839) (lf 9372062961325334003728) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 7896134307331279798330) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554793) (lf 1157560359734657128) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14966579343) (lf 1144000075715338268) (lf 14966579343) (lf 14966579343)) (node (lf 12819292319) (lf 8043537107742221467678) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 9298239990318203011150) (lf 6376087639) (lf 6376087639)) (node (lf 1153061708849987774) (lf 6051225688587089690638) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 128105521160357) (lf 1144013269854871604) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291233316286277107722) (lf 8855274917277769089064) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500509225) (lf 1044923633766301710) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 8560027925209495666714) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 106501) (lf 3326259) (lf 127553684439066) (lf 106501)) (node (lf 12684992653) (lf 1117002666804314179) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 8855392010868080934952) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 1157536165243994138) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9961448981879765196810) (lf 3228003) (lf 97867675353126) (lf 9961448981879765196810)) (node (lf 134702322573477) (lf 6715299469142098378768) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262711230546) (lf 9371765743541136310324) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641074869) (lf 13288611910) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14564139161) (lf 756683906732064784) (lf 134154512400466) (lf 14564139161)) (node (lf 16845889723) (lf 6641539521041959993372) (lf 16845889723) (lf 16845889723)) (node (lf 104576584825608357357961290) (lf 9298077857433082495048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13946306041455445885018) (lf 9076437672385918910476) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 99517413531813) (lf 774711499381112872) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105529) (lf 7822257243650597011486) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 9298276037806919712880) (lf 761945) (lf 761945)) (node (lf 3326211) (lf 747675610851360782) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2751668241) (lf 3506497) (lf 1044919783328120858) (lf 2751668241)) (node (lf 855780697969049742) (lf 963883575726948419) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439694991) (lf 8043699245025388494892) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639378441197944876) (lf 891802896977936420) (lf 1639378441197944876) (lf 1639378441197944876))) (node (node (lf 1187857) (lf 3285391) (lf 9076707902657212792870) (lf 1187857)) (node (lf 12416639155) (lf 9150296708473952649232) (lf 12416639155) (lf 12416639155)) (node (lf 12617996333166656897094) (lf 9150485880549023481910) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1684415537923154006) (lf 17248993398) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 981886983952629915) (lf 1080943082922860560) (lf 945864780781600838) (lf 981886983952629915)) (node (lf 8389107757) (lf 9371729701549977747484) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 9372081006510169096264) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615677) (lf 7453232280287582666764) (lf 8389615677) (lf 8389615677))) (node (node (lf 10846928735012546469922) (lf 981879282806915107) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1468220762355195970) (lf 9150512888952648220702) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2105553) (lf 17248124940) (lf 2105553) (lf 2105553)) (node (lf 3293455) (lf 135249460641806) (lf 3293455) (lf 3293455)))) (node (node (node (lf 15944059559941) (lf 3293515) (lf 7453286336677250744356) (lf 15944059559941)) (node (lf 11879686313) (lf 981902372551442467) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 8043618181331607306286) (lf 7583965257) (lf 7583965257)) (node (lf 7584211049) (lf 11141128230) (lf 7584211049) (lf 7584211049))) (node (node (lf 14295474329) (lf 3375481) (lf 7748524321546269409330) (lf 14295474329)) (node (lf 3825655849) (lf 7527172381168909221904) (lf 3825655849) (lf 3825655849)) (node (lf 14967038151) (lf 9150666024534118629430) (lf 14967038151) (lf 14967038151)) (node (lf 9372063017957968363734) (lf 141300801060938) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 34636696870927) (lf 878304192388087836) (lf 1044950569653698642) (lf 34636696870927)) (node (lf 8523341883) (lf 8855355975473992138780) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 9372081008709192351820) (lf 8389369885) (lf 8389369885)) (node (lf 69827243663423) (lf 137448349712396) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1035927981531652230) (lf 981880382318731310) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12101532535098593321030) (lf 9150368779262130241576) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 134155989721252) (lf 747675612126429198) (lf 134155989721252) (lf 134155989721252)) (node (lf 3490077) (lf 9002956941965119864846) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112711552966797) (lf 3359063) (lf 9224263839749136498724) (lf 112711552966797)) (node (lf 1089973376620331187) (lf 1144034165206794330) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12470404365078758056002) (lf 9371873826633658515502) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16846315699) (lf 1157562554328760358) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175623) (lf 3416479) (lf 1125997771565678642) (lf 12282175623)) (node (lf 12416524441) (lf 6862891440528599253016) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 9371873833230728282170) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360920) (lf 141303753916526) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270365) (lf 783713201077731358) (lf 270365) (lf 270365)) (node (lf 17114325151) (lf 7379481342685233922078) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 9372081009808703979598) (lf 8523604055) (lf 8523604055)) (node (lf 1056889) (lf 7748326143371455447054) (lf 1056889) (lf 1056889))) (node (node (lf 1044936279962468516) (lf 1116992771199623222) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 113263389532354) (lf 7896107275837910876200) (lf 113263389532354) (lf 113263389532354)) (node (lf 1621361843598065704) (lf 1157559254183215118) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326247) (lf 9224110711864247484442) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 11074117765) (lf 3408183) (lf 137449289236506) (lf 11074117765)) (node (lf 26941189316623) (lf 963882476215304227) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 8855419032465845207080) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255299691) (lf 88521021702170) (lf 8255299691) (lf 8255299691))) (node (node (lf 87420906365063) (lf 3178857) (lf 108862791794726) (lf 87420906365063)) (node (lf 12685058213) (lf 7379400270195359711248) (lf 12685058213) (lf 12685058213)) (node (lf 134705007206611) (lf 9298086853637220974644) (lf 134705007206611) (lf 134705007206611)) (node (lf 134705544077493) (lf 17248632906) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 50029725442059) (lf 810727102260609040) (lf 134155988795496) (lf 50029725442059)) (node (lf 138001260109979) (lf 7822131141761518780444) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439131) (lf 9150512912042392404040) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067032763) (lf 84671790792716) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125905424130181) (lf 954855485616971816) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445588753034933305504) (lf 9150422816960100646942) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 141296773898254) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 97866064740366) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188972293469110276) (lf 3211591) (lf 1125984577426145306) (lf 1188972293469110276)) (node (lf 3288719377) (lf 981897981551394894) (lf 3288719377) (lf 3288719377)) (node (lf 936862535504150670) (lf 8043708252224643252268) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69826572574767) (lf 945846092506480676) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957263) (lf 3457393) (lf 1098969576329035814) (lf 5435957263)) (node (lf 105015642841255) (lf 8043537100045640073232) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415315) (lf 7896134305132256542774) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775538391) (lf 1157540566243360838) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 51129237069837) (lf 1143993478645309456) (lf 1107994367904038982) (lf 51129237069837)) (node (lf 12685107357) (lf 7896026204447548293148) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 9298086866831360507980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 97865930522636) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 100617059377319) (lf 1135001672419213347) (lf 100617059377319) (lf 100617059377319)) (node (lf 113812943986823) (lf 8855419026968287068190) (lf 113812943986823) (lf 113812943986823)) (node (lf 876579) (lf 1157540562351046668) (lf 876579) (lf 876579)) (node (lf 3457297) (lf 8560181040999756775438) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42334217805837) (lf 3457359) (lf 111061680865316) (lf 42334217805837)) (node (lf 16174686377) (lf 1117010363385823299) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 8855337970971087274030) (lf 14027448521) (lf 14027448521)) (node (lf 140753663492304) (lf 1157536166049300518) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 12147990661) (lf 3473785) (lf 9076689894855773044786) (lf 12147990661)) (node (lf 3825639449) (lf 9298077826646756917264) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 9372080996614564446262) (lf 5973401685) (lf 5973401685)) (node (lf 9372063017957162926262) (lf 1157552661676752978) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10551960982613844549658) (lf 963856087936163868) (lf 1126027458379628648) (lf 10551960982613844549658)) (node (lf 4228243487) (lf 8855419025868775440412) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 9150548944137946316878) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186097745982) (lf 7748542315054057996300) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7046766631) (lf 1135002771930857507) (lf 7046766631) (lf 7046766631)) (node (lf 118761216090310) (lf 7896026211044618059816) (lf 118761216090310) (lf 118761216090310)) (node (lf 16577781959) (lf 10805690382) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 1125977980356378638) (lf 3522847) (lf 3522847)))) (node (node (node (lf 918828892453732493) (lf 3359067) (lf 9076707901557701165092) (lf 918828892453732493)) (node (lf 1482805) (lf 1135039055815114787) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 8855401021365870575662) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 1157533967831318578) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429708423) (lf 3359103) (lf 13288456262) (lf 14429708423)) (node (lf 67624059232307) (lf 8043537104443686584344) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368537) (lf 9150548933142830039098) (lf 14564368537) (lf 14564368537)) (node (lf 9445854496202495295672) (lf 1157560360539963508) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319069) (lf 900827138461597726) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 8855220868584682405918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 9298140915524447191126) (lf 8523603999) (lf 8523603999)) (node (lf 2105593) (lf 90169483231246) (lf 2105593) (lf 2105593))) (node (node (lf 12483674284) (lf 927843783054745658) (lf 12483674284) (lf 12483674284)) (node (lf 5436448843) (lf 7822338313941447966760) (lf 5436448843) (lf 5436448843)) (node (lf 136904835899593) (lf 1157562552718147598) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391789) (lf 7748380193164053757978) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548875) (lf 3457327) (lf 9224119719063502241818) (lf 548875)) (node (lf 4094009381) (lf 1080966172667043898) (lf 4094009381) (lf 4094009381)) (node (lf 121509793849485) (lf 7896134297435675148328) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789159081) (lf 801729254693158938) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 25840603766799) (lf 3440993) (lf 1044925280886259748) (lf 25840603766799)) (node (lf 11363716799950966136882) (lf 1144046259834699888) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1089988771796639938) (lf 9298239972726016966702) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1675407239156768820) (lf 141299190448178) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 117659959279768) (lf 3539327) (lf 127556905664586) (lf 117659959279768)) (node (lf 11585104751533025091610) (lf 9371864807339775852568) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626206978123) (lf 9298140900131284402234) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732002907) (lf 6124958620587021942796) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 417827) (lf 981871586225446942) (lf 417827) (lf 417827)) (node (lf 2105535) (lf 8043591150937750011934) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 9298276023513268551766) (lf 14967038159) (lf 14967038159)) (node (lf 3219847) (lf 738668411596603406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 3359035) (lf 9224263834251578359834) (lf 1368199)) (node (lf 11142328850567662002214) (lf 1135019264605519907) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 100948774286038799349235726) (lf 9372026945722454507560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389533773) (lf 1157516374705487908) (lf 8389533773) (lf 8389533773))) (node (node (lf 113811198697607) (lf 3195245) (lf 134151559610406) (lf 113811198697607)) (node (lf 65424767508519) (lf 6715326490739862650896) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 9371927873127721943092) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 15570575464) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10404369013426501148682) (lf 927820693310300176) (lf 137455329034356) (lf 10404369013426501148682)) (node (lf 4094124077) (lf 9297870667660967264284) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356819) (lf 9371909869724328706120) (lf 138003676356819) (lf 138003676356819)) (node (lf 1144052860663316666) (lf 8560027917512914272268) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 810742502202318980) (lf 1144006672785104936) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1630403) (lf 8043681222930297585694) (lf 1630403) (lf 1630403)) (node (lf 1810649) (lf 1157509776025010188) (lf 1810649) (lf 1810649)) (node (lf 3293449) (lf 9224173755661961019406) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1812045835) (lf 3375433) (lf 7748380198661611896868) (lf 1812045835)) (node (lf 3288670225) (lf 1135020364117164099) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 9298276000423524368428) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 1157560355171254308) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 792721505079378060) (lf 3277173) (lf 111062620389426) (lf 792721505079378060)) (node (lf 16577388723) (lf 8855220860888101011472) (lf 16577388723) (lf 16577388723)) (node (lf 122609976631495) (lf 9371900852629469298742) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310421719) (lf 1157559257941311558) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10537361549) (lf 981868287690563608) (lf 9002956974950468698186) (lf 10537361549)) (node (lf 12684992669) (lf 8855274910680699322396) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 8855419052257054507084) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606779068) (lf 108861046964236) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 100617059360903) (lf 900815587818102830) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489772093634) (lf 9372026940224896368670) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990887) (lf 1157560353560641548) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 8560199055398266290190) (lf 3490073) (lf 3490073)))) (node (node (node (lf 95117487743109) (lf 3277139) (lf 135250937036836) (lf 95117487743109)) (node (lf 1378131176279400482) (lf 1080983770423492698) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027432081) (lf 9371864819434403758126) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 91266847391777) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558702772356) (lf 3195259) (lf 9002920932959310135346) (lf 116558702772356)) (node (lf 12416639157) (lf 9371873810140984098832) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 8855355991966666555450) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950812216) (lf 1157562557281550418) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14966579355) (lf 1134992876326117404) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 9372026939125384740892) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 9298140911126400680014) (lf 14832738461) (lf 14832738461)) (node (lf 1153061709118619838) (lf 9224416948942327840780) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 128104447402149) (lf 1080962874132160564) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 7379535391378320605224) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1157536164438687758) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 7305649328194964455450) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3227955) (lf 108861986488346) (lf 1597575)) (node (lf 11879686285) (lf 927851479636181059) (lf 11879686285) (lf 11879686285)) (node (lf 990906280989769868) (lf 9298086847040151207976) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8855486620552901755048) (lf 891801247240732698) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789794827) (lf 3539297) (lf 1107975676206366756) (lf 43432789794827)) (node (lf 103915996995749) (lf 1144052852273938467) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327403610195) (lf 9372080992216517935150) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028053) (lf 1157562555134066738) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1261056277933719577) (lf 702640711203520528) (lf 137452510462026) (lf 1261056277933719577)) (node (lf 138001394393243) (lf 6198817663272125448220) (lf 138001394393243) (lf 138001394393243)) (node (lf 50033349713947) (lf 9372080998813587701818) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243630651) (lf 7748272099076415275020) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10773096719422698307588) (lf 1116979577060089886) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 2105533) (lf 9371765731446508404766) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 9298276025712291807322) (lf 14966972575) (lf 14966972575)) (node (lf 3285391) (lf 91268994875406) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751602693) (lf 3408193) (lf 9002956948562189631514) (lf 2751602693)) (node (lf 12819226791) (lf 1144026468625399884) (lf 12819226791) (lf 12819226791)) (node (lf 114912858267791) (lf 8043618180232095678508) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441600843852) (lf 11007172644) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 927837190414786694) (lf 3211631) (lf 7748542329347709157414) (lf 927837190414786694)) (node (lf 93696104730989123407855654) (lf 7895918111459421437968) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907539) (lf 8043618185729653817398) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511223) (lf 17248977012) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073901723) (lf 981863889644052496) (lf 909835983762571334) (lf 120409073901723)) (node (lf 4094074909) (lf 7379472334386467536924) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 9298239987019668127816) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615733) (lf 9224110704167666089996) (lf 8389615733) (lf 8389615733))) (node (node (lf 1026919682631049348) (lf 918828887084392492) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 47834058006599) (lf 9371864810638310735902) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 747674512614801420) (lf 1777873) (lf 1777873)) (node (lf 3326221) (lf 127552879132686) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033385995) (lf 3195211) (lf 9224119724561060380708) (lf 5033385995)) (node (lf 11879702697) (lf 1144027568137027662) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 7896026214343152943150) (lf 5436448841) (lf 5436448841)) (node (lf 13503584177088541343790) (lf 1157522971909570598) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 936845490254913676) (lf 3277175) (lf 135251876560946) (lf 936845490254913676)) (node (lf 9076653869361651925158) (lf 9150404794865009737744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134471) (lf 8855419040162426601526) (lf 14430134471) (lf 14430134471)) (node (lf 140204310323383) (lf 945866983227408458) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12684861581) (lf 878288799225069596) (lf 1098989367538335818) (lf 12684861581)) (node (lf 4228341815) (lf 7527172387765978988572) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 9372026965513663807564) (lf 6241820701) (lf 6241820701)) (node (lf 69827243728991) (lf 9396142092) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1035927981531660455) (lf 954858784151855150) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466157489704943750) (lf 7895990182247599030312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443580645) (lf 1157509776159227918) (lf 16443580645) (lf 16443580645)) (node (lf 3326235) (lf 9224281842053018107918) (lf 3326235) (lf 3326235)))) (node (node (node (lf 112711552868493) (lf 3473749) (lf 8560181053094384680996) (lf 112711552868493)) (node (lf 133603213615283) (lf 1135026961187029059) (lf 133603213615283) (lf 133603213615283)) (node (lf 8855378520966094717072) (lf 8855364992568851546158) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577880275) (lf 1107976778603741222) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671562887) (lf 3309947) (lf 945853785665323058) (lf 10671562887)) (node (lf 12416622761) (lf 9372080975723843518480) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 8043708259921224646714) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554777) (lf 1126027460996972648) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8191210140627843104910) (lf 756691603313459230) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 9150341752166807830558) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 9372026966613175435342) (lf 8523604059) (lf 8523604059)) (node (lf 2105473) (lf 6125012664882062114830) (lf 2105473) (lf 2105473))) (node (node (lf 828759099802173604) (lf 927841584031383587) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 99740291233317385788735498) (lf 9150422822457658785832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621361844068098120) (lf 1157552657113350158) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3227943) (lf 738675008666370074) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 303109) (lf 3391797) (lf 10335666202) (lf 303109)) (node (lf 103915460010125) (lf 1135017065582231619) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139599) (lf 8855401018067335692328) (lf 44535523139599) (lf 44535523139599)) (node (lf 909419) (lf 945844442769276954) (lf 909419) (lf 909419))) (node (node (lf 9961593097067841052682) (lf 3260771) (lf 7453286337776762372134) (lf 9961593097067841052682)) (node (lf 16443154611) (lf 5829873768000938803216) (lf 16443154611) (lf 16443154611)) (node (lf 1531287651155116117) (lf 8043618184630142189620) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 139104664461525) (lf 17248600134) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 774698305241579536) (lf 135254024044626) (lf 1269787)) (node (lf 138001528610971) (lf 6715326497336932417564) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357961242) (lf 9371864833728054919240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13946306041455445884986) (lf 6051225687487578062860) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 95119098552453) (lf 783718698635870248) (lf 95119098552453) (lf 95119098552453)) (node (lf 1450145) (lf 7896044219945569435678) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 9372063014101892137072) (lf 1056857) (lf 1056857)) (node (lf 3350935) (lf 9002758783581515202574) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899151889) (lf 3522881) (lf 9076843004048964386842) (lf 4899151889)) (node (lf 1450033) (lf 963883583041880142) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 9150503889449974857772) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574827) (lf 1157533966891794468) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140973581) (lf 3309935) (lf 9224281855247157641254) (lf 1140973581)) (node (lf 135802102669491) (lf 9297870661063897497616) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856315822162) (lf 9371846809433940754486) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1684415537923153974) (lf 16778535034) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 119859250954395) (lf 1116971880478695440) (lf 9224317901636362715206) (lf 119859250954395)) (node (lf 8389107741) (lf 6862999529118679597084) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 7822347340931912024140) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389566557) (lf 7748380185467472363532) (lf 8389566557) (lf 8389566557))) (node (node (lf 1324083581899038754) (lf 981879282807103532) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1468220762757849154) (lf 9371873817837565493278) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1712289) (lf 891801246301208588) (lf 1712289) (lf 1712289)) (node (lf 3326223) (lf 137448483930126) (lf 3326223) (lf 3326223)))) (node (node (node (lf 24740957921293) (lf 3342667) (lf 8560090981101837107236) (lf 24740957921293)) (node (lf 11879686289) (lf 981902372551442499) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 9297996778346138517550) (lf 5436416017) (lf 5436416017)) (node (lf 7584211025) (lf 17248337958) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147957893) (lf 3408249) (lf 8560181060790966075442) (lf 12147957893)) (node (lf 3825655833) (lf 7600959357463881646096) (lf 3825655833) (lf 3825655833)) (node (lf 16577650887) (lf 9372026953419035902006) (lf 16577650887) (lf 16577650887)) (node (lf 9372063017957968363702) (lf 1157559258209747018) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 52228882915343) (lf 900827138327379996) (lf 1098993765584846930) (lf 52228882915343)) (node (lf 4228309039) (lf 9371864809538799108124) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 8855392031758801862734) (lf 14832853205) (lf 14832853205)) (node (lf 69826975227999) (lf 7453376395475658784780) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1384489) (lf 1080959575597105187) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 9297942731852075089960) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1157516373229092878) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 1044913186258354190) (lf 3359007) (lf 3359007)))) (node (node (node (lf 774704907479523460) (lf 3424599) (lf 7748542328248197529636) (lf 774704907479523460)) (node (lf 133053122248883) (lf 1117024657037197347) (lf 133053122248883) (lf 133053122248883)) (node (lf 1522263958689046594) (lf 8855392014166615818286) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16309182643) (lf 11946696754) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429659271) (lf 3473789) (lf 111063962566726) (lf 14429659271)) (node (lf 16711622825) (lf 8043483061248158040088) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 8043735281518988918842) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360888) (lf 137449758998638) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270361) (lf 837756396606275614) (lf 270361) (lf 270361)) (node (lf 9371806279240076607646) (lf 7600842271570151194654) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054815) (lf 9372026969911710318676) (lf 6376054815) (lf 6376054815)) (node (lf 1056881) (lf 693632415322816526) (lf 1056881) (lf 1056881))) (node (node (lf 1044936280432255142) (lf 1135007169977540662) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 119860459299010) (lf 8855337967672552390696) (lf 119860459299010) (lf 119860459299010)) (node (lf 132506789404841) (lf 1107974028549603342) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424553) (lf 91269800181786) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1351813) (lf 3424567) (lf 7748524308352129875994) (lf 1351813)) (node (lf 34637770711055) (lf 981896874993221667) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534031) (lf 9150566937645734903848) (lf 52232104534031) (lf 52232104534031)) (node (lf 7449960523) (lf 141297579835418) (lf 7449960523) (lf 7449960523))) (node (node (lf 96216999387271) (lf 3211625) (lf 111061815083046) (lf 96216999387271)) (node (lf 134702859460773) (lf 8043483056850111528976) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804051) (lf 9371873829932193398836) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040563618513108) (lf 14093533217) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50031738724379) (lf 819734301515366416) (lf 135255500439656) (lf 50031738724379)) (node (lf 16845856923) (lf 7895918118056491204636) (lf 16845856923) (lf 16845856923)) (node (lf 138003542139083) (lf 9298086864632337252424) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578660539) (lf 7748326142271943819276) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 99517413499013) (lf 963862685005930536) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 9297996769550045495326) (lf 1597507) (lf 1597507)) (node (lf 1827033) (lf 2105377) (lf 1827033) (lf 1827033)) (node (lf 3514795) (lf 7305712371992677990414) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989885655154692) (lf 3227975) (lf 6567788577942053109796) (lf 1188989885655154692)) (node (lf 7583703087) (lf 1080977167783411747) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378728590) (lf 8855419034664868462636) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 62129856700463) (lf 1157540563961659428) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5436219409) (lf 3482023) (lf 1107976775717994534) (lf 5436219409)) (node (lf 12819292339) (lf 9150341744470226436112) (lf 12819292339) (lf 12819292339)) (node (lf 14564384979) (lf 8855364996966898057270) (lf 14564384979) (lf 14564384979)) (node (lf 140204444672215) (lf 1157552660871446598) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10478020867438799962124) (lf 1143993478645571600) (lf 1126008766681956422) (lf 10478020867438799962124)) (node (lf 16980091067) (lf 9371765730346996776988) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 8855392030659290234956) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139105067245757) (lf 7453286323483111211020) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 96218610196615) (lf 1135001672419401772) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023060679) (lf 9150566932148176764958) (lf 127008023060679) (lf 127008023060679)) (node (lf 194620672196642) (lf 1157552656979132428) (lf 194620672196642) (lf 194620672196642)) (node (lf 3490065) (lf 891790798927478798) (lf 3490065) (lf 3490065)))) (node (node (node (lf 80999653353768227677749252) (lf 3490127) (lf 115459727441956) (lf 80999653353768227677749252)) (node (lf 16174686353) (lf 1135024762163740739) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 9150485876150976970798) (lf 16174948559) (lf 16174948559)) (node (lf 140753663492272) (lf 945847192018108454) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 14295474309) (lf 3506553) (lf 9224263847445717893170) (lf 14295474309)) (node (lf 8120639541) (lf 9371864802941729341456) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 8043681238323460374586) (lf 5973401673) (lf 5973401673)) (node (lf 9372058511608756486326) (lf 115459526344786) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86441664369572614550798350) (lf 981870486713819164) (lf 1126034055449444462) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 9150566931048665137180) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 9298122896727891165262) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711701987074490430) (lf 8560199054298754662412) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7046766629) (lf 1135002771931029550) (lf 7046766629) (lf 7046766629)) (node (lf 127557309112518) (lf 8043600163634562908200) (lf 127557309112518) (lf 127557309112518)) (node (lf 16577781927) (lf 17248141326) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 9076897040647423164430) (lf 3178789) (lf 3178789)))) (node (node (node (lf 918828892453707908) (lf 3539291) (lf 9224281854147646013476) (lf 918828892453707908)) (node (lf 31339638579237) (lf 1135039055815114819) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361361107) (lf 9150548926545760272430) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867061) (lf 909824992068845618) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429905055) (lf 3383707) (lf 134153707094086) (lf 14429905055)) (node (lf 67624193450035) (lf 7600842268271616311320) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885001) (lf 9298122885732774887482) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 1157562559563251828) (lf 2056315) (lf 2056315))) (node (node (lf 1319065) (lf 927828389891694622) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 9150368773764572102686) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 9371927891819419615318) (lf 14967070935) (lf 14967070935)) (node (lf 2105585) (lf 7305649321597894688782) (lf 2105585) (lf 2105585))) (node (node (lf 1425580) (lf 963872580610580538) (lf 1425580) (lf 1425580)) (node (lf 44535388921869) (lf 8043699242826365239336) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835899561) (lf 738678859909857306) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457325) (lf 8560036932408750424090) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p41856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99429c8505030a1dec3bc8e3b0b82171c39282fb13e2461c6628ea481c7038c0084cbf8c8e18f465f4cc58b8e170413081850efa1dec1d2920708f611e4253848d0d3e4824135880d10221e1c3c787ed112e464c6fa8cc50bae3bac905c1dd037133161d281b1030a1dfc3bc8395070e0b3c77e84b11d8e10cc8f586ad19ae331431c85bea32706148c952098efa1de415282a90db23bf2903c3a50b8e17040c2877d0ef61de443188690f0e1e4c41e881304d609a415282a904fa1a8477e85dd0bae1b647638eeb094e47ba8c3c77d0ef63b8477983a50d3e1a84246827d230d27c64f88eaca40b129c23d52038552480625891e0a3ff0e9433f867d230f09a48ee8478988f220443449f185f627c41d28c4710221e3c44b8d718c2e461a623c2fb0b56168c29c8505030a1dfc3be877b0ef209a430b91fd23fe36546cd863d0c76322c6b881fb07e2311c3158d50a3ff0e9434091faa3f347e42df51fd874a1a0c8fdc5bf08f247e644b91f7916a219a8f4c01f035d27c62e381850efa1de477089f10bba175c75e8edd074247a415286d9094e47c48fac83d23e71e1c449919ea3e30e848f7c3d3076947a60c291df8c2e45ba4f8c261036206143bf877d072a0e1c1678ee5055209ac40688110f0e1e3c3f6883d1196225c4f88edd0dc627d435b91e919a927c62e081850efe1df43bc85b10b46176426c8ebd13e206e40dd81d70c2a0f441d9863f0c8e335a71dc2651c76199c336872123be3a928f5c77f0efa1de466d8cd50c7633028efd1eb23be3bcc1d281850c2e16fc449878704061fb48f751dfa3d606c41308387072a0b3c0c2850523be1e3c3f8820323df086c0dd51df874a1df43bd881110ce099c8ef8478a3db16fc3f688e9112547ae1548eb4a3d318dc2df4e3b84ca16ac2d185390a0a1df43bd87790e4a0bec71d82a505521b5c75a51e78f1e479644b919f8c2e16fa71dd19f1c76478e1d28ea4a3c30e9423d826b23bb21a44408812a33f06143be87790b7609ac409879310d2477423d919f094e1b528eec6171dc1467e0d88261070e0e54167818504d6204c3c988690b760ea42d1839b08f6129c30b8ef509623b1401483cf086605bc0855193844206ea4f8c77d0ef20e944fa89f913e21ab47724e3b830a45ba132c50503621dec3bc8395070e0eac339852f0e4a0bec18d826513ce0b3c71d9193233d472e474880ca33f45c48cf8ed51db2471630b91c2a33f186c8cf91c31c45467e027919f07de470c77a841b1d91470e0c282a922df16fc8e1826a9c7706c41c3839513ce0b3c1d58505030a3a1c74083a30c3e464c8ce916e93cf1df43bc84d10da909963bd87790ce61c9418d8e790ce614bc3bd87790e4a0c6c0d88ead05f6279c71d85c1075616d42d1826504fa477415282a9238a007c00881af005200840fd843923954776132827d0ce614bc3bd87790e4a0c6c75682fb13ce17040c2801f23b9477e340868319b147760d681d70372476e3f68787101a09aa648c01f01d90996339852f0ef61de4392831b1d5a16ac0d882fb13ce38ec1c7839b02a2099464851c58ce61df43bc84d10db132461d5801f01ce121c07b801084cb3ab40d882fb13ce38ec1d5847d23b216ac00f838f073605442e082fb192247140d581fb04ca324c8ee42658bba00941e291cb0552476c13251dd83621df43bc85e30db20a94132802123b708846ef4c938b821dfc3be85b50b6217641ee86149923170417d81b10efe16d42d18399072a06b40d780e503f607dc014802101ea175c21c91cb05520994649863f1921476600f801084cb061413291cf837645cc40651c584fa075c0ca91c503fd472e2d585b5081e3b646fc8dc7084208842018c60a38b0bec0c2821b036e1fb43c3880d04d138ee1d585b50b5610248e749e78c2e17040c28395071e471415189e71dae38ec8e58efd23af0aa413551cb9dae06c43bf85b50b460e641ca85dd0bae10e476381f11c8a3bac20d8655181538ee1d191ca93d7225c2df49e78efe1dec8eb8e3b0506472440588110f061e3c3ef88970b7e000c4f389eb0c52064a8ebc3a30b7e225c3c78811239238ca8eac4031b69474e40591d191ca1f7a8e7c399070e0074109807b03fe08d404f8010a39b47248e5d1c30b7d472614182688f5723943d551c78746186c8d251c58efa1dec250869ea387225c8e0c8b5102146fe00d8399071e46f600f8218a3770fb48dcc00910a223343c451b78bae3bd28dac6b3191946ce35991b18d6235ca8d7c77d0ef60a5435051ab809e46aa8d6d19d07dd46ae2df841b113246a61f791a7910221528d2d19d07d9468e3c387ed036d468601280109c8b39140ed8eeaa33f06148cec78b10a1466e1db9199a302213a8cbc77d0ef2133436a5195874616fa8c9c029099e121c084919181b200428c7c77d0ef2270c4f186af13b546360108010a3170a5c35051898fbe23943c05187830a16fa8c2c5bf076e460e449918191d220f28bfce1f1daa143c770478b8f1645f644a85be98971df43bd8c4b18e219fc639517b9ad218f46b15179899e122a8bbc62b0c5a36328bac8cd112945ce47487eca2e30e841d18ebaa2df3a1c7048e811cfa0e8c30f916d809e106c1f7516b830a06ea8b4c5df0dad459e0c3826688eb0e9423a516588aa09242f5865aa2c716d42d883b907b5) (ReplayFast.packedGroup 6 0x11da448c8910b7d1e763ce88bc9097008c06646158c2a170430946a9917e212a351c6a90b861a8a4f8c01d002123661cc87bb872a07da144c7790efe335c3bd8cdd13e21de43bf8cd70ef633743138cb90ef20a2458092fb196e00dc9788ad0851323643bc877f19ae1df466d92fb196e179c275877b19ba1dbc1cc838f17ca27ec06d80d5192a2cfc19882df0dd61eec46b82190f32062414449fb91b21de43be8cdb0ef627ec66e4be58ef21dfc66b877b13e233724fdc67f13f51eee02887790efe335c3be8cdb25f632dc2f384eb0ef633743dd862715a201bc65c49fb81b6325246cc77b0ef233743be8cdb198e1dfc66b92fb196e179c4fd85b50b560e543138cb9082601443148c2d00de01cc03a8ad1167e236417182df17ca3254008802725954bfe3bf877d0ef6173c34f85c70c154bee3bc877f19ae1dec66e92fb0c4e32e297ec01b25f14bee3bc877f19ae1dec66e89fb0b6a16c42d58629185a104c1ee807325f300a40084b8f803600423ddc77b0ef2337419b85550efe335c22c824b02f21df466d876f07361eea46cc77b0ef2337419b85550efe335c22c824b02f21df466d876f073619f427387bb8dd6235c46c87990f361f443dd8887028603042cd811702ae020495f8b8ea5ef009c00852f58a263b42479c8f511e54bc62da839b07324bc2979cc930c194bc603780ce892b125443688d68f931e843e452ef832a07c2976c2a10d414bae4728890a5d30e3c1c3826506414b4633992d0a5cf19d418e827aa5cb170c13d52e3874601341f552e19d9a106c77c52df8ba646be33591aea5bb11ec96dc00910ce22d43c652d982c604ca96bc5b50b620f9296ac0410fd61e8e47287a2a5a747b40dd52d18ef61de4391853304c948d63fa923507694b3e26792c6a59b00a496352cb84aa06540f752c989c21dd416c83570d620df4374929b10614b1e1d383cea58b118c1ee52c3a5320512949c1f703ea095494952c18b46110295fc3870b4605ba94ac59b252a125a95dc59b25761d6a95ec59b249a4aee47e88828513205c14452b982fa0cf41b1839ca56f17440d646638efe11a43314db59b6636d41ce52b58efe198a959c82f06f94ac632a864ca55f121424386730a792e8e5d1808b01122dd25d1cba3010e316a956c1ef03f24aae2ed81d4a5234a441be52a9832a07e2953c6650dad4a9612781fc8db31b642e386dca54719c413c52a18b96004294fc66d0da94a763d0888ea5371e6c46c52998b361f4447a88848ffb23d43fe529782fa159c03a8150a52b2214436c8f510d9222e3cf888b0b354a4e2e981aea52320b447ec8ff11f94216842850f20fd4a3e47a8816a51b07dc01583e2a5170d8c1b292678056499a944c02b07b94a1e7198e2f07394a162d383e4a50708bc10152818cea09ea93fc195043149f630486fca4f70d8c1014e4b9c92392c1ce481991b6206293cc66d0b9949de33385cca4eb06541a082a2a4e7176c2e65271868209541ce526f89f2118c1f2526d8aca1d22935c02b002149a614c81e50359499e2f081d4a4cb0a4c13c526385260392930c6750b991ec63d888e9109d497e8e28864a4bb2204477525ba2e6213a92cc3372495495e04d92558fde1ece46687b2a4a70ea41fc5251852609da413c8ff104d493e18d8202878f0e9c1e3475f8ee215e43af524d8ee21d7a925c7730aaa0df40a2882f249323d43e852478eee196c1be88bd117e20ca922c0030002049c3e5878f10a60fba6c9c8651a1f23344754c89842601da5f7c5d30b9922ee2cd84b3110621d647f887490b322ec47f8858914b23944524beda3da06da5f3c8930b7d1c4e3bf877b0ef2323c644862718cd1c3e288921a8e1316d41cd839900de032a383c77b0ef21c1c384870f0e26364a4f3c77f0efa2fbc5f385e717d91c3633789e68e0f1dec3bc870d1a121c1c687470d8e1a1c046835243a44e0eca920c881108546e68dc83ee8f131e24004523f854a042a3cbc7f508f61e5c435523da3a21faa910c77f0efa48823c9c0090f231e4c3c8523b87de46641d952398f2e1fd291bc7f5076e48d63cb8844a46720f41db5231874a4862917c8e90f6148b6267922b8052042a908c3a1083a48428edc18523b606ea8e7c1850552473c8eb5229874206143bf877d0c1618341e881d7076606dc913c84311021fca912c18523ae482e40687878f0e1fb490552238efe1df42f585ed19a9486e1d2921aa44317ac2f68d80a43f0f4c1d9521d8746186c1f7521b896248661db847b242f20f44748862a423186c8d651c5919a2142132c77b0ef2099439387230b86199c33686730cea3ab48e28e788f031e0400451c58b5616c4252838f05f606141cd8ea5074a48448e2919f112e1e3c4088269239209f47238c91003e054490ac213035d47161d291c4a3cf479c4085211830a3bf41549210a427190c8b751d7830a475a908c3a523be3a22907ce810a1e38228c3d1df1d1527c63148c2c84cb1dec3bc89f104ca170c392831b1cf11fa63cb87e88f07076c23cc3a50efa1dec2df8891112e1e0c3c787df10ce064423c827d091a1a8a132d18713e216ac2d182650a720ea42e686751cf1483633a920986361c928c3c77b0ef2171c392831b230d481e1d28478a31311ec433878f112e0e948cf518793e239e271dc0092312064a4f8c5ab0b46)) (q (ReplayFast.packedGroup 6 0x237c3cf8b5690e31e7c438479b8ef21df43bf8d97017e2c2c17284ef02ee01443bd8d990ede16d42d1839b004200a408787c30f8a1e643cd87d1110e335c5b38147257e2f1c8c5859b0af611046b7518b8ef21dfc2da83990736033457585b108ae0f7469840bf80a21dec3bc877f1b321df46cb876f0b6a0e6c1cc918b01de03d407b802115be2f1c1448d85019a2d9c0b982d906b213842bb8aeb0aaa0cdc92c80bf2585462e00d877f0ef238ae54380109b371dec3bc877f1b321df46cb867d0cfe35dc06d8caa904b238415887a11049206e47f881a95bf1dec3bc877f1b321df46cb80d515be35dc33e87790efa1dfc6cb80f501ee0a2436c8d850d623bf26a9d2990285353e46f87c7911a1f1a6a0c5550b35345e75f8ed308363ba266dc0230021335e19b8144980b3a5c1e98ea8902f1dfc3bc8c050bce205a602c77f0ef230146984c9987320e549544c95961a220a624c7c511b6221a43fc7a110fd30e620d8d72961b23fc3eb48cb91d2232a576c30122dd28be0c181871c55099e0c3877d0ef61de433286d50dae1a8425382a504fa11dc8ee8266850f1df43bc828690971e34004428789ae1b5201dc03b109616c42da83dd00d63a5c75483d3050d212e2d885b507ba1dfc3be877b0b9e1854305809d0b8e4bb2143c77f0ef61de45178d3480770a1c035877d0ef60e541c383a70076173c4258b0d15da1a843328eb518721e3c1678b011cad2bb60358287074e3122389c77f0ef61de43898aed1b31319e35080e30d3d31261508c39971e0e641c782190e262c1a615c01b04312c3673c884b8efa1dec8c5403b874e0a1c035803b109627ee06b801090971df43bd91910d45205e2f68c268d3b174c0d6403b874e0e641ca803b23b207e201dc5b50b620f943bd87791096189c69a8b0d007630aa143c2870d3a2b7c40b806b07320e544fd802703ed27ee2da85b107ca27ea602c5e917f52b7e3be877b01aa034c35142878d3a16d42d8828700520f7240bc0290ef61de43be8d9b0efe36642da85b107ba0a1c56f8d348d3b1a74005877f0efa1dec2da85b107320e5440b82a10ba61a840d68029004e171c0fb8baf87ba182a40bc00b00d6205c03c8b06902f1dec3bc877d1b361dfc6cc85b50b620e6c1cc8817019a30ac012809f014217a41ee8c8f1aea185431f8ee8960f1dec3bc877f1b320e641c7821915db18ac624469d801601ac3bf877d0ef216d42d8839b07320e5434e80ed004e0a840f7802900420f7406692ff160e189c6cb469d80d61a7457647138efe1de43894aed804e002c3bf877d0ef616d42d8839b073200a401083dd019a2bb42e78cda95db16c42da83dd0efa1de41ca9293160e34cc614803915d92c1e2d885b507ba1dfc3bc8b0715be309c01c8aea960f1dfc3bc8a2f8c4e34c234ec06b05421a7406d8027145d2b7e2f38ea8945f1dfc3be85b50b620e641ca81ef145e4bcc1f24a2f872a0e640f789fb8c4e212e3bf87791616309c01d8d308e27189c3168c4480d71dfc3be8779145e1c4c64a8d17117a01ac2e7801125e616d42d88399072a205c03c8287251207ba143c5cf0efe1df43bd92ff0c16038466b409d8efe1df42da85b107320e540f783dd0bb6182a035c7791a2e28bc00892f10efe1de46a7877b1aaa18a461c88bd013a01ac56f817913f6098464a85e50efa354c3b7884b1a82139c33e82870dd6326446f80d30f3e2c1c5abc7c7021d027668b87130ef21dfc6a7877b1aaa28bc00888bd00a21df46a9876f0b6a0e6c1cc8b5700f205d42aa8337028a1f4440b8799180a20bc12480cd013e02746338baf06ba0b8c1be484b992a17943be87791aa61dec6aa876f01aa03845838c9909de0a1a40bc5b507360e641ca884b03dd0a1e33f8331050e1bac40b88f511ad4bc63be87791aa60b9416c8b0701ea0a22964c2cd0db127ee3bc8713072a0e3c1518c990efa27ea8c5c66b23154a3611881d0917b0e6438987790ef635543bf8d4f071e22f268bc7130ef21dec6aa877f1a9e0e641c7801b117b086445e4c958e261df43bc8d530efe353c68b8c050bd2390464a838f07320864517801b0022009c0ec8e649a2f1c4c675c399072a07e2389c7790ef635543bf8d4f0e2622f266ed1830b7d1c4e109871299b7182c66bc5c70d411c4e389877d0ef2354c3bf8d4f0bce345c2f292d6998f16d42d88399072a4a3265cc02b03ed32563bc877f1a9e1dec45e8d54967f174c15091e895a316d41cd8399019d1c4e3bc877b1aaa1dfc6a7871319322b44754878f0ef21c4c64c85d10efa1dec6aa877f0c1a171c2eb8b3f072a0e1c14982cf051232543978e57196f1dec3bc82a9185a3c0a64ac77b0ef2393c3978e8f185b1c945f2c31f04c92cfe754877f0ba21df4306877917ca1c4c64c8b3f05263a225f2c7790e260a8464c4ad1832a22f63148c388f1f17443bf877d0bb6079c30647138efa1de43bd8d5504fa3aa42e88a2b145a1dfc6a785b507360e641ca83870c462b4496f86a10b8e1994334860d03ce033c1678adf051205e412585bf04fa1dec3be86a3091a1de43bf8d4f1aaa18a461c8331145a354c44b878f10ce22f41318ceb03f61c4c96484771d4922f62468e8b117a3a0a59fc261072a0e1c2ed85d71cda3bf41678b0185520a22568c77d0ef227ee6a9877b1aaa19fc75748bd8d62) (q (ReplayFast.packedGroup 6 0x3440825319a2de3a2a63fc2a522dd2f3e63f8bcf0bd231f298bc6af22dd4c562e3827aa62701a40675311907a460a987c4a723094c36008801326170e841db8009261320f44748784a60f12c4982d1f908f54c0e2e48cb5873616d41cc8021002202b4659c01b019d2f6e3bf877d17b6488c65985e919694c0644092ff90d211ea97dc3a11e063a3c77382a909621e5c0dd52f39e06473c7474be39cca05145f0d1db1d092f6e3bf877d17c22f8c2f38bdaa56f47b40dc4c0b9816316a665c5c90022171c13b80d781ae040a5eeccc917ba17a46654c0ba56e18f46058d6b0bda346a606cc0b181a179c5f94c298efa1de440b8c28a5e33ba468b92ed8e9a1942961c0d10205313e3be8779189d316e3bf877d18e231bc2f38c5aa56f1df43bc88171ae531466b0863d1ab5313e62892b70d5e1ab462752b78ef21df462882890d623202953c02102c602ca94cc8e9115d4a4e1ca8387059e0514144527f8bce306291ac2a91d0535f66be87051afd465e2e485c7232d46d644d85bea32f09e401081630022465606e8130a307129c1db4dc39b2a30942f68d2e9b3716d42d883e299631dec1448caf0e0632c2385c7110e161e6a67ac163027133ce6748d690e0a359a674c77b0ef233bc67a870319e533963bd806b19d21c0c6724d998ef2278c2df4ac78c762b1c0448b7c9b2f16d42d185e108713616323863f017535de70f85131df135d644a91949aab06145f64d4f8ef20e641c38df31b9e37f420d85131bc617842ee82351bf21d34641c0bb0c7e320a5d9c40318652dde3bf8779176e2ecc31e8b769a8335246a38629186934e62df9183076530ce035877f0ef634e431d8c330c5234f269acc5b1a4218f468d4ad797462b5a346c68d0d2e1732655c257019532562c1876c98a331448da8c7e87c311b412f80cc87bf0f7c2d783e0991f0d2c3a34c4988c615642dc4c458eee196a613c77b05e61a4437c4c058ce2122a5e3c59d0b42103a5e1c3910702178411a4ba1804202aa43fc59b192a058228bc1750ae2046c0ae851710fe1f725b3c4e3021d2d8e00f92b6960f05d43b98d40952719a41d584a109111f5e17284ef0b363124087479b8f3600843bc877b160e2a4c3eb8010960f1dec3bc8a9300362c1a5a6c66d0e492c1e5838010965348d40dc4b0780421e6a577c23104051ee62ee87b895d719dc2e647bd8cde1ef23dcc66f232d1e6e3dc879b0faf007c2da877b0ef216ac2098b071aa91e6e3cd877b0ef22a4c5c747b98f721e6e0148aeb0ef21dec2da83990736033457787d70efe1df42d183870c2a11043cd877b0ef235d405d8c8f0c7e2ca2575c7790ef61f5c6028d348faf1f5c3bc877b16162bbc1cc83871aea2bac013823516531dec3bc8d75191e022c6f947bf911a1efa585c39b0b6a0e640664aeb8ef61de405d8399070e18fc647802704691f5e2da85a3077a11023e9c24b08b203023dec77d0ef2175c36a47b98ef61de454980108af719942e783798bae173209fc179011215ec06087b90f7a23fc45f87d70fa6057c1bc813e807702fc01d4adf899e0412543c17705ca13bc0878d4f0dd51f5644687d491af19942e643cf874e16d42d883cf079222f62ec83e48f331e645b18b4d02422ca23ccc7991742046c684482f8ef61de433387248fb30e9c21983f88fa30e9c33491788f431e843ee4799823e04645e141459cca3bb41548e84817f16ac0a240bb817e16ac05d81458b6a104a05dc7790efe16d41cc839b017e033c57580bb16ce2a1c0a28c27006a2c2c0688adf002105163bc877f0b6a0e641cd80bf019e2bac0a2803b0ef636643be8d970f3232ac33f8dc3016e37d405f838f0ef21dfc543839904321f0e00f918c8f330e641c7927e8e2709b419041458e2601aa079c2c70db102ee3bc877f0b6a0e641cd80bf019e2bac05d87990fa21dec6cc83370aaa16ac0798059082622f2079c175028902ee3bc877f02ea1df46cb87c301762c2c27782e5021d02ee05f87790efe16d41cd83990176033c57540bb8ef21df43bf8d9701e6361427088850fb21dec6cc855502ea1dbc05d837b05b20a240788bc70aee166c05e81608177235c3bc877f017632ac3be8d9701e636142708a870ede366c06b86e70d620a2407ac0f5002103ce3bc877f017632ac46b882f0ef6366419b8175017e1df46cb876f0b6a0e6c1cc80f301f22f1c14482d906b20df46cd80db019e35dc57584e7048e090c3758c27188a179464c40bb8fb21f0c3bc877f02ea02fc3be8d970b6a0e6c1cc929316164a642c984e11b0a03cc07c8bc705120d640b0808101962bac3bc877f0efa365c94c84e11b0a164c3e1929316160b7c41787d90ef6366419b81750ede03cc07c8bc705120d641be80bb02c14a663bc877d0efe365c16f877b1b3219fc3b788d70dd617943bc877d0efe365c5438399072a4b5c40b81f703f2009c8ec529385be05d4277810e99af05dc2aa8cd6a513386c3718e22a4b31df43bc85df058a19c436b47f9917e1fe28c5c01b042606aa715c77d0ef24a9a6b7c6690d3d1f1646d87c4906320c41be40bf8ef21dfc00d80bf1c552d5e1cc83870f3706fc11a40bf8ef21df43bf8d97017e2c2c17284ef0ef636643b7879b0aaa15342a88b671aee01ac070806d19562bac33f879f0dd6179401b80351a62331c613479f82ee) (ReplayFast.packedGroup 6 0x32ce3bd877919661c2c680870319fd4cd699a883ea6bb2334458535b8a1e35629acc319232d4cf63bc933d1cd11c3e770870f1c3d4c0e3bf87791dea3b64772841b0a1a4c0a9a5c3a10b4616ac29d8e751e063b9c77c818509624d549a59252a6ab4d549708edaa6af34a469585eb183d4d567818ee71c4a3b6c287921aa6a71d3438d53518c4e01aa9a7c1ef0c2935f69708d7ca69710548fa83b6a68306146bec04f26151e2e09185b50b460e641c38dfd1bae378c3c585d7046a37cc2208def04060c646e793410a0a35f417d8df30c3a175c6f783a1030a1dfc3be87790db20a942df8893112a23a4466883d0fda23ac0dd81b90e36361431e83b3268b17b46b553418b921dfc3bc83f91bce106c2899303a2f631b26bec4a704060bec30e83a1030a1dfc3be85050b7e224c44a88e9119a20f43f688eb076e0ed438d8d850c7632142f681b699671dec3bc8d7d19f11e2e091878b1bf92bb606d81068f1737e46f183a11bae06142e487790b6a168c1cc8387046a37cc22082030c3a1d3417d878b07f2379c20d8d690632144c6e7478b8a0a056e38d878b11d5048e2e4877d0ef2056c9a093030042048c7628ecd1cb639f475e861d030a0e9465986d9054a2bb40b18011020a03440988e0985f645ba576ce7d1d7a0e947668aed1c2132ce75e83a51d9a0614762861d0042172425386d31966058c008810301a204cc282918899673af41d28ecd1c2214449824123a60600842e4877d0ef20e8409181630022382465986d9020a0a94068921302622e8417d821b268a39a4727861d2693061c8b75345874206140dd87f51056226c8ed8e87267318742df4cb38b92008400881630742175c25386d31966040c10d80d10266141490980ad082a4ce47328e691cc2187432a847b0c9a4a644315339830a0e848fc861d268d484e00d8ad0a3f33b8423d861923f138262e493030042048c00885d71b3623640b183a10efa1de473a8e8f1de23b9c77c8185102e382436c8105054a034409882fb2426476a704cef90b9200840088163094e1b4c08180d10266141430b932c82470e8498185d70efe1df43bc85ab0b460e3c1c383210a76080c10d9339054a1b6425381231c1239947348e4f1cc23814288830108f6340c6828d0910c6179c31d88e9107a0ec2704c707268a38249a48e82a68b1c1c1d085c9268a468c9a3841508360fe47688e15269314449965347830a0e848c251a3830a1dfc3be8e1f1dc20c04288847b1a06341443185e923454d161d0877f0ef23ba470d8edd06021444684847b1a06218c31d88e92465048e253838f070e0c842d185ab0a7600847738ef91c4a3bc473a85c911b2366c0088013024607744f34123902e06149a28d290246143c9858edb082a494a694c77f0efa34a46c585ed18394d160c286370c764cb4091930aa6730e3c1c383210406086c2d185ab0a760e8499c8707269e393c9a18e04a6730e3c1c383210406086c1d08e7526723be2981c5d70efa1de49a393031d9a39f475f838f070e0c849a28e10a68f1df43bc934726074c0c9954bd38efe1df45e953038b6a168c369932302c610e498153478bae17243be8779071e0e1c19082030436134436c82a500420044009934726924d2c9a88e651c9e4d1470253518c3a4d3e1d0818525a54d361808e1aa6970e8473a8e251b96061402381bb0f2300243c887f2a69317245c75347871e0e1c1908ef91dd23a1c70f934586021df446c8d9b13ce33842f58ce38bd2338a9a1c18715d94d06649815aa63b008498e4ccd870e0e54167877b1df239a477a8e871dc2061415484b105123334382933f8e06478299ece611c0a1d3425885111afd324e2f185c907320e540108c93267747640f75339830a06ec3fa882b1136467a99bc387072a0b3c7628ecd1d92396c98f8e7ca66b23344588650a66716fc00487911131367677c8e691dea3a1c70f82a90602476a659c5c9073616d41cc802102c6004465980aa82b71df43bc85b50b460e641c783871bfa375c6f18ddb030a0e8499082351be61104101861d05f60c840ad8deb1b3a4cb42538c7f98fe1b62996c3a1265306149824d9d8b92141428683f91bcd1f763bf932882b7045c1018df30d5636742e485c70efe1df43bc8471265a1b4c991848b1bce04bc20d8b7718a215dc0ad87dd107221ec25b84e1266335cc638932f8c7a35aa628c77f0ef23144635532d8efa1de4995c4d10db14ca68ed8cbf05114c869908dfca64f1c1466c52ad8436476a693c77d0ef202ec6c485e71a4d360665e86af1ab933263bf877d1b021abc6644dc3902e2f3c31e8c178efe305a62ec5c918b9364e161810a81c70b0c07182769a671abc8f04d0b9d0a3afc776814524023b72670c8170efe1df4691870513ce342c2f68ce09a471dfc3be877b1b8530a63bf877b036618f461287031839305e60b92211a45205e3be87790176205c61485eb1a65317e38d8d9308f530663be8ec51dd23bd47708bdb0962306c3578c192442349262ec0110b8e09dc1cc8395039a066c9564bcf8efe1df45e74bd78bd217ac62f4bd18ef61de45ec8bd70e062f425e9cc8517a617b462e53258e064862991c5c90b8e14c42455321870e0e541678df31bae37e46ed931f8e9a2c0298ec1630215306e3be8779017636242f48c1aa637058c01080110262)))) (q (q (ReplayFast.packedGroup 6 0x88472d933d1ce91c3e2d185ab249e080c18c853b01ae02042da84411df23b14929870f08f3107476a40f180e6086206bc5c70ef61de406b85e108f21c94391831b063e14140788de31bb637cc6e783a1030e389c2978de70c3e46aa713c4790ef2171c3bd8725063603c46ed831f01ae177c6fc81870bc2378c1cd92bf0e46141417d85b10b4613646f584b123c20a946cbc027021503c63bc85c70ef611e439180d70bc217241cd85b5073208c401181ff002203c42978d9726be02bc10980ce81e3172406b80230022007c0784c679d0e061c90040f1a68e0e5406b84790ef2171c3bd8725063608c401185c9002216c471380f1063e17043be839b0b560e3c633801b054612940a880e8a4033bd47628e8724023b829a3c0d70b92008c008823103fe176c9a0c399072a372c0e652eb830e09aa6a7c3a1076511e623c838f070e035c6a7823104060c842e491e78046465e008917982c6389e90980aa9b97065c0fc4d4f81ae177c2ed8d4e88f3035c2ef85db08f2353e6fe8df31bde37e4696c74d0caa02ea692cc171a4a17a45fa4c5d83261f7e2df92eb0fbd1e0e10181c904f511e606b823100460b0c62e40d78b8e1dec3bc80d708f21c94391831b063e09946eb8e4f1cd200940c38783102a20ac44d8d2d0a5e39741d1861f0b7d34b673083a523cd1e0e727818705f617242e385c10efa1dec134827d0d4239b48e491d91c4d11e606b85dd0b92171c2d585a3072a0e1c23c82cf264200943c184cf091634ac1e48433263a14f2695c3bb079d1e0e2e48025002216ac2d1878308660fe429d8cd382c6334a3c1c5c9004a00442ec88d90bba0e1c1ca82cf0f064c740b183c319a7484c0564c938e9a39a47438ee11daa06141548c928f0716ac2d185370bba17643be838f070e0c843c18f031dda3a2c7118cd10f160c0468285e917d51e0e1c78387064216ac2d185370bba0e5416785d90f0639d47788e251dce3b6c747850f05522f7a3c1c5dd070e0e5416785d919a2334c0a28d2b268111e606b85d90b9216d42d885ab0b4611e460f87830a7a372c6968d4f1bf9372e23c85ab0b46035c3c1853d183e17742ec85c90b6a16c46fc8d4f804a10cc26783e5079134b66a784790b56168c06b87830a7a307c2ec874d017634b46c7c6551bdd34b60128d2c8f070e641c387829a9f035c23c8c1f0b56168c6f9802526b214f4696c4331843133c1e74c1f8b56168c1cc83870a761e0e18c8203232e08d223cc0d70b92171c8bc80d70bba4d1c2ec877d0ef211e492983bb086637f46f98def1bf237ac6e7874d0a2202ec6c885e71a5911e606b85dd268e17642e485c70efa0e641ca838f070e3ab43c18dfd1cea3bc47818e251dce3b6c01288d9030a187c28780112682004c6958bdf184209b4100819f1c96076c60f84791b9530862e385c10efa1dec3508eff0dc6328c8fe8d8e8f073ab406b85dd268e17642e4877d0ef618746688d4f1bf23bb47388ee5004a23640c283a500224d0400987831dfa35f417d87050f1630842f48d8e8f0706142e392df0f06391a9a3c399070e4bd618c8e41840633d411a4d4f9d5a1d3406b85d919a2353c46c8e4126823b726a7c7790b6a168c21f8de71a9e35a2720c74d0c3a17642e48779004a236400893411846399497a934704da08040cf81d91c814d1e3bc8a710f36171c2e0877d0ef61a8465391fd1dd54bd63bc874d14e618742e3827b05120bec68f8c5e99a3333c97a8e18999f14442868e1497bf1dfc3be8cd1199e17a45ef53418efa1de405d8d910bd2308a695c77f0efa1acc3578d7b1b16307c1df85eb1a55372e3718efe996332c43858cd29a3f1df43bc874d0d623642669c77b051232c43828cd299270a243be877b0a1a334c66887050d5a47823c5c77f0ef602ec6c687051a05048e3bf877b01761c0c6b640d78b92171c2e0877d0ef61de406b872505f60c6c18f82651bae396c72783a1030e39a4010801123ce09a413e86a11cda472400f8e2681af048c3c58c9301ae0c641639314981f303c2f58d1e907f4d7441f40d782461e2c06b8c9309a235e26bec61d0e5e467c5e8c7191a1e2252079c6190b7d035e64985d70b56168c29d80d71d8a3b3475f8ebd1c22144446c8d9b0caa34a206bc5a30b5614ec64985d70efa1de446c8bd11cea389406b84a701e5035e0c28ef90bae3bc46cd85c90b8e4d043698277004200440098d7d1db6494c1fb84152616011c6e5807301ae07fa9a0c8170efa1de436c8c17054a18f431d8d5897a3175c6cd85c911b2171c6bc84a70da64c5413b80210022004c5e881fb01ae4d0468b881725b6106c31d8ed11c2a144469452db874239a47708e1f22fe3b540c2847b009e4b6a06bc5c90042004492980a901ad4d062da85a3087230f49a38e651c364d0476953478c3a1dfc9a38e611c0a14449b0c6551ac530f63bf877b22fe359c6b1862918792f4600985c903fe067c9af925307ee01cc20a877d26c64d846148bd117ae2f4a9b0ce651c364d846df4c29902e2f6c31e8c291a5239842888e04a6c739a470f8dc126c30614023930aa6bf16d42d18399071e10e4921c0af246f019c10c4d798efa1de40794d59874248dc8b54c7b8efe1de46e18e1b1dba144463d8d7f0c7a35e269ac77f0ef234d2680c77b0ef2357c6b087031ab133fe1d0924322d5) (q (ReplayFast.packedGroup 6 0x2fa60ee8c0c955f1dfc3be8c071ab6357462885e91dd11e0e06b80810bc20e1c1cc82350bba17643bc839507760f0c60b8e651dd23bb41108c4f19020b3c3a692091de11c3e2d885a30e1e177c26c80d70102171c3bd877907361e0c392831f257e009c55781c902152abe38785df0b62168c26c87790b8e1dec3c18725063e16ac39185390736035c04092bf155e4c942e485b508820fd43bf81ff0e122fa46c28ac7159a02245c14be98b46035c040870f0ef2171c3bd87830e4a0c7c2d587230a72177c2d884d907364afc5578027264a176c6678be90386042a5f4c5a30b6a035c04084410bb61dfc3be8d9b18152ec66068e2718b52abe2e485a30b6a035c040844107ea176c2d88aaf038207ec61d8ac507b6305a562cebf08463ba2557c0d7010207fc5628709155e2b865d8808715c11e0e2d185b501ae020438784410bbe176c3c18203038233b46678d79264a366c67088170c762fa2676c70f0f06080c0e081c90b62168c2ef84d90b6a035c04084410bb630f46cd8c171832108c75f4c3d8efe1df43bd877919da356c6b08d5d1abe301c2f487051de12ece6c08d608f071e0c2d885a30e1e177c26c85b501ae020422085db0b9216ac1c78387064230f466780271b3600449929251039207040fd810b17b6205c097801b0d66494c2078dc708f22ecc76c52518b92009c00885db0efe1df40ff92510386205c5e98d850c7a34d49a28c0ca64b373c77a5251804e4d0261ec783071e0e1c19085b10b461c3c2ef84d90b6a035c04084410b9230f40e481cb03f630ec23c83f9025e042a61ec783071e0e1c19082fb0b62168c38785df09b216d406b8081088217240ff8a3308f20fd41fc8709025e2b14557c08b01262aba519c77d0ef61de46b08a331aba357c6288ef51d0e3b8477c86af267d1e0e38785c70f0648242d885a30e1e177c26c85b501ae020422085db0efe16ac18c853b24a611e4905925103f630f461d8ccf1af233449b052518b62168c26c877b0ef22f8463a8c7318da1c0c6bc520b8b4616ac29d85b109b21dfc3be877904362f846bc8cd11aca358c6b486ad0c7a3bd25f0cc51267a3be25efc6d9054a476a387c7790efa2f7c92884a70db20a9406b8081070e0e6411a820305f61c3c2eb8d9b11b2482c5e98be11cc9482e5ef85d70e1e23646cd87790efa494425386d9054a035c0408387073208d410182fb22f606141108e871dd2482c135525181ae02041c38399046a080c38785c70ef61de49288723063e14149748e5b1cc22f54918525181ae02041c3839917be08d410185a30b6a110438785d70ef61de41c783211b3623649288bd31d7e3ba47788edd0742108c63a932518e52f4e3be8bd2a4a3035c0408387073208d410181ff0bae45ec1108cc51dd21b4c60b517b81020e1c1cc82350b4616d4220877f0efa39a47328bd51a6a205c6068e278c7a4d12662c5a30b6a035c04084410bae17241108ee917b606cc60684790116024c1fa83f90e1204bc5504c0d8efe1df46064bdf81ae02041c38399046a168c2da84410e1e0e5416785b109b21df43bd87790b56080c17d8bdf266e33c46668d251af2108c0c28221189e31d46388c731d163b943818c6d23fe331429b4bdf81ae02041c38399046a080c387831f17be4ba45ea4cf181020e1c1cc82350b4616d422085b109b24cdc666842318a12f763bf877d17b9338e29a8722981f1df467189e697d333843be877b181e1c145f485e919e135e67668e271e0534966928e70996f32dc7474c3b8efe1dec6ad8d5f0c5230ea667cebf1dda12c476e4bdf8e1e171c3bd87790e460c7c28292e91cb648847384bd7830e3a125eace5b084639a25bcc5a30b6a035c04084410b921dec3bc83f908f231d46398c6d18961c0c77f4ac581020e6c2da839918d62de404480cd15891c3e06b8081070e0e6438782350b4616d422085d70b56482410183190a76494c23c8bdf0da623645ea8bd697bf35e43874479a4a211e47624bd78b4616ac29d877f0efa31bc6388c6d179a33442f48ef097ab168c2d5853b0b6a0204220877f0ef22f5472d8e691cc239d42118ccf22f52f562d185b5010211041108ec51dd245fc76a8bdf083a06cc6044bd397a62f5c5ea85e717951c3e3878ec901ae02042da85ab0b460e641c392091e06110411a8203063214ec9299302a68f0c6413d533d8ef61de42d585a31ac2357c68087050a760c646764d259cb612c47304c178efa305c6925221a4363982387c5b10b46136406b80810b8216d42d58399070e1c3c8d79209088208d410183190a76494c8d5922104da494499e8e5b1d8e0884625533d81ae16c42d184d90b5614ec2da80810882494c8d5934b1d5e49fe3a6872f0f35494621084231d7548262e3877b0ef24822910c5c724a148063978ec68e1f035c0408399070e08d43874e2789623b9a387c5b10b46136406b80810efe1df42da85ab07320e54101924f063214ec38782a504da178c22092532356389c1e8934ea357168c2da808108823be47628ed51b9e10746804e278b4616ac29d85b501ae020422092530b8e1dec2e0877d0d42389c72d8ebb1d8e08842108c4a9c4f168c2d5853b0b62136406b842326964cf41108cfe9b9f3b142588ee0982f1df460b922124fd1c3e2d185ab249e080c18c853b0b62136406b8c4f0e1e) (ReplayFast.packedGroup 6 0x2b6a1dfc77f181a0efc2f685e91a350efe3bf877d1ad617ac68e43bb96de305a153c14501ae02042e4877f0efa1de41cd81ff054e0efc2ec85dd1ce23bb477a822117a60eec5e684211db20fd43988709257e2b1c38743bf854e035c04085b50b460f0c1df8e710bae11045ea8bcd1cc90efe1e182a70406051406b80810b921dfc3be877b0ef216d42d192d1077e4ba4220873122e211e463a8bcd18e631bc1e785d70c2a46dc7648f031db20f4431b8703009a48ea1e7c0d708f245c40a292d10efa1de42f18ebf1dd23bc476986370e0601341f7884f11d220f43f683b723260f1625382a50db10efe0a292d101ae0614153877f0efa0efc2eb8615236e3b2478183d10742108c30e8d3887870a9c06b85b50b620f0c73885d707c645ea1e1c2a7040607fc0a280d7010216d42d18221236e0efc97485e308823ba41e186d31b364c8c23c8be88787178c9748d9b19890efe1df82c70bc50efe0a2877d0ef24cac2f142a7877e0a9c1e286ab072a0e1c1678145099e00a410180d701020e6c18c92bf07860f3a1e2c145099e313a1e1c1450b92171c1e183c516f32e3424342a7877e1aac06b80810ef216d42d18395070e0a9c2208e6917aa31d4155874d059e482473a42a7877e1aac101814501ae02042e485b50b460e541c382a7059e4ba422082ab08f21cc629883f8854f051496880d7077e080c04085c90b8e17043bf877d0ef616d42d585a3063233b42f2861508820f44153826d0d422de429e873107e92b3e07c847d01d11cc62d892c4854f168c2da80d7010211040a292d10b92171c2e0877d0ef61de462782a7055611e421183f91d9a11f43a6869f0f36323463c867d1d8d0aae3728c4c854f313c253918f0b4616d406b80810882051496881850b92171c2e0877d0ef61de46d08ec51df20ed441e884311d2220442787f3176206ec0db83f905560a9c23e869f1de61b9420c87310d5e1e6c33e8c788e631dfc3be877b190a322c12487308dcb1df43bc8c750d5e31c21dfc20301ae1dfc3be83bf0bb218541e886e5159e396c7348bd51c9e0e841d98187107a23a4427889316ee0c7c99c8e7496ef035c2e3877b0ef20e3c1c383211c0a1c8c640804b0a0a397430f83ee959f1aac1c38395059e1df43bf861507a2176417d814501ae4b4411092e9266e3a1c1d082a9159e129c5e883b4959f0a240a285a30b6a035c04084410efa4c8c23c8cbd157f1ab466046e5877e17642d185b501ae020422082030ef20e6c1cc920906324afc3728e6917aa39d45bb874d010e033457346e58736035c040820306324afc0a292090efa1dfc1df861507a217642d185b5088217940ff85c90b8e17043bd838f044236847628ef907422afc25383b5107a23a44278bb107ea0fe4384929708fa1a7c77986e504da03e407446e5843a087c110877f0efa1dec56786e517b6022c0498419156e2acc398c731248d2f6e3bd877917b6330c33e8cba97b706cc3578c109763387c0258ec507423be423c8ed51aee18841f74abf81ae02040a292090b4616d422085c90b8e16c42d5848b0a7a4b141fa47838b6a16ac1e0c21308250efe355820301ae02041cd8395070e33b455f82cf17b639a47328d850f06302c5d8831f07820efc95f810a8f0739a41dd8bdd0f052f6e3558387072a0b3c0a280d70442133c7748e8705522f6c1e08d2a957f33b435580d724122afc7348e651cea302c3a683bb102d2afe1cd80d70102080c18c92bf028a33b40ff82211dd22afc0148c20957f035c04085c90efa0eec1e28783102e00443568bd903ba2afa676c6ab0bc532060a285c718fb1dec3bc8c1f8a5e1c8a5e8c83d11d220348eb48cf916a233a079c0f30c321cbc5e848ed916a23b25f2c8e9112603ca5c6c01101b204125b7c6b317b52b3e55f81b3171a021c5674abf96de021c55f4bd9873616d41cc806701952f363bf877d179a31c42f48c6e979f1df43bc8c750d5a31c2387c0bb191a17a45ec41458e1e17841cc85d9072a07dc3878bcf07822f940a284a7079d302e3be87791b0a08847328e711cea1d3405d8d730bd230425f2c0d701021c3c2f08387073208d40ff85d90b920e541dd83c5179e07c40cb8010979f035c040870f0bc20e1c1cc8235028a129c2ee85d9072a2f3c5ee818504422f4c7768c4f054a0b3c0dd92090fea3bc4415861d0e9a226c6cc4bdd872a0e1c7328e71102e1acc3a68bdb1cea493c1674bcf81ae020438785e1070e0e6411a8203028a17742ec877d072a3bd47708ee9102e1ab43598bdb059e482418c8bdd1df2387c2889356955f14d413241458e1e17841cc85d9072a07dc557841501ae020438785e1070e0e6411a820305f617742ec85c9179e0efc7568d8508422f4c7698e651dba0fe40c2850517ba3a140a291e097bb1c3c2f09209183d2f3e55780d701021c3c2f08387073208d43bf8779179e361463e863b19012f3e55780d701021c3c2f08387073208d42ee85d9072a3bd47348ee9179e024c5f282cf1d0e0aa45ee4be58e1e3b8406b80810bc20e1c1cc823504060e6c2d585a324120c6477c853b257e387c2888bba955f1c3c2f083990bb20e540fb80d701021c3c2f08387073208d410185dd0bb21de43c18aaf077e302c5d88e651dda088463a874d17ca3bc25d8cd350efe1df45d88816981717842ec8e691dd2))) (q (ReplayFast.packedGroup 6 0x370a56dc19b0362061456d933926492b6e46c85b10b4613642da83e318f630620c6c18703192b3e1d487b69597035c3864ac58cde0c6456246dda2de16fc15288930dba23a49884ac986322b1e3388ac5858e09ea55cc399072a0e3c1c382fb03f609a48e4827d23d2392a55bc2a5156b129c36e4aa7894e2f7a1e2c77d0ef220f43f683b7078a45aa552c31f0e4d2a8e73881871cb60e843bd87790b62168c26c8e611a4a0edc41e88e9101a218c23d84770a0a2a8c13482fb0e161c9c73a4aa3891a1df43bd827d0d4639b437186831b0d2a8606b83bb245127be66e889b8742487a428d25722d5210e3bd8779063e2abc39347f5896248d23dbc0d70f6d1eee3be877b0b56168c0c2826525d214ec3878ecd1cfa38447638ebd0602144468291ff1a0d1c3e06b92290b861c3a3dbc5cd077717441dd47b581ae1c347278e611c0a39943be85b50b6216ac2d1838f070e0c8473a853b060214443c58d050bce0f6c66f418d85060632387c0d70efa1de436b86d5054a129c6ac465b9de22b6c742461390561eda20cc8810f690eee1cc839503de087a155c671054f0b1c36b421f81ae1dfc3be85b50b620f74309421d8776205a0e5c77b0ef248320cdc3a1074a3af206bc0d7072a17840e58399043d035e06b81cb038207142ed85c907320e540ff81459b96004206bc19b028a035c04085c90b6a168c1cc8387088208d4101821d08f22f5439892e8843b035c0408387073208d410181ff0b4616d4220819b039605142e485c7072a0a9c2eb821d0e620c7c8b8933708320aac097848b01fa214220cc5d701ae02041c38399046a066c0e581d70ef61de47458aa1236e39c476c8f03030e31d463981b70c3a013438187f507de20ac42b42ab81ae0e1c0cd83950bae0b3c0408399046a072c0eb877f0efa1de41cd85b505561b941db884311021fcc0668ae5158a1abc4f78cbf037239a210ec38703360e5415385d7059e035c0408399046a080c2d185b508824ba472d8e691ce20e845bb86e52335066e0e585c90b8e0e641ca821d0bb607140e1801104ee066c0fc421d83960e641ca821d043f17640fb421d8b4616d406b808108820e1c1cc82350b920e6c1c7920903fe080c18c92bf043a087c23c83f50e124a5c20c82a70bae46dc2118ec88833035c0408387073208d45ea81850396075c0db87f51056226c3bf877b0ef21aac2f185e50bf610640448acd12362b2c5638ef90e0216fa20cc77d08321dfc3bd87790ede2a8c5c18b7d17022dd45898459049615e456384eb160e196c3ce888888332dfc0448ac8843f087406b8081070e0e6411a85a30b6a11040e581d70efe1de44e68c7518de272c10f82a70bae46dc738863717d90a9e1cc87bb0395087e10e920901ae02041c38399046a1aac15385e50bc508761cd80d701020e1c1cc823504060c6495f81ff0b4616d422081cb0b9217043bf877d0ef61de41ca838f0e1e11e45ea808b012636141fa821f043a36847628709252e106455b8a9715662ae455a8337154e46dc0f891af032a3bcc33f8aa4954f1aac35785e3154e1794136924705be2a92387c0d70732072c1ca870f1542175c0fb4aa19ce2088477a470f8736035c0408387073208d41018319257e07fc90485a30b6a11040a285c90efa1de42d5838f154214f41fa8709252e1c3c1368ac515ca1ab45678ae095cb2edc0438ae6958b2ed40438ae49543035c0408387073208d40ff8145039617242e3839509161c3c08088518022065c0f7470f81ae02041c38399046a07fc0e585c7072a4b2c13b46e58efa1de437291b105111b9635686b319810a9e2d185b501ae0204220877d18e21dbc15586e5179e0a9c635826d01f2312c5438afe854f1dec3bc8c7518e6314c5e787051cea356476641cb828a035c04085c90b8e1dec3bc85b50b460a9c2ed85e10bbe11045508bb11d7e3bb45628e8510a2086c0e481cb17a21cc43878ef1063e1c92387cee91da6187c75f874d0e1e4bc25e8c5c90022004c0c380d701020e6c95f8e1b00964c2c5b7c4a70215214615385db0bc2168c2da80d7010211045508bb10bbe3bb45628b6f1dd217243bc81ff040634d4428831f1de21d34608802700222f6401c8ae690a3176c2f080d7158a3a140c38ebf07423ba42e485c70ef61de41c783871c360c84025872319021414769861f07de009c4288011119a004c3c44bb1854e17842d185b501ae020422085df17623b2477a842316de0efa5d8c2a70bc2168c2da80d7010211045d88817077e11e46408bd11d8a1d347664bd188463ab25d8cb6f054d2ea632a8ec495430a9c2f085a30b6a035c04084410bbe176c5b78aa11dda3b2477a8423077d2a8690482a70bc2168c2da80d7010211042ed8aa11d7e3ba45628ef10c3a1d345d4821b03921944387c289116e49043874ba981ae02041cd820306324afc01382c319952a86153814516de17842d185b501ae020422085c90b8e0e6c1df84790e624afc55081c9039609dc4fd810295430e6c06b80810b92051415385e10b4616d422083bf08f21cc495f83f50efe07fc5e987090116024c5598aab0bd62a825b7c5e10bb6366a153c0d701020e641c38235054d0f0e67088170efa1dec1e18c0f0bd21c145fc4adba69a2f8a55fcabf1ab11c3e1d0877d0ef246cc1db43cf8dc61ae21e1cba90112) (q (ReplayFast.packedGroup 6 0xfe4282812f196a29242118deb1bb645bc55b932c949306143be87790b7e224c474883d078a0edc11084a714912dde32d80d7160e1c3497486dd033610545bb4b7f8362196c06b870d0dba0ea42e68665033606143bd85b50b620e641ca8ee91de62dfc20a83f90a0a47e439781f707c60ebc0ee8bf896ff196c06b86dd07522c1c3868ee11d0e4ba417d819b030a1df43bc8b7707f2141490c84a70db20a945bec61922dd2dde1d481850b6a168c220802102c6004490980ab04362dd65f283c4949f040c36581048dbb293c32d86dd1d9a2d361328b13863e2a9a36eca4f0b6a168c21c865b01ae06c4386819b0b561b745538ee70a6e3b6c77c861f167a3bc4712850f25c22c4a59ec399070e3902589c77f0efa1de46b48d651ac617a431e8d54954f1dec3bc8b4c8dbb293c32d80d7160e1c340cd81850efa1de417d92e9063e3b6c77c8e8f25c2187c36e4a4f949e3aec32d80d70e1a3af42868ebf0b56168c37f8537154e2ea43c54aa7949e3aec32d80d70e1a3af42868ec51d7e16ac2d186ff0a6e066c0c2877f05f62ea46be8a6711ae3b1a527cb070cb6035c3868aa7149e2b6e2d585a30dfe14dc2da8439156a11e420d8e811bce33d42d585a30dfe14dc3bc8cd11c2a1e2c180863b1a112ad6674870b15b5293e2d180d70e1a1bfc2da843903361df43bc838f070e0bec1908a4f08f2361420d8e811bce476c01082a50dae334c9504a4f8dfe0e3c1c3832105f618740c2877d0ef216fc44988e9107a0f141db821b0442129c9538a4998fe376a51ec77b0ef228f45248703149d2a9e32d8b071dd2035c3868ee11daa143474385ab0b461bfc29b85b50872066c55a8adb08f237cc101821b19ea1df43bc8e1f23460c045534ab581ae1c347708ed50a1a3a1c2d585a30dfe14dc2da8439033606143be8779071e0e1c17d8321162611e46f992a70436476c1528ab523f12c4e06b877d0ef628f46b38d650b9a47fc3328ef2960f196c155c0d70efa1de41554aff87561732573c72f1dd52b6e3bd877919e527be05d86552525196e56d865b075606c406b85b50b460e541c385cd0cee0b3c4f787310a621104010816300224b0c09949ef83620e1c1ca8adb01ae0eac2e68677059e19a4968877d0b6a168c21c89ef1db63a3c7818ef11dfe4b8415486e3198127be2da85a3087206c456d92d101ae0eac2e68677266e0e1c1ca82cf0cd21df43bd89ef1dd23bd47798aeb15ce1b8c993828893df0e840c2861d15fe3bb476c841b13dd2bfe0d88387072a0b3c3be87790e9a4a4c14482a91d123a043718c3895cf06c49688677266e0e847438ef51daa18848e1465b95ce4ba40d88265266e0e1c1ca82cf15b60eac06b877f0efa173433482030436196c6ce8aff0c3a3a3c7818eff05521b8c144863719a92bfe1d081dd1aa92bae74382a91de92b9e56d83ab01ae2baa570cec51d923afc7668ba90e9a02ea56dc1b10b6a16c456d83db15ce2b8451985b10b6a0f6c0d88ae70fba080a519c1b1070e0e5416785b10b4613641cc8a3295c309945704ae7875216ac2d18399070e072c29b92f515c316ac2d183a90a6e1de45708ec51d923b343a68cd114e92b862d585a3075214dc2da84390b6213649aa8cd1142228f41d78a5895b716c42d184d903620e641ca838715b62b8416787070feb28cc101470783620e1c1ca82cf0b62168c26c819b030a16ac1c782650a764cdc101821b0cb608043838e8f26aa389478192f31af24bec1fb82a9023e4a5c59e47078b4616ac132853b03620e1c1ca82cf0efe1df43838cb319621fd47118ee51d160c042888d051a0617a46aa4ae181ae17343be87790b56168c0e5866b15fe14ec5738ae095ff2b6c2d885a309b206c41cc838704064c6c11a4ae783620e1c1cc8adb0396080c11a821b0b4616ac29d85b109b22b9c1fc8415014e02a457f8d79247e356257fc1b115b6072c1018387073208d42d185ab0a762b9c1fc80a9014e105410d85b109b2066c3838cb3199e366c08588d9054a355467085eb19fd2b9e2d185ab0a7616c426c935519a232cc3c593250caa333a56dc5b10b4613640d88399072a0e1c56d82cf25d21f74519d31d04691f760d892e9063e16c42d184d9266e33341c38395059e0bec0c287dd1466494c2828d0b15ce108c98e932095cf06c499b85b10b4613646668a33072a0e649539321044207dc5e64a3383620e1c1ca82cf0b62168c26c85b5263a4b023eec1b10b62168c26c9337199a0e1c1ca82cf0b6a10e45198e8f1e060aa43ee4a338b56168c29b81b1199a0e1c1ca82cf2606324c62782891b0a1fd45194adb81ae17343be87790b56168c0e583190cd614ec56d8ae19d8a3b2475f8ecd1c223af4763874d0dc614446c84adb8b4616ac0e583190a76035c2e682710b6213642da8adb15c20fe40ff8441014e02a40854ae195b6072c18c80d70b9a09bc138866b05f6066c0d8818526aa2b84668821b11b206a430c85bf1126225447488cd0fda23ac0db87190e5e391256dc5a30b56072c18c853b01ae1734138866b033606c40fd8adb11d220f457083f9082a0ecc1db88d907a24c946678d7918522f4a570c5a30b5614ec2d884d90efa16d421c935519a24c0c627920b1a2e36146e78ef30dc635ea56dc5a30b56072c29d85b109b206c444988d915b63be47788d791b36) (ReplayFast.packedGroup 6 0x8c422083f907ea0f0c24080270b9a00440d180f0878706ec73483c51dd206945bb86ff071e0e1c5d88321040608c410083ab0b4616d422083f50e120e6c0b78df31d0e387c1808027021606f46cd89e719c20efc2f583c297630eac2da85a30e622ea42204b779d0e061c77a86ff07421df43bc85ab0b460e3c1c388af1daa2ddc29e83211c3e35dc1808d09262e34125bbced5115e16d42d184391d0e061c1d08b7f1be611e4026930f07423bd4743818717060fbc28283ab16ee4bda5c1c3a123392dde74383ab0efa0e541c7848b0cd23bcc00f86e31c860a8c1418c9a834b0f1406b83ab0cee17340dd8e6907320e5401382c30022074c13b81a503f12b9606b82c3146529260718b7693df0e6c2da83990462008c05781fd102f004403380ce81c719dc1d585ab0b460c6429e8489004e038a1e2ca49078a0e842da85a317060ea44f78bb1199e009c5728203040208c422083f50022004c6cd8073179a1d3425888171bd606f421186e495cb0f1452489ef1762009c6678b83075216c42d184d90dfe0e842da838f070e0c845d4844100220fe40098b0b1b3604bc085801b15ca2f367458df91b8e061c2118045176f0024984889a95cb1de43a684b1102e37ac0de842315ca2f3a5d8c3c5149227bc5c185b10b4613641d085b5176232cc1018505046211045db8779017635842118d8e97630ea42d885a309b21bfc1d085b5071e0e1c17d8321175211041fc850517622ede3a68ee51bf22ed62119218976318741d087791ac2108c62f8dea975308c48f349ef837639c43a689ee970729241e285b10b46136437f81bb0b6a16ac1c78387087214dc5be8b81199e2b6c1908b7f1a5a18741d08ee51db237e420d850d009a226c8cc83ee970316d42d184390dfe0e3c1c38d01196611e420d83211bce2dfe11892a696fb16ac2d186ff0a6e16c426c8d251cba106c6804a49878a16c42d184d90dfe0e840dd8e691dc23a1c77a9325030e29245be8cb30a0a47e25bec3a91d0e061c2da85a3071e0e1c17d832116fa0a948f080270a0a00449298441046245e25bec3a901ae16d42d18a3308820fe40978d969493061c77086ff0efa1de42d585a30a6e3b54659850d05f635ec6998d7e878b16c42d184d91d5a0f1438683a91492009c161810913f609da5bbc2c304f52d3610c8abf80e60042524cead078a1c3437f80d71492080401382c303a632641394a4981ae16d42d585a3063209c429d9253088228ce118802303a91c362d885a309b21bfc06b839b0b5614dc01382c303aa042c0848231257e0c6409b827b01a24a82383c5ab0b461bfc29b87791a0232cc20d83191db233443a68d7e878b16c42d184d903760e641ca8e651ce234943a683c518361b8c0f892df1cd9190e1d485cc878b1bfc3be877b0ef216ac2d18d871b121c143818cfd1af60a9e18c853a843b08c401185cd04e207520ddc77b0ef20f142e182a7037630b476641bb843a035c0c283c5054e0e845a6877d0b861de436b82a50daa129c77c81bb11d2224c8cf8ef8843b0e8415383c50b8606c40c28395070e1c34167870725a23c0c77c8cb705121f7410e84a7037623a444985bf0c82190c6ac421d854e0f149688ef10b8a170c0d88399072a122c2988d9b25d20874100819903e11f761448ef90efe1df42da85a308723b6c65f92e1157d1c1e519870710860992383c70d0b62168c26c81b1070e0e5416782a7078a1714524931d0fba1c1a519c5b10b4613640d88387072a1c3416782a70f0e28cc98e8a4915730c7c1014a499af233c4990478784ca4d52386c3a1054e072c77c8ef10e1a129c1e983b5107a23a444983a11ae11c360d882a703963c0c46c8ef11df20e840c28d9b182e205c35986170b7e1e1c44942a7878a170c0c280d70efa1de45248ec51572187436b86d5054a129c1538e7d0e1a066c75e8b078b7e22648b788810e164bfa524c3c50b86061406b877d0ef20e8458386d70daa1c3415284a714922ddc38591f894930e840c28a4883770e840c281ba96ef1df41e285c301ae1de458386d7054a0a9c1d0818516fa3a1a153c3c50b86035c3be8779054e2c1a0ddc83d0fda0edc6c281ba949318745bb8a49076d2dde30e83a1030a33720adc61d0e9a056a5bac8e9107a47ba583c1b11b3623647548eb51d5a1d3440b4ae18e9a3ad255cc6ff15c129266c292d2915f18743108ed48fbb4ba451987dc8dbb4c946f992db0042196e0098010878b035c2d585a30cb62c1c38686dd0752173433688af078a0fe429d8b750362196c06b8b070dba0ea42e6866d115e3bc41e28ef91d9a16d42d88399070e08d46fe822108460f8c62d43c581ae17343368ecd1df21c340cd81850b6a168c20a84411492080c10d91f307892926010866d1d1e199477f818525d2058c00892130156086c55c91cb078922be32d80d70dba0ea42e68665160e1c340cd818514923b1475f8ec70c3a16fc4498895112e23a446688b5115e22a44088b7707ea0fec5d4872f0c5d2dde76285b50b4610542208021156e080c10d8ba90c992ade73e818505f647248ec8e369493196c06b86dd0752173433681b10e1a066c2d585a307320e1c5248203046a2adc1fc853b16eb058c65a4ab78406086c0c2841516e9292632d80d70dba0ea4583870d033606143be877905f64ba45bf861d16ee))))) (q (q (q (ReplayFast.packedGroup 6 0x22644748881107a21a41db842308f637aa46cc3a11d062ed46ed47b58c3a168c2da8441074216ac29b83c3179a1dec7418e891d0214343978d6687c705141f180f08f0705142d185b501a2110407882ab01ae1df43bc8ef91d0e3b846f983e3094e0b3436b85cb0f061ed428283f88f6b061c1d091f88f070e8423c8ed50dcb143490c43e38efa1de496441458b4616d4068844101e20aac1d081bb07320e1c7348e751c9e398411a8dd70c3a108c10182fb028a129c90c85050a1a494c72e4145830e1df43bc8c7e81a303c406b81a5028a0ea407882ab074206ec73487b51cea393c730861d02c6061c010801107c6129c3728a4f01a216fc09988990a0a4c02372c18701ae1df43bc86d7054a2c1a1f1c1870efa1de436c931b054a38220a2c0f101ae05140d2c2cd146505162d585a30a6e16d421c81bb0efe1df47348e651cea398472e850d0836358c6b285e911b23022078c77b0ef20f8c0a280f10ce6307a078c0f11d7105161f183a9028a0fe428286e513de06947768edd1bde1c26211921a834b0f8c3c183a9028a0fe428286e513de16c42d184d9074206942118ddb1bd637e40c384b1175106961f18783075205141fc85050dca03c452487090a6a27bc2d18387073605bc2d884d9074206945ba87210406365c0de8d9b077d2dd60138e8b030e16c42d184d90ef61de439282fb247e461a0d2cd9b034927be1d08ee91dc24c9423d8b7510c51c263848ef88dcb0f8c1d4814507f21e0c07881bb01ae2e0c52489ef0dca1c842e64a4987c60ea40a283f90a0a16c42d184d90f060e840dd8e691cca393c6928e611492061c5d4c47b10ce22d444b8d9b0b7e19046934b83954639d20a2c3e30752168c2da8441082a292411880d703fe008c0a281d095cb3a0c0c391de828b0e641ca8144954708c4101838f070e2ea41904a498f0606ec7328aa31c9d1e0e1f183a901e206ec06b81cb1cea2f440dd80f1039639d477c85b50b462b9422087099bfa108c5d943e381e20e840dd80d70ef61de42da85a30872068c3c1870917aa0eac5ed83c3170619cc2e6872505f62f3c1528bd90b6a16c452481bd07c5292601380d703a2035c2e68399072a29240084bcf804e035c1cc8395179d2f667428bd91da50696091877f0efa0efc0d281bd18a2316c356932e97070e847818ef11db63a3c6fe861f009a061c5c183ef0a0a2f749878bdf8756122a5eec77f0efa19a477f86e30caa35aa5edc3ab01ae0e3c1c38b7f13de0c8433986e50b992f563848783037603c40d185b50b4610e41d0877b0ef216c426c881707862ecc5ea831f0e4e080c2828bdd02463a2c76c8df9030e187c0268bda97bb16c42d184d90b6a06f45ee8ccf07c70f8c1df4bdd87421dfc3be8d5d1ab6301c2f492191db92f5607881bb03461e0c384881707860e845ea8e8b1dca3b646fc8e23030e187c026850f17b72e0c1f74bd581e216d42d184390376068c3c18709102e0f0c5d987790ef616ac29c872705f616c426c83a102460a945ea84b11d063b445ecc1870c3e45ba5eacc5103f630ea5d9c5b10b4613643bf877d1e063bc46bc81231aba31446ad85e9037a301a40bc5b50b4610e43bd8779073616ac1cc8231004602bc5bf853917621c8c0ff85cb102d2ec62da85a308723b6c9708bb28e1306ec07881a303961c2407881cb1e061e0c0dd81a30b6a168c21c85b109b22ec41e18d7917c22ecc09181bd063230f25d9c5a30b5614e42d884d91db63b9c6bc935b1c492ec62d885a309b216d421c8231249e3b6c6bc92e117c11e0e0dd80f10346035c3bd87791df23b540e58e87030e0f141d586730b9a1c8c28285331c3e013c37292111be51b9606b8399072a08c401181ff03a206640fc43c59dea072c1d0877b0ef2373c77083c51be611e490c8505154a45fa1e2c5b50b4610e406b823114662dfc10182a522fe0bec63341a38b6a168c21c83a10ef61de42d88395070e39a47388e5d1cea187c20d81cb059e393c0c3812309b219cc39185050a6616fc7028899009e46a2091c6e50efa1de45d940f18b6a168c1cc838f070e1bfc1e283ab01e2048c0d18bd517620c841018201046211041fa8783169b009c5a64bd581e2068c1e283ab01ae2f461cc83950cee173401382c3179f00440e98a49833a07e24f3c0271b2506963be8779017635cc2f38d20834706ec7328d2d1ce1048e2d181a30b6a10e407883c5075606ec0d289e713de0f0c55a85050c3a0e84013812300223a147698def0026061c02691b88347279c0dd83c501e216d42d18439034a0eac37f838f070e0c845bf83c31492129c01380110026068c7428ed31bde061c026930a834718741d081a30e9a3a2c5e6c1872309292607881bb078a16d42d18439034a279c37f838f070e0c845bf83c305f618741d583a1004e00440918ed31dda37bc026874d149214141f78b778e36497442a4a498ef21df46b9879b07560e541c7848b0cd2007c1518eeb0cfe327a091c61d0742068c3a68e8b1db237e40c3804d17060fbc32a812283471df43bc85b50b62068a4f3c1bb078a03c42da85a30872069437f87098cee29221e1c4790836379a0d2c77d0ef216d42d88e651ce239743a6841b034702ec6b985e707b63482078c3c507561bfc0dd80d70b6a168c1cc838f070e39a477481a516ee2ec419082030402) (q (ReplayFast.packedGroup 6 0x170c102860b0c1a0f440eb81bd02463a2c77e8e47031a0ecc155d1810fc10a9e0d280f10dfe072c40b821f078616d42d1843901a21e3c51785b109b2066c06b877f0efa1dec3bc839b070e1c9c39182fb063e170c0b7860d004e042c15281bd18a2292430f82a722de3a0a153ca2f09624c6210fc1a5078a03c20d2c5b10b46136407881cb0b6a0e541c382cf034a3b1473e8ec91cb60aa41328289108610e409191eb0c761ab466441a581e2072c1c38395059e16c42d184d90b6a06941d4821f08820fe45578e691ce2375c2118122843f069407881cb070e0e5416785b10b4613640cd80d1263a09947348e711a4a39847278187043e141423d8867116a225c91086390b7d087e0e58e4f030e035c3bf877d0ef61de439192530b86105430583d123ea0ec20d2c0f103960e1c1ca82cf0b62168c26c86ff0732068c3c3831f0fe903c6068877f0ef616d42d18395071e0a9c7628ecd01e20aac73e821f0f1e38dc0d2847908820ea42bd8ec705460a0c397879b195218ec64e4479854e06946f18ebd01e20aac73e81871d9a3b14068877d0ef616d42d585a308723aec29b850d112a11e455a8d651ace0bec8ff857b1d8d069610f81a501e1087e15380f1055639f40c38ecd1d8a18740cd80d11cb616fc44988e90fda1c1c6f18221036e075c10f4707854e3b34762861d1d7a066c07882ab1cfa061c72d870d075203442bd8ec70b7e225c45a88111132220443480210e1e1c1c55b841504361eec59e8505240a4c6a386c0f105560a9c72d8ecd1d7a3b140cd85b50b56168c1cc838708723aec29b850d0e1a378c11a8479044231b2386cec51d9a1c3444ac77f0ef228f453a863b14cd1c360108ec51cb639f40c3861d01a215ec76385bf112a225c46688b511d6204455b8ab5167a1e2c708863b06021c6a078c5b50b460eec07883a910aa1104386485581ae293a078c3bb054e3b347628ec90e9a3af43bc85b50b56168c21c8ebb0a6e03c42868de31ad208c464147dd843e034236ec18516510a9e06880d70efe1df43bc82a70dba0b3436b85c310aa182a3dbc21903fd069606b81a48dbb1b741d485b50b461edc22083f501a2035c3bf877d0b622b3c2e192c50c151ede36e83a901a2035c3bf877d07320e5401087b70b864cec306470f80420ea41cd85b50b56168c1cc83f507f214ec0b18011262602b2383c02107520e3c1c38203232e0c8236ec2a701a21c1c36e8ef91cea37f41e1870e8dbb1c1c2d585a30a6e16d421c82a70336034406b877f0efa16c436e83c3147a1f742e18bae8e1f088438747078b6a168c21c82a7055603441c783870e0e39d476d92e10e1e086c10192a706411c1e15382ab0b6a168c21c819b01a2035c3bf877d0b620e3c1c386dd15b60c8438387dd0b8a2eba3eec7b701a11c1e0b185cb19691b764578e691dc23b540c2850d0dba129c98246dd830a035c3bf877d0ef21b5436c85c3054a18340eb92b6854f16d42d187dd08820a9c38386dd07521c361fa85b50b56009c008801b08251b76068878f145e168c2da84410b62136436e83c30e1a3c0c6bc8edb1bfa048c6288a37009a071c986470d8dba0f0c2d585a30a6e03443c78a2f0b6a11042d884d903362e044578ab5147a292417d802700221c3415293190b6a16ac3a6879b0176189c204806a8e1b2c2c0918ee51bf2006c2868dc7016e2b8a383c0d1054e1e3c2d185b50fba11042d58399071e1c1c1d483f507f214ec18c8b4d04011c1e2d185b5088216c426c86dd0e1a0f0c78182c302451b762d585a30a6e16c426c8ef5235637ca153c5a30fba16c426c80d1054e33349908cf1084634941108aa0854f1f741c38399046a168c2da84410b561b741d483f9054e080a36ec7dd070e0e6411a85a30b6a11042d884d90dba3be46bc83c318a11b762d585a30a6e1f741c38399046a16d422085b109b21c1c98191ab0db91f7606b87dd07520eec527ca3305862a8a1ddc0d101ae1dfc3be88550776182a42ac5b50b620f723eec0d70b6a168c1c7838708721f745198aef05862dfc19047dd8b56168c29b85b5087216c426c8395070e215466682cf149e39d47478f0305521f72527c387072a0b3c5be8a4f08363b6498f8e80949f16c42d184d9156a4c7497448558b56168c29b80810dba1c1c5d8831919e91c1e2d585a30a6e16d421c85b109b2066c5be87070c3a061442a85be94933b642588ed090ab224c47487ed10aa2cf455a8cd11b0a106c8b58d1f1db1215644a88cd11d6226444088550c3a0bec18c8cd10e361d3476c916d1c451b762d585a30a6e16c426c8ef91dc24c9476a8cb30a1a0c6452c86dc93df0bec46cc205040103460688e968c83061c91f826a8c73190431c80ba8f6b061c762877b0ef23aec23c861f009a048c2df82a5113245bc44082fb10aa1c9c28283ee8f070bec8ef40f19d9a3af43bc85ab0b463aec29b84790a1a35a2068c0d1159603c21f1c231004602ca0ddc3190405034607881bb01ae1df43bd8779055603443368aa70e461b5c36a82fb0a0a0a9425382cd1c9e39840a2c18723c1034607882ab01ae1df43bc80d1028a1e0c1f184a7059a1b5c71585cb0b4616d422083a10f6a3b9c7478dfd030e108c90c83b70a0a20f447488930b7e187c9298eda8f6b168c2da8441074218743da83f90a0a23640c385bf1126) (ReplayFast.packedGroup 6 0x20d6154916a8fdb20d43f64a498a0a11ea51ec28322cd28de35c85ed037123fe3718688911b22342df48f59026459a18bc30f062d23ae23380cc862f0c5c1ce48e98a0603aa472c29d035d236e1d38b8e919b09f40d34061816e0182463c1df118b005c0c748bf894e105496348b587de497c44048b186921d0a457c3d1082a0f2a454c0b7002a1e243d68060913f0a0c44ed1671133474c0c948978032063a44ac8cb0d71224e445890490ef0bec43b488f828e01fa446cc4708ed22263338bee910f0e9c97c488588060faa441c27d03252206287847a90fb10741db48778d7611ec3a585050e551e5e1d2879690d3060c62e4867874a317a09fc44d027d1f5e0bb87d68a2f152428b4267874a099a42fc3ab255d21760ba924a90ab061c8ff4849830a480a421c775150d20f60bb8b6690730bbc93848378efa49f2375c7750dd51ba63ba86e8828705d40a1414182ea05023adc7710eb51d763b8875c8eb31dc43ac46e78eea1b9a0c7c183031d0ed61d083b48317060c0c541938306064a0c8c183032103060bc80c0821f05dc087473b8ee61cea1f5c3a307d50fb61d183ec87d30e8c1f443ef87460fba415c88d10bd1f6e44687da801320ac0044815905620523e7c82b0f9d1ebe41587ae8f5320ac3d447cd91021f323d3c8810f4d20d645f885c900f22fc40347ff917e1ffa419c8db10ed20be46d8848903f236c40f482991ea20a2416c8ff10f9205e45a88c68f9722d43e54811919a22a23d6c8cd0f592006474889e8f4b23a43d247f791ca23123fac8e5113916fe44c85be8b37223c2cd47ed9112166a3f0c8870b351f76442859a8fa7220c2cd437d906a0df23cac83306f900263ca80088f0b1e140044477874a11da23dc3a508f505760b9815c82bf05cc0af47bd830e4722134c18704d106e60c281b8836b06140da41b7830a06da1dbc3a1076d05860b981608f771de464a47b58ef6323a3c6c18119551e1e1d58c048f0705e43e9476d80524b3a143c0d7050d1dae27c92c48ed30bbc9654767803a32223b2c77b24d91d2617792748e8f007c93440cf8302033a064c1810191031e0c080c6819b060406640cb8302032a0a8c17d02a10fd61d483f48cc31dfc330465f8efe197a32ec77f0cb9121e1d58486890b0eac24244838756120a3a2c77722c90f361d383cc87930e9c1e443cb874e0f2a244c3ab09110fce1d483f287ef0ea41fb47438ef61d2237ec77d0df91d063bc876c8df71df437d46f98efa1be237bc77d0ded1bd63be86f482df05ec0b7470f8ef21daa386c7790ed11c1e3bc87668dcb1de43b246dd8ef61d1a320c77b0e8918e63bd874289171dec3a043e183020f8223cc347252d110e1e885ee887b236c3fb43f986fa166c94e88368787051c09b43bb905a0df21d8c37d107220da1cdc16301590a9e01292c683470e8425886e481e316fc8ba88b081a3110c2d0843c813b0344078809d09a21ef204ece97013a072c06880d701e20eac33985cd0ba228bc3bc877b0e4614bc8b885b50b4610e428292d10dfe068c01382a707620f0c30b8be711d220f48c180f10ef21dec33987230a66168c1c3839b02de0eac5bc43b19daa038c6f942a787320e3c1188011248607fa071c04d2421027606883bb01c63b147668ec90e9a1e6c153809c81c703441dd83f901e20eac2d185b5076211041fa83990f1e0e3c07183870e620c84100821900e6080c3ee8b5700210fe606883bb0f1e038c51783b11d5a0f0c23c84a707f23ae223cc02701e203443c783ab0b56168c1cc838f08f2170c24584870a7a2e3c5c68219025e080223cc0d1013b1e3c06b877f0efa027430643f9874218748c243c58c3a4bb2071c0d701e219dc1d585cd0b5616d407185a3076211041fa841307760ece00d92f681c703c41dd80e305864b921d8c3bb01e20eac42a42a78b9e4802135c21b0405087e253931c834b0e8436e419b8cd217320c6caeb1cd1048e47f880081e3034406b877d0ef61de42d585a301e2048c3368aa70e461b5c18f8539059a2b3a091c0f10396066c068839b0b6a16c42d1838709b206943c78a2f02463b1473e818d0752087c22083f90a6a05bc30b85bf112e22d440880270c820bec1d8810a843f03c40d281231d8a072c73e80d10f1e28bc0cd80d714662bbc1528782831b03c40d281231d92072c73e85b10b46136437f819b0b6a10e440b87b51bc5048e07881cb01a206943c78a2f033616d42d181230752063410f844107f2141413584230c7237ac9838df884d7048c07883a90b4616d410f844107f2141406881a5031a072c3c78a2f033609ac15282a70f060ec606b877f0efa1dec3bc87250406170c0de860c854f3a2c90d8e8284d7087c2d183870736048c07883a90b6a11041fc853502de06942d884d91b2d087e0c680f1039603440d2878f145e066c06b8231004628cc57781d1054a0bec10f8505230e2b9425891e11cf1087e3c7877b0ef21c8c2e1809c831b048c1d480f1039603440d2878f145e066c2da85a31d0e3b849928e43031a11046f983f90a0a14d423d8e1f10ce012c45a878d002e00220c6c0d714662bbc15282fb23c209ac282880d24a623a420a9232824703440d2878f0b62168c26c80f103961bfc0cd80d70efe1df43bd87790b6a16ac21c8817043e0f0c1538539063e1c9441782030402))) (q (ReplayFast.packedGroup 6 0x232c53b8e69031a0b3c13292231572086c6084a7781ae16d42d1802b079a0f2c253843f079e0a94519470b8d7211fc53d870b07a216d42d18bd3194610fc012877f0efa195453b83a301ae16ac2d1917d17ce4d7440092b10be2086c0eb8ab903a2099429c8e051cc2143c6c546b988fe29ec1d3870b07a2035c3bf877d0b6a168c76a8ed10caa2f4c65183a514ee10fc01283cd094e1734336917d17ce3b649ae880111964ac42f886b90436075c0d981d11cb929ee1d38a6781ae1e2e33985cc8e6b035c39a4751874e49aa39ac3a70b9905d606b8399072a05d2385c1431d7202741d380d70b9a199c3368d1c88ff186c30b8ed482eb32e41e541438efe1df43bd876f0b6a16ac2d186ff1a2e02ec30c870b0e0a1c0c39987350e5e050c3a884eb0812288c6a38a2119ce14dc29e85bf025a04bc08b91a716aa2eac2be847f02ea35bc76b417582ea33cc1f480490892354a23fc77f0b6a16ac20485a31a8e14dc05d80d70efa1de423f8cff0daa2b2c6a147518efe1df42da85ab0812352a0a1c70b0e5e345c05d87030dfe1dfc3be81431b1616ac2d185370efa1dfc53d874f81ae17343348eae82871c2c3978d1701761c0c37f80d70efe16ac2d1838f070e050c08b853d14ce1e2c19085cd0ce219ac75a874d1de5050e68b870b0e5e02ec0a1874f1d6a035c3be87791d5e199436a84d70139050e3858e0d1b3e13ac22787330ede1f743a892490dfe345c05d870b0e061ccc39a8a810e5e16ac2d185370176035c3bf877d0ef61de474e8eaf080619a434f814319fe1b545ad8acb8d5a3ad2540c77f16ba050c2018e9c8ea31c2c39984eb0ede113c3e98b0d11161cbc68b80bb0e061bfc3bf85ab0b462a0456585370f1604a475a8bbd0ea20572565c70b1a2e02ec381877f159604a40968bbd06c20572565c70b0e5e345c05d87030e0a1bfc3bf877d0ef61e2c75a86ad19f6120467f869f1d5d2a0646f86ff0b56168c35586e705ca0b7c5408acb0a6d2a063bf8b0901a63282385c6191a2e02ec37f877f0efa1dec3b785ab0b4629fc6ca8a7d09d62a0429b8d8d0e1615bc66888911a1a045c452862f0c62113c2a28d2716ca04a46908bc49a4f05d4199805d1aa534860b983611a413496586815c9a43057468fc7a10b352a063bd877d0efe345c6ca8a8101ae2b2c2e686691a3b3ad43718eae95d3016c5744d1b894e11ea655c02907951ad63a686b49947035c6518caa97a7035c20a8ca317a5345e32a8eac96cf2d9c31a4d0b803649aa684c2a91ab1329e73682651dfd32960ed81b69947332c1e54b13813a1ee42d585a30a6e2c4c29c48558efa1dec3bc8ca3194a21546534d01882a356267fc5ab0b4611f429b4c8d991a09a267ec1b7114748e44514cf387464692678c2a504fa09da18ec7250e460c7429c4bef83ae2fba676d2891c4133a60c3917c99c308140c74cdda58e129c524ca4924a5335637186b498fb19cc63e4cd3a58e12049294ccfa482353a666c5b50b56168c1cc92530a76058c06780ac99970e641c38025005608d2664c8ed0e3533160a28e78998716c42d5847d0949330611081b6997f012c3c94cbd894a03a265dc3a3112132de0cf8278996b23cc3ee4cb3826201940554cb1830e16fa133c69f091a099a655cbd30efe1df43bc9330995348e48b54c9f8a1a11ea643c63b190d2c06332866b18f22c0475a4c9d830a45f263cc6670cca31de5708eb89603395c1ca8387059e2c0473c4c698efe1de463c8c770c7631a2030c04500c12b462198ad1015d22a602288a899373bc43a68eec993318dc2df4c95805607ba575ce69054a1df43bc8aeb1927135c36c4c8da3ba481a42ac70510a932168b981b897a736143bf877d0ef2321431d8c8c877f2f4c6c283be991f18f45fb4c8b85da1bea644c5570a79320e1fa80a918e932068c6816e98ff19d49324c7b84a6198263ac37102dd31c632a8b670c6531be6ee8ddf0b7131b635785f098d719cc299848898cf1b8c2f84c5f87a2183a62dc01f0355314e05980ad18a309440674c4f8dc21ae2626cc4708f5312e25883b6987b0f441e64c3b8e7623cc9594c39854a074a616c2a9037130a62998b4c9843163c0b74c1f8756004260dc341049a0e725d8c72b0e4a156c5d84c199b7a36ec1ce4c179c32385c1ce4c11855206d2607c1d711993036154916698171b8c3434c0788063cf2602c4031e612fe612c866097df09f40d64adb855206e40eb8adb03592f962ed8be497db12c41da4be988be0f2a5f2c1e703a11d76948875c97c722fc4404be1891a14149034bdd88ce1e325edc4a708ed2f66167810297ab17641e54bd1805600947c94bcf8a0a2d342538a86979b14145a64bb5899e1db41e6845d079a2d341ec8b788f771ca4392836f0f752ece3958723067e1d0a5d8c3450e852ebe17686f89753129c1da4b8383ba06e25c0c49f09112df628284a716992de628d85270b712dd6394874306fe1d025b3c8a511211f7e3ef88c496af47444624b4d8ce62f7a061c0c300ed2c1e2ed8b06967b1074585d241076d2c1e0f48ae58572074a571c02b11b52b6e13e916687d70fac8e28d74959f11943304ab788be198255ad1c125d52a9e32a85f29547199c2e785cc916b143c45a4aa18e961c9a462c1d911892a1e20d83b694eb005c3c94a598fb60df2527d19907dd) (q (ReplayFast.packedGroup 6 0x46d463687e91d72064c462874d0506395c75a92591cf1081e1438e9d1d5a110c3cd88dd0c7a195432c83bf013a099414385c301ae1df43bd87790ede16d42d183a3145e286c69e8c6518063544513843f077202a417186d51a8a2eb435684e10aea05cc1b08e470dd2235447088fd07621d6c10387b6945f110c143877b0b6a16ac51784091a2928be75688dd08861e6c31e83bf050e1dec2da85ab0b46102469e8c65180610fc051803915b9237622183bf013a0eb42e180d70efe1df43bd87791b2a35b461282e3145e1aac36a83b91a5e348c27586e911ba1aa45898a1b1a992c4e22783d4945f1dec3bf8443077e35b43be8d950f3602741328a2f0b9e3ad43568d8322c6348c7544a2f8ef61df43bf8d950f36175475a86150d5a0ee46c14a1b850e21962da85ab0811110e1df809d04ca3ab42e1877f0efa300422185d50c2a219405d8a1b0c2e3ad4719874d030631b475c4a1b81ae1dfc3be87790b6216ac36a87b9077212946b58d570cfa3aba432c5b5050e16ac20485c301ae1df43bd87790b62189c035863d10ca1b543dc83b9094a31846198a1b1a7634dc0fd867d0e4a317477f48658c4e16d414385ab081201ac30b8ae11d720e8c2e1877b0ef21c8c28283e9238a072c517917c888730042da82870b56102475685cf18d21954313806b08862f5c64d44439d5a31a432a85cf0c52189c2da82870b561024035867b013a185c2e180d70efa1dec3bc86d50f722c4c2538c110e463bc4381844310c931a66348c01077e099475686171c66060c636c7790ef6170c39185050e4a0e8c8be91c5063e0fbc0278e0c98d302ec1df809d1d5a31dc2e78ea90b560a1c2d187b90a6e170c06b87790efa1b5405d8c690e063ae2634c77f1ac60ee46944c5d8c2e170c06b877d0ef21d3438187051dfa1b5436b87b9094e0a9477191e118d9313602783ee982b46741f443bf982a3ab420a809d1d524b5c1df4c158b6a0a1c2d58409180202741328ead0b9e313466884211b0a10541cc8395071e0e1c94385b5050e16ac20483a30c2e1dfc6518c6918ba3052651c5c301ae1dec3bc85b50b6216ac2d18eaf18de1cbc0128eb9258e330c3914c698b6a16c42d585a31946338c6344ca3874631760c18eaf19461a0c00b862d18b931362108d85082a1dfc3bd85b50b6216ac2d1879b189a18ec6128e3319c731bc0ec82311cad0efe06b83cb19960efa668c63b26a103c607883c4998b00ac0e94cb993d632868e091669887133c2434265850e099474e4c01850e3a72132c5d11d5a09947544bd78ef21dec2e187230a0a0e8c30b863b07d247148be81cb17ad09962e982870efe1df43bd85ab0b4619546008eaf013a310c6ca86e31d6a1ee41328ea51d7214dc2868d8c98870e541cc8387071e100c6da85d31d5e1dfc3be862d0e5e3ae41328eb50dc6084c62142658ef21dec2e1872505f61c8c282828701ae1df436a86d70f72129c1528ea504ca3312600c6550b6a0a1c2d584090ba2174c3bf877d0b6232846a58c010bda34441ed8eaf0efe1df46a585b10b561b8c65184a5194f1ee475a4ca38efe1df46a5867d1a7d32863bf877d0ef6353460185e91aa132561cc839519290a1e1438eac990f17140084c838b8a4be2639c3fb04020fdc17d85050e3131b62e180d70ef21df436a84a7074a3a2492c93291cd931363cd877f0ef6321c6394c3d843607fa608cedd0b9e3b8a5d5c01b028e03b2221d259088521964328e650b9e39b2432c3a5030a2eaa221c5c301ae1de43be86d5094e11ec43291f71022304431a42878b860a1c2214c11874a1df406b87790b861b5c15286d5094e1cbc38281451d12174c51789ea9757313464c44439756110a5e9d1d1118d2f1605d86270f352eae75a874d0f361cbc5d585cf1d5d2eae05d86551d512d6e13e848d0d452b9e05d879b0caa2b9a3dbc617112231c44528eed0c6a173c3978efc8887110c3bc877b0b861c8c75c444396b6110c3db85ab0b46072c29d4aaf804e0742221cbab0a0a1edc2e1877b0ef216ac2d18b5b0a761c9455782fb1cf2478c04e81870c2e22448da85bf0fea20546238443178a39e42e880d726920a945e9847b094e3044653802b03a618041e64c118f7a38ca5e9cee30f7a38fa5e2c6170b7e311c8da881511221fd406b8bc5269209a41528bd31dca398476e8ee30056074c32a81d718cd2f4e30b877f0efa1dec23d920717a6195405d86b31dfa47f43408d9497a73bac77691fd0d661e6a5e2c0d71c9e3a2c7418e851d1200ac23d86550dc6129c61e85ee8887035c2e78bc51c9e3a2c7418e85005611ec32a84a701760f343568442978b185c06b877d0ef64d2413482a504fa1a8c24692071dca398476e802b03a619540eb8c6d01752d6e5ad8eb89757170c143c28701392d960c291ed23252d6e2e1877b0ef2338a5aac319027102fe5c780be9613106404d4acb8a620fda540c413028e04ca3dbc0d70f6e1db404e47b78f6e133c04e4a7b8942121a3dbc5c50b862f7c53b801107e214c424385a307320e3c5c6801f0036320c3db4a7780520272385c41307ed1ae630d83ea863b3bd43dc8ee08287050c04e42658cea1dec3bc85ab0b460c720a1c14304ca3ae223fc02b079909961d383d101ae0e541c3847f0d720e8c38585cd0396199c3368e871de63bd40c38be722e6) (ReplayFast.packedGroup 6 0xe3c23882070b6a19e41ca803b070e0b3c73c8187074a3ae430c877d0ef63bd40c68e690512470c8da85bf0e0a20546238cd90d5a072a2dac38f1cf20e9401d809d040e19942da8ef315d600ec73481871d7218649a48be7236a0bec8b988150406459c10d8a7703ae06d22dac2070cca0e3c73c8187074a3ae404e86190b6a1cbc3658ae70e0a4d241528bd68d9700ec7368eb9013a1864035817501ae1dfc3be8399072a18340eb81ef1aaa086c11081ff1bea084c0128ad08b6b0e940ba80d70efe1df442a860d03ae1b2c3cd803b1d7218640358e6d193a20446878d550c7a16d242aceb90c3201ac3658eeb0caa22448be88a51a1e16d2365c03b1d72027430c806b07320e1c44888a50d96081431a83fb07ee0fd428284331afa08d4385c2fb04051b2e01d809d00d63ae41cc8387040207fc17d82351afa10cc28292528b6b18c4317820518e516c62388207160219e21c7c2071d720e3c7438e830cd219bc744927f1d150e3e035809d040e0ea406b85ab0b460e3c219802524a60fd4669853b231a058c666806901590e3e01d809d00d60ea41cc838f070e08d40ff8203064216c4565878f25f116c61cc83870076027411a820305f639847708deb0442476c15282a917ae3b9201dc06b013a0ea4015801100760e3c04e802b01ae07fc0e88399032e30aa01dc09d005601ac1d480d707320e3c008803b003616c41008219032e0b0c0e945b1813a00ac03582070752004401d8677003616d42d585a3063214ec385403b813a00ac03583a90022006c01d809d005601ac1d4801102ea035c3bf877d0ef216d42d885ab08260fd436586d9079a06f430683e48d97081c1ca801f005605d406b877f0efa0e6436583b903a6182c0fc403b813a00ac035820707520e3c1c3885504020c8401d8679017e2b2a01dc09d005601ac1d48011003600ec7568c79040d21961d491d890ab01ac1d491bf0021205e5898bc08fab046c5a547b9808a1e4a3c7c5b50b5601cc209473598ae31643818c548d17007403f43bf8d16481c62388c8850f075c0d641cb8efa1dec23b8b5b22cd050e10281fe80d701ac0a18eb880d7219404e83a70e6a237400d88dd07320e3c8de87d500d602741d38e9d02ea035c3dc885504121734100831f0e420a1c1df81cb1c02143c71f43bf8efe1df41df41cb81ae05d404e83a70b9a199c0e58201063e4ba43368e9d102e143c702878f19d92156035877d186e215440bce9d0c3602741d383a302ea035c0e585cd04023a0c33682fb102e3b9242ac77d186e01ac74e861b013a0e9c1d1817501ae072c2e682010cda0bec18f8721050e143c9078e23102f1abc9a447b987320e541c78387183202741d38e9d02ea035c2e68201063e1c843dc8da68fab475474e47b98a1e0a1a3aac57d06c24aea3a7cbe710022a9a39ac17514cd1a165888b73023e2dc2133c31f0401050647c87d50281081e04e81750e69057e0eb85f482873ab42da85ab013a050c20481750efe035c3be8399072a183437f8e9d0b4601ac3a6826703de057c75a91d50f7214dc752850d04260a1a0afcead0b6a16ac04e840900d61d3437f85a302be205c103415f84ce3ab42da85ab013a050c204806b0eaa1d4c0ba877f01ae1df43058e9d0ef61dbc1cc83870a0e144c3818d4d1aa218f432b863b18ca34f411a80a9077202045d68d4502e6057c2708d1e84cf3ab42da85ab02861024035874d0f1e099c719406b978a01aa143c77f0ef61a1461a8c410c4e30fa133c74f02861e3c04e8395071e28bc75a87b924b23a9473c82671d5e0a8c1418854840f1dfc0358207050e351c0fd863d18c528be04e86ff0b56168c40bcca70a6d1d3e04e8e9d0a1a3ad43dc8ea48d0b08143bf877b22ee081a207c185256d050e0a1840f013a0e9c0ba874e863b086c0cdc1dd036d050e397879b013a103c3dc8ae1013a103c0cd8175028611c474e86210dfe0e8c3be877b0b56168c18e86e315122f9c4f58801102e17d4605868503ae09f42468a771d0e19dc517827894ef09f40ba82831c86007c0d6419b813a103c3dc8eed03363bac397879b0e9a3ba20cdc09d081e0e9c0ba80d70335099e0ba80d70efa1dec3328266881f103c04e83a714ee2e3a207c5ab0dfe168c29b8c250b6a16ac2078e9d0c420e8c3bf8c331b7e012420183ed00d6287c6a391a719323ba2619c5b50b56103c74e91d50c421dfc50f8d4719e619540248dc0984b16d42d5840f1d3a1dfc3bd8399072a0e3c1c3850d1dba3064201806b0e06353432a8ee09823105468d92c698071b8c32a8a78956b0bec55a4c0189ae0b3a5ebc77d0ef2324a589cd0702322d8256ec4cf17bd28be18c853d0911286e917809891bb221c04e43bf877e352a143c77b00d635243828ce4840f1dfc3bd8d4082eb171410381750c02331c143819d833a00423dbc2c302050a1e10381750c0233aa0bacc0102ea1744143820701ae16d42d18399072a027464a83cb087e1edc0ff823103dd1ede0ba82070c3608140eb85d107320e541c78387250e005c1ca838f07320e1c943818f23a2060c65d4443a3a206421dfc77d0ef635443148c3682eb081c1df85b5050e06742e285a3013a05d48d0843e877f33ac10342658a1e481a103c8dd040e18ac75684430f3619541df826518023aa42e78e331d5e005c0c183a30c2e)))) (q (q (ReplayFast.packedGroup 6 0x1b720e2cc95162229dc0e28229045e07ec493806b033a0ce40de8c6492e7118c94284129233007448c4927962232540f289b112330a640d341c5992a009c5888c9515a207fc64a8b1114ee0844106806b06c6071401381cc838b2c4464a81971a3a17240e28010922324644bf8973122124664e589190126249a4e5c08712e6272a68ecc9514ee2c44108820d00d60d8c68bc02703a934560a880e899db08346764d0d8402080c108820d19ff08bc0354cfb9f4a3e7c20d8fa098b3176c0f385d105e60bb462c81ac99db08442ed81e70ba207ec5f281cf00160d8c0d682e700d531de1098c7699d7117c32e4ce78ba2175c93c4ce599b21c3a46bc5d311ad31de0ff8201062e31da661c56519852a0e12880a3019528fe382871114d9275e5418ce513ae191c51f4ce58c7a18ec4e54ce38b3a104a66ec5830e3e1c3266cc37306d2080a541ca4b150618fc4f04cd394962644044893c99a30dac93d4ccd86e630ea665c727198f1cac3338742998716c451086dc9977163465ac36f0e1932b61d48010994f0fd492983cb258e2f5e2bf8bd69947162c63a4973811602244b94c77803a084c8c58c6918ee06ba64dccb50e7531e6005820103fe06ac0d78c73067231e264ac185030e425263bc33918ed324e18f813698fb08040ff8c7986ca31de127806a98e706bc17781aa98d3084c00e918b05de06ba630c021015d06765888211033a26c44724855805621520cecb1118c231a42e081d30b8a0672636c72f137a259c02b893898d32c4410885d107120e2c100833903ee319600f81a698c7494c2ac841298c32c442e883890716002c1088c2504020ce40d381bf03ed31760f385db0356316600581d294fb00ac9634a4584220802475c8eb00ed288619f82009363007c5884411936228fc3148a44881b10442d4840c937326e451089ad0c52289a475c8eb00fd26e64dc862b0c4e26f24dcc9b90c5a29f262bc33d0401312636b86df09ea1bf2620c58d0e1d30fe17b85ff03f130ee2c68740986f0bd40814bc58a1a2f1261ac4b1116930ce2ed8aa2985714bc5a64c2584060cec0ff4c1b861605240984c0ba4a600ac1fa885517af13cc06b4bc988420fba5e2c3ef24be11ea5dac31f02712eb6186820096e717840158b7296f307fc1b182e915d52dce0e882e904060d8c580cb0104052dc6068802b0b1e034421f85e108ba03fc1e647b188420fbc3d8809a96b708bc0fe4b2f842a0802588c18703064142580c1ff15d7095419d806a95cf0ba40354ae18a261c6a568c1e50e8e17040e84ac1a4f60732553c20d03fd299e0118a668f6f05ec0bf87b6954b05ec0be831902612a760c0817b14cd29de0c38a771cee2a2600f817d02fe498a53bc1831c5d299e11880aa873b17741ce49258b5a16dc20948dd80ae24923efc20502f605f446e8dd9008a012c6d88e0704261f7c0fd81308fbf012c7038ab91d1a1864714804d1cfe01146d883a9000a001c00d8011004e1f7c72648dd830205ec5d082311c9a07ec10d817b02fa299c6d8804711b9299e10282131c5228be0ec81b70fd72d5c3f548dd8262381a464c677090d228e12992b490ab17841e5483988d2197241bc4f10f37161c04e478f8cea09e23bfc6210a260fba3bec257246d1dee1d191ac8ef345cc8c083b50d6206e23b7c29504e91c8633a82768d97033c12881fe8d5f1b145d7468989ea1bea2ccc5950b2e16643828355187519e6268866f090d16e617b883685bf0b7c33f86e68b6b16241b786d10e1916c61a486dc8b5716ac02c805d158116ae597805b1539168e12f80ce895f07742fa88a30371124628184f70db1123e279850102110efe00d80e4873b00a426b92c68733140c37e43958ba206a21c3c52f07ed0c5e0ff836504010a262ac855f09110a0603f8079040f095c066403b8076306a0e5c03b1769063601d8b7882eb00ec18b40d78076312205fc03b107102ee01d92b8813b00ec2dc406b873a00ee035803b18fa3a9401d80d702ea01ac1d485cd0cda3ad404e803b01ae05d403583a90b9a199c757409d813a063473c409d9d5a02fc17d80bb0922123c3bd803b0ef21c9c282809d00d6080c665821b0402061c1d2820701ae05d41d485cd0efa1dbc2d18399070e185c8f28be7238247dc94c847b0396129c257816f046a4b1c1448415064a0a048fe86810c9a19445e486570cb20d540b983f8851300ec333818d01ae1df43bc9167054a1acc35881d30e9232b205dc77b00761de405f82fb0e4e14140c383a5240e47dc8f2877b00761de405f82fb0e4e141490391f7013a080c6658187074a27ac1ca920710d6205443087f722ce0efc34486230d5e02ea05fc03b01ae05d403583a90b9a0274144872107ee00a403583a9017d0a261448eac872b01ac1d4828323b2390a144c77b00761de43938505013a080c6658187074a035c14492c7094e4622144c77b00761de439385050406086c20a8617030e0e945f385bf26924a6462386510d6611ea103c03b00d61dec3bc853515490636035803b075205d406b9260807701ac1038399070e00ec04e8289046a07fc2d5818d0cee168c0dd853b07ee1e3c1c7c3a925f10a26103818d0cee01ac04e83a90b56168c219802524a60fd429d801106321e3c100418d80760e3c2da85b10319072e04e806b01ae10cc0128cdc831b) (q (ReplayFast.packedGroup 6 0x219c4244475891a105423a817b02fe129c25881071b8a0a9416682c71b5a36c4903886310d645cc637c815124921260bd817d02fe020c55281311ade0bec42448978412225a5abcb5710cf02440298415015605ec0bf850516fe002c4334b5780a60fc40c0817d109a2d5a600c17b02fe002c0824475876e485c23a4b7f87524632433c86724612d5e0298091082a02ac282817b02fe2d5c1528107094e48c25abc08302fa05ec09882fb154a35bc0bf800523c2129c0828b358016039a566c21b078902460558acd166a2d5c0418aa51ade0244015817b02fa05fc282813105f62dfc074848d240e21ac40a8d4b25d52dfe041817d02f604c417d8aa51ade05fc13e82691026311c433847a96af06040bd8a66966b014c1f88d5c959b2b3402983f11a5635740418aa515652b3602983f11aba3964029818102f605f40488db7008e383c5528e7b02620bec5d0817b02fe086c0538d4b23b52ace1c9817b070a05fc014810318020412041c083008a012c6d240839b46011c6e640539ac6014c0418ea6924b45ac975814584361c2a047c2fb04d1020e2d985a50b6e16b463780830096014c2db8397256a0014003814522fa4d74755818102f61954958808f010a2aca0a2c6170c32387429a8ef6811b185c6384053811a02ac23885b30b4a05ec0bf87df054a02ac0468053124a0ea423885b30b4a0e4c0bd85ad072e0e140bf8acd028a14ec55185db0bb20b3c26c8105004208d4927414582fa05ec0bf85050262051413683be828b0bec1c9817b070a05fc1678b7f004e37640a28104959b16b42d280ab08e20ea40bd817d02fe00142828acd0bb6009c1618aa3020a14ec253813105f6478473b4acd810202ac2388393072e0e141678235154a16942d6924f0a75219e25381048fbf040c083802909b1014e0c0817b07d202ac28287df00a601140258dc51b4a2a946d8817b02fa05fc09882fb239e36b40138849820604141528145894e0512029c7df015616940bd817d070a14146d18df7008e373429a8aa50e1a37ec6ec813105f621240298397070a08d46f8861d0e9a219c25384b114fa3782029c18102fa37c43a68b3500a62b323efc0ab0a0a086c0418da31bee011c6e68535040607fc5528dfb05f61f7c4248df10c3a1d3443384a709624b346f048498bb617646e98849012124965ab892507e91e5e3cb81b696af02342d983930df206040be87671aca06040be87670b660e4c0bd85b7072e35ac53383dd03de198430a408d87ea0ea405584710b6605f42d6817f0af6175c04685cd124a12942e88d6516ae01cc0734d658b5a0e3405584710b6612942d2839302fa16dc0bf8c6f0096382c5528aac811b141405586710b5a1694238866d0a76023423885b30b5a06040be84a5071a0e4c0bf8767155b0a8c074408d873a0234322c17b02fe009c1668102812336dc0228de0811b06040bd808d1b6e01141f48de0811b06040bd808d1b5a01141f48dd2811b05ec0be8d631ace19c46b7866d000a001c6b280831bf6191415292eb238237c430e89ea810706040bd808d0122020c55646458cda05ec0bf8dfb020e129c9188df10c8a191c4334d658ce235bc0bd817f1aca35ce8ed8d71854a041a6b7cdb1008a37626b2c5c30bae129c35e847b10c646048b983b5036e0f440eb86109ac706040bd83e88157358c6d98ea1008e35940554d6da44e353a6b5c18102f635a601284330159359e17d81309abf05f40bf8d5e9a170ea46854d639ac602ac2d985a50b6e16b46378ea1009635962988e0a9ac702ac0c0817b1aba0fc41f44d61a47a063a5abc18102f605f403b807d00160fc405640ab815606040bd817d16ae3794022804b1b72384c3b38e3902622a9417d8e7f003606040be817f00ee08146ad8d5f84fa03926adc0011ab535760c0817d1099356e44c826896af02ac0c0817d009201346d1884d0b6e16b4204484d803601e2055c5a5030205ec2db80ab08720fa601080ac81570fa41c9818102f60e341cb8385004a02ac6ad8049009e35740c0817b02fa01f40fd81311c150fa60c0817b004202b420a85a50b6e2a7421c8d5b009e357c56f818102fa1d9c1fd85a50b5a141470b85371cbe3b7c71e82670c3e08141f48b571099357e0248393071a0e5c1c28d5d95be30626adcecf15bf05ec0bf8ade982b0014003862118292d9e3978b669ab3006c6d947c5821e1f144184d57866e1cea6a9c5cf0dda18426a8c2050325353624680e89a970a940814d4985d6074a541c4611505351e17782e703a5239610888e49a8b144423d4d43883a4c2a6a0c24b08b2311269fc08706ba058269ec2e9049e06f40fb4d3b85ca1b9a69cc3a321ed34de33b8d3704f634d61b3816f099634d269bc67706da03fc0b78d358b0a2f7a699c511240d34be1d48b8e9a5b13e427883cc9a5710cc1fa4d29849a01aa693c5df24f1348e27a86f49a431e8c02042c9804e0b240ea4c9588d60332588c14702612c262328c7a95cb074c1b582e70075067664a80270339071658488b6833b325458881c514ee34343a38c95162207140ce8a771a1a17045724d1f8426080268ec74700d526c61f283cc833b32544d8822f04522c4453b81e5037a06740354cfb804e074a568ccfb15a2108421190d295a3439420e90d893970dd42c8816e9363071410149278ab6) (ReplayFast.packedGroup 6 0x16b41cb83850dba1d0c27381f10e821b3c44443538e821d64387430585be04640c0817b156216dc1cb8305049619845de430585be04642fd818102f62ac419487350e0216cc0b883b111f600dc5d38353170e0c145df85b90cf61a4440b867f8e762f02182c2df023205ec1a98b870e6a060455881710bf60ca401b8ba70c022ef41dd8827076221cc47d838d0b5a0c143a1867b0d362ee42a78496860b0b7c19481190e0205ec0be881717821cec33f86290cf62e1c342874904c20c12300c5b7072e181c95a45fb82f61ddc3ba8bbd0c0a2efa1a9c2df02f6046439a8181156200dc5d3827d13121c042d985b70b5a0d4c5dc8eb707ca18042fd85cd154619cc252435382fa05fc6a642df82fa0e342d6817f05be2d843a183530d221a3c07443538b5a0e340be82df16c21b743a1866702f62c841a98181153e258439a85b7072e2d7c39692b516ba1f843ae8327064a2cc459c86990b9a2bd41c98397032a07c40e082028ebb05f40c08a9f049613bc17287750cf616940b88385076223843ae8d3a8fc305f416f8b610b5a0e343c3ccc70db91cde333872a8e5b05f42d6838d0dba1d0c33389610e56139e2d283850af61d0216fc17b02fa2c841a98181153e1cd42db832b0fc22d7c17284ef05be1cdc2f284e70e5a1c9c27782e50ee616940b8838507622384374875d8d561d0239bc2e50ee605f40c08a9f02e216dc1cb92b516ba092c1be87c70e6d1d6633687288e6f13bc172810e85bf1dcc0be8181153e05ec59087010b4a05c42db8397070a0b7c38687990afa1cdc2f292b516ba092c32a875c8e6f05ec0be8b210afa1dcc0c08a9f02e21b445ae824b08b20ec41fc88e10e6e1baa368c5b7072e198216fc77302fa060454f81710b6e1aac16f85e50dd223841d884e78486092c5988bf916b90b7e35587010ee605f40c08a9f0b6605ec0b885b70b5a0e5c95a8eef16ba195412585e90c520ec45968b31120e23843ac86e709ce0b7c3cc867b16b22ce43a484a50ce209ec36887868fc30cac3b9872d02f605f4590835303022a7c39a87010b660e4c0b885b7072e1f84393879915ee4ad437d86fd1dde2d74355867b0caa092c3ac8901120e23cc1d8873b05ba153459c869516b12bde0be8181153e00dc01a8b530c122cb257ac03516591f8639685b30b4a0e4c1c287e10e1a1be433387288fc305ec0bf86c10d7e041a25bc7e1106612da501c18102f62aa41258b9a918705ec0be8b9d02362d223eac17b02fa1f52449c17b02fa05fc57a811b15f11c0637f85a5070a1c3c3804817823215545e0473582f605f40bf8afb02322bda380c5ad071a1bfc36e818102f605f42db839702fe1e6440b8d8f15a62c0c38087350496091c6818beb256a181c01b8cde8e6b05f45a285ad071a1bfc36e8d070aaa0cdc0bd8b990afa0d840bf8b0303022b4c3b881710b6e0e5c39a83b1120e238492686ab1126340c95a85e5118634143018cdf08ae13b41fc48c38b5a0e3437f86dd1a0e05fc58184ef0e5e1baa449c1710762230c0bf8b0303022b4c2d9839308b235041fc85e509de1bec682473582f62e642be836102fe2c0c0c08ad30ee216cc1c9817105c20b5c17282dd17d632bc6828c970c0a340c22c87350df6360c35586c519ee493467c84dd11251cd62f28609188a337c46084ed111518162db83970c0a4ad2380c5ad071a1bfc36e817b02fa1e6440b8d8f168a341c2aa8b990afa0d840bf8b0303022b4c3b885a502e216dc1cb86611a0618f422c863b0e6a33bc3808439087e0204501887e94b32c340b04a0389c613b467c83b919bd1c062d6838d0dfe1b7440b8d8f0b6e0e5c3308d030c760604569824b0c7a1d340bd8b9902fa2d1468383370e0215f41b0817f16061dc40b883851952280c11a81b1006a2fac0de8caf05ae0eec40d82b09407060456985b7072e1984681824b02fa2d1419b8a0502fe2c0c0bd8b99140629dc0b880810462296432a91b5247245ac731857b1cdd32a62d6838d0dfe1b7440b8d8f19de060456985b7072e1984681824b02f62e640be8b451a0e0cdc380857d06c205fc5818a030ee229dc2d281711b221104040823114b21cbc8da8ca91cd5296616b8a5902c136461cb8385086608d4397817b02fe3bec26b82cd020d205e0bd817d0e221c1440b4d8f82f605f438187d58faa2e7a5bbc61f009e0c04289877f0e9a2dda6c6cd2d0139362e1b982350bbe1d026c4c24d0431361e184820093630e94888467d9af226c2273c4e70cfa1b9a6c2c55d02a1360e17986950df9360612b80ce9aff13f42524d7d809600226bdc185001122d602788b49af30f3422e92c69aef0fdc6bac45b24a535be22f92b49acf0e8c21091b895cf0c6400f829304e609e42e181bb040206b4126836b04222b9a6b2c3190401357614a866b0d4d1cc61d48730991b08cc115806a98e309e4173827a917b167c2d092c7117a0f225abc19313de09a2433c04f08362a1c8cc877e906f116c33982890ce62d3441b8488909b185c4484849893612fc242447586fe0c5466c8cca815745f49ae92b081230e948fd405380a616b42d280ab08e214e429b817d02f60c7c0984053815606040bd817d02fe141402983f101222d5c246884d08ea0114424886701062a946ec80e504fa04c417d8c8c9093014c28280ab02fa06041f8884d0016))) (q (ReplayFast.packedGroup 6 0x16cc1c9838d0b5a0c143a18b270a8e0cac19887990e4e0d5477b86551dde0d4c27184ed09de2c7c58d8b250df217f435e85cc86a705ec0bf817d15e216cc0b887d307f223f416b82e50eb62c5c59286ab175d0cc62d6838d0e860d4a182c2df02fa043c0168121030205ec08f8a9702b22c8c22c824b0eee05fc578870102e219ec1828b270a8e0cac39d88f9111613a427184ef163a2c7c59286950bf62c543cc82dd0b310c160be810f005a04840bd811f129e0e342d686dd0cce0c1434c85cc860b043c0168121023e05f40bd894f02fe1a3407442df821e00b4090817d02f6047c4a7817f0b4a0e342d683850ada15bc58f87990e821c3c36386cd0b9a1ca43a186970d3203a20acc10f005a048408f817b02fa060454b817f15e2056401b8b1a82b305ec0be8181152e05fc5788601006a2c3a016c18102f616dc1cb8159155200b422c8661173500b6087889302f605640c08aa9005a00dc5c880350c022da2016c10f11260b7c46184ef02e205ec0be81591632152419883050f3215bc44588c1023a0604554897714ee2e6c016879306f632646a0437b82f605641828b9b0e020e342d687870e4e195477b4305821e224c16f88c309de0b94198817b02fa056458c811d0a920604554897714ee16940b8838d0b6e16b41cb8385060a222c46f86610e822e6c35586e7005a19ec3a187d50c464cca182c10f05be230c0bd817d02b22c642a488930ada142c5cb84ef02f625e42d2838d0b5a0e143a0870f0d561b3436387290b9a1d0c33d86971a7612545ca42df866205ec0ac810f02fa0df418282df0ada15bc5cb85fb0f310cc60bd815912f205f41c685b70b5a0e5c3bb87710ee62e6c3cc8b9f256a139c3a1430582f605640be8b19021e224c2d9839309d2138c2768b95172e2e442fd879906f6280c22b83050df61bf46c186c50d1e2e145c487d506620b741ad885c860b05ec0c08aa90c120c1222bc17b03022aa40be8b190b6e16b4028805908262e4a1bdc5b7072e0dea1bec17b03022aa42db839708b2115c5cd8b9106f7180c95a42df821e05ec0be8159163215240c08aa9112605c42db839711161f7447c924910da0b7c5cd92b50c0600dc5c842df821e05ec0be8159163215244498701071a16dc2d682df0cf61d0c3ea86271726335c0288412860b00d45b442df82f605f458c838d0b5a355c5cf87430d1e125c5ca415985be16b41c68787030205f4087811b15361b445a38459049605ec16f87990ee205642b888930e0205c43ea87270a8e3bdc32a8eef060a230c17284ef07f2222c39c88df0dd50c160c0817d153600dc01a8b410c122caa16fc17d021e046c2db839705be19845a342df821e046c0be82df1666060454d8571112616941c685ad070a1d0438783050d5619b446184ef06f6151c5a587430cf634ec46a8b0d1a7d0b7e0ac810f0ae2046c44985a502fa0e342d68397070a1d0438786ab0cda0c1446184ef06f6151c5a587430cf60b7c69d8d8b11aa020452c437b821e224c27782e5030205f408d8a9b08b21ddc2b88171071a16b444588df0dce19ec3a18728860b05ec0bf869b0bf6041a16fc17d12aa0e342d685470a862d2c5a1868d0e8505660c0817d021e046c54d8955112605ec1b0835d06b21e645998b3b006a1a14595410f85be16dc1cb830502fe0b7c581810f1a0a13bc172837d140a05f45a2818115a605ec5cc839302e20e342d6839702b22c4c36e87430cce164c1bd832f0666325c6178699006a2fac0ca876924e607e22c9ca0502fe2c0c0c08ad302f62e640be836106ba0d643cc8c55195e139c01a8d3d17d50dee12587c482b3092c27782e5066e0dec0ac87c486f7155422c87d6821f0df416f817f160605f45a2818115a605ec5cc87010b660e4c0b8838d0b5a0dec08782e105ae0b745f58caf192e181434d8d030f3211642be85930e861be42dc8b130d56337c2aa84ed0ea9164e0bf8b0302fa2d140bd8b9902e219ec34a869119ee2c4c2a784e919350df616f85b7072e1ddc182c6611a05043e16f817f16060604569810f006a2faa087c2df06fa0dec1828701021d0df60bd8b9902fa0d841ac87990d3632ba1bdc17d05be2d140bd8b99071a16b41978337192e1cb4589410f82fe2c0c0be8b4503022b4c0bd8b990b6605c41be92b30f8e23cc01b8cdf0b720dec67b84e9021d0dee33d868f1626155439d430583022b4c123824b17d6181468142df8e0206040bd817102fa1cd416f811906522ac418285930b2e165427484e309da13bc5dc8bbb174e2efc1bd85fb0f3219fc35f83b1048e092c5b6860117791afe2d9817b05c20b745b68b870d2a16e233fc5b3072605ec48388fb0eb61aac37c867b0d1e19fa2fdc5a5070a1afc3a0437b82f605f41a7835517161a6c3cc430582f60b7c08c818115621cd4182803516d90c160bd82df0232060455887350e0205c40be838d0b5a17ec182837b05ae0b9416e8b8b177e2e1c3028bbd08b21a6c3cc86c10d561b145dd85750eb6241444588170e5b1a443a146c182f605f408c869b0f3206045588459065216cc1c98171184e1bec5d7881717821c9c2f2867b1e021cec47b88f90f3a222c3ab8d408d3716941c286c10e810c1616f811902f626240be830506a20d3c1aa8b7b17161e64342c68506a716941c283528d0b06f42d28393071a) (q (ReplayFast.packedGroup 6 0x32e662388d09967494c5a483f6995f10cc6b58ca68fdb1fb42124ca98db60dbc6204ca587e221545eb86c0994308244544b17809e2c5a64dc2ed0df9326620e8a4f10f9325e18a82029903170c5d94c6f8c2e42c262ec617229d315630b910890df1aa44374c458c2e3d3a61ed23918dd30ee0258f1e98733d342e78f50986f185c8894c35808a3db2617c1db1ac232925cccb990dbd2db62e985c30a6a099c18f83f704222db2079c1870a220c0407949258fe6204c4924c27a45e025a60ac1270f9a204a605c81304d12fae2979252978307dc0d345f38caa077467e85f291ab23548da4bbf8c2e4cca5dec53524a51bbe2e185c10dde1b525ddc04b26652ee630c9342975f0e8465f4bad88ca19725d3c6170c3244925cfc1db0fce1fcc4aac18f12aa3292466c81503ae23341344b9d8a5611025cdc1d505d207425ccc74b0ca102d605a8096972f0e846be4b95908a21ac4c44b79953a17041188a330e762de45774b578fd220545ab4b93846216525c8c1d103aa0ba40fc4b8b8c2e18648484b89846207fa5c3c2cd0db51f8e3f18632970b0b340e94b7b860218643e346258c4a17ca5b9c31b04012db63b2872896d3083c1004b678b0232225b0c4a70d812d7e26783cc96bb051c0734b5990da027421583f496a716a42af828086830c241a082009697494c1fa857f0ab214ea5a4c43110d92d1e0be818100ed2d1609d8124964f0d0c1a08b2707160d0c1a080cd00ed2d0e3d387e691b3474417d88d903252d062d4844096770d0419c82009023119c20447e390221f8a59cc72f0e312cde146806a85570aac6a74b33a3ba11da598c36b00752cb642283b4829f006c0a7821500ed2cae2d78b2988120a02593c07f08ce01da58ac36300d521b6202886c892b10c426388bc8243170c2e08b26823f2ca40908b15023e2e1a090c12109292ca659b8c9702362e12320c71d0c812c9e25d8d2d090d190619f8640964b009c08880f903a6075412781f88f37494c6bb879a9647009c15c8c3703a52c860bf817d01c92c7e12880cc80fb0cec03e4b1d832232843f24b1b86e61c3a58cc43b0b02161c0fa4b178a1e0fb2589c7e710262c1e5838190961f064c4f787bc960f075c61c916696070b1413b4afb9536129257cc5c525ed2bde0ce8af5858609da578c25104692b7e0c191b50fd2076446289551aa92b4e30b86191fb91f7625887dc9583147c1fb4ab180520f6426183cc9553093411a4a9f894a13f40724a9b8aae157c1fb46f589f61bd254bc04f001129f625f8a758936121a52cc50507ed292600d80ea940b14bc24441438286064a501d241188e26261db8415149125e618d868492ef1f9c3f9896183b223140db8955840a30f241bc52f070e20dc929494f8aae0272405d1d110161ef2483c50f009e46ea482c31904f1240626b88fd80520f3247dc31f0e5523e6184806a91ef1dbc8da48f38c32238630d8fce91bf1434310809091ab48e49a488c3828a45aa047c08f040123061008893862e0c82447c11101d52236975871b054a222e3a586de90e708545d6486d880e027242ec53b0059209e1fd83f6902f187c6b347e1830e32e2055c61701551f761d2888c8faf061c96e47d5809a350a3e3c18323991d560b987548e9f185c3a747c5875232023dac00b1965072e2ec81ca864b0d3c192479d830e35f23ccc04f18691e1e60586c08eff060c8f24779830629d228bc3590a2d1dbe1d08d7a80c30054030475d85ba20f23adc22f15811b2e6c086ca8eb32dcc933475784522a9a170c5d705c10b7e2eb82de8e9315546ab473b80464a3239cc5d31ab907d633b8bde83e707d41c881f28e6b006c447472d8ba23172380c04f0efd1bae335876e8da319dc93246cf86e61d022cac0270b2913b61b484ec8d9b13ec6c146c780522b7a360c5e114f911fe2f0847e8d7f0e8469c45b989fe16e21ccc2f907311abe27a86ae8b4711b42d146bd86d2337234dc5650b611a5e33b827a8d2b009c58346858cee09e233fc5690f69188e3bc85f48c0b14142538bde8c07074c0ea81e503c633fa300c461019517ee1a485610db917de1d385e10b990a7e2e9829f035115061848c8c8a7f15042ce853e8b3308848c986170ca2165e9ae87ee8b2b177c16681d48b2719c4163827689d713ac2f386e88ae3156c320454784ba17dc6b74325864a0b4c3ca450b9f7a3f5c20d8fc689db1c7c274c5830e1d139e2d283850bae1d0224ac1191671115e2ef85cc86fb1ca4393866d18750dee20a877a86ab19bc2668bde86a71d3435d43318cd60a5c13c43058b6e16b41d4840885c3173c376860a85bf173c376860c82e34a643254159982a33ca087c61916cd00b60bd817d026a382c0bd817f0b4a0e14182802d0e821b343678106805b0cc433d830505be05f4087802d024206040bd811f152e0564591845904961ddc0bf8af1129a1c0453b8171071a16b43cc8ccb06aa1b7477b8b270caa151c195873b1dde23e447d85db0bb2222c1d88e731d96138c27682e105ae2ca2198c3050b8e0b7c0be810f005a04840c0817b023e2a5c0ac8b2308b2092c3bb817f15e21c042d98393071a16b43a18331164e1ca43cc854706563bdc1aa865506a63bbc27785d70df22c92182c2df02fa043c0168121030205ec08f8a9702b22c8c22c824b0eee253c0bf8af10e02) (ReplayFast.packedGroup 6 0x60c0c2817306ba089c40180c10ffa01441058b73066a0ccc53682e38cfe257a07cc05b125e097c531815d13a60e0c0ce863d0c7e29c451c924f188103065318777136a060c40181230ffa03044af83330776082c16d82e300ba18a44f28a69143e29b43488764818305442b385691371016e0ae89d3071608dc0ce818501f2268412a825d136a38fc53180c1130e021c1ae822510121efc3c1805100ae016c4af8a1f0ebf159c0a840f983ae05744e98237033a060c0c284290ebe3dec10689b51c7e03044c38dd501f11d7e0ae89d3033a021c4c381bb018110a601382c3039903e607c803519ae251a060c15d13a60e0c0ce8d37139605bc538856b0b1e162c3af8a3914aa03044af40f982f20614043835d044a00d44048123128e1f6c1dd816105aa15dc4f980f914a905761c1819d049a10a40ae8a7116e61c3a3fdd04d209e1d34824415d870610a41268251049e26841298a630eee20ac0b789870afa0d844978179136a08dc0c18035128e335c0ae89e505b60eec3ca8b0d0ffe058405b820a82bb26d411b892f006a251c66b88630afa0d840bc819d0306015c10587fb0ffa2c34959815d05aa04644f9826d1401335e196833313ca218e069895e905735940ce4429833a20ac5aa858f085120ae128892f049e0934114819d1056006c43189038526069a431c183030a4102415c59d136a0e2c0ce8183030a05444af80571e420a4c632475f8b3a0e2c43181508853494c66b8a388183113411b8183030a022c1af8647044e202440387bf1056240c06084290ebe015c25889b5041a3e0a66bc19d14ee2b9c0dd8183030a08a48228f7b08424122431c58b14aa06740fa859114e2163c51c92531212060c0c288631c861acc4f982c301f6004400e88bd19ae411a431c051033a29dc0c181850ce20e7416386df0b82177c63b88631ef6108c8244e43841e06140ff82291f3242fc21090b49c830e0c128825702de38fe18c81fc99af12c466b4e3987c2244271bc66909110a061b5825300d5028603c846101420a0209dc13b026138ce2e38e2b87ee12245ef855f1c5313c43cd4e278aae13c42bf809c9c4b23a43524e238aae128429d4be987ae2fa43054e21894e1b7a70fc21b03751e460c280450f2138761268e1291f723ec5de469d85421a7270dcd770ace104a475c14711d50b862eb82e099fb013467e4ca183063282079c3a501e534161d18d049933013464c4cf9874633e270cc3a10f252a5e1d18a968faf0e943eb47558ee21d520e5c029039536c61f38db09c2f0ea493c46f18bb21bc26efc5cf1bbd239600f88e48f170eac3c54e158cde2c0a558c5d9156124062ee89008f6f009c3db4e1382720dc411a4e099c1214b465940d787b2035a708c1530271383628281389c1332cc2908b589c0f006c7b24e05874e46826abc01d1aad38062348bf896f3008c5bc4ae58ba22b926a6c02b1a9930ce1d48c32953b008c2ed8a9c9bfb17442e642a788660a9a657c025195d37e601591d89b6b36d461e4df785f62bba6fac10d020d22d630f88b498bf48e456d428789620a1a61ed18122e6353c62f81b6981b1d2c36c4a9d953a08c4577873b03fe0c540f48aea966712c41548c3d1729218e8218e5918ee3cca143cb3308ee218c4359173102a303413e8263050d2cce2588b3323ad37ce27886da9bdf11943304deb8b122c6a6f3c6110cc309743304de58c2e3daa6f1c61721812b962ed8ae49bbf1994376869e9673186459c4ddb83ae073222bc66508ad255691c8954916b12c420d88b49bb3106c0d148fb91f62ae26ebd17323a225526e7d07f0c3a41e238ac74d0e2936c66d88621207937360c281831fc1372e02680451e7d371e30f862121e937161858200989b143c6264dc38b121b925f1c50f10d6215c5f18c4c9b83081465fccbf0401317e0eb8c5e9b7f086c8e74dbd8bb24532461c8c323ad36ee1ba87409b7318749a94d9b8c3a366a6dac6530c991e463c891929a3b239468e4cb98552464a1a9c50d06a632e423d437b8b7e311c440850f009e0dea6d9c04f00963f126d8c61f0c3a40a21bdc4a706f64b1a42ec3850b5a0e34190885c902f013440b4da78a1e42da3f1c7e3031d35860dc82051ac125560ed89549b4333840fe4d9f8c2e454a566c41515991bc61ec86f10c1532a665486d49b3b09f444e42e18dda0b84308825d156d366e4f588cf06a5350626b8d409b3301340248f069b1f19946c74d9386024baa6c8c04700963c4a6c7c6ed0d49362e1098b3e9b071bb436a48d5830a23526bec7b3013135ee37681af0d4a17ee2fd86a097cb0f5c3304ae597ca079c0d68ae503550a1e14381b89adf351c01d4d678e521c8c1b4c3690e8135762b284129aaf31dc1098b469a9b2a741188758977706145dd44839536120a627cc4f0d49340e0c181db1a05350e1b98c409a83272c36f4d3f8b1e10fa556c17f0b5a0e340be83930b6612945564d3b842632fc68f4d398c2e4562683c6172561110e0eb84429a0b187c8da4c6f8c3631ba681c791198133fe21b842f0139305660a92ea99fb187c210877a99f3187c2df4cf78a6a0fda677c28316ad193e3a5864e91f7333429a88fa81e318740784cdf8fe606e266ecfbf0caa3ef266bc1850306410a0e2c6170389331e659852b0a3e2d620e2c1c5256132fe0ff82fb2559)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9260ce824904e60dac100820d06510926149819c8467080c12482330523067453b8291191a008411b42918682067211bc2b505e2040a119c22b046608c40ce8a7704e609e43c792a30522080419482b505f232344c88a0b068e04c411b896a85f3060c0c287fa8493080c02d824905f10ab61e083f4849302a4052819d14ee0cd464681630b0a0ab415a82f10d2e09249408b4b02110d0e1a08272866b02a40ce858502c60d04156c6850f1e0ab4196c53b0ab20fd2195c2b5051a09ca194c19d14ee2914035828b056a09ca17cc20306e20be40ce824b94ee0b0c013822904f609cc2e38d4704950be61018371046a0b5e126820085a70964160c1830b02160c48889d71f0d0abe397829720950ab6342878f0a7d092634b827b0cea14fa122c9d71f2908f62d085811b0202c211dc72f215502e63ab806a80b702e402d89090f85061e0fd8c648173067405c82c7033a08f418d8311030e060c0c2823b209908f60c380b9033a060c0c29049048a0dac1b782c1019a08f2122c187033a091413c8249017229dc173803b040109260c18185030e02e40ce924f04760b1c8264187833a0b0c05cc05b033a061c05c80f9146502e60ce8249249e02e40c18185055a19c4101904d062208ea156c19d030e09da142c67704ed08ee35581850306413c8248707047509260c380b900b60674118823304ee09160c18185209206743388675052208f6826904f04771d3453841878492061c02d819d14ee0d046464237823237320f0c3110405061e05c805b030e0bbc0ce8a7704060c44580418793e6274c1ab8081033a060c0c38185134208ec16a8225100a10f440f81e1055e048c146819d052e1aac2f28183030a1bdc82586e314d1048e01181cc8173067414989f300b602040ce8a77048a090c18880b90246251c1428805046e274c64681fb05ea0c9211bca77030a089411e823700d50a164f982430172207c16b89f30486061c4f282d310320674188824514ee060c035820d0509048e4f982430172067418889e505a6091402d808114ee06140bb82ad191a01ac4e98237041a08944da832502460cb412e83bb0eee298a156c9f3048602e44f282d300b602040c18187055a208440e8807251e08f44e981fb050b0a144da423d87220614112823b047e08f44d08a63125e07b4060c46d256902e60ce831b06220d6c1ac8a71130e1644387405b833a02e417c805b051e091202dc0b9033a0a4c17c824300b629dc0ce831100d602e417c80c103f60a2c8f4830303390c960d483038b8609da17cc05b01820dac53b819d01720a04171c2b500d50a061848a44848b0c24139424384e60672105c56902a103e62e382768173067412182c30486082c05c80c100b6067453b8183030e27cc122898706b20a0418481fb00d626d416882d7104220743fc928f01f22794142c32d050903e61688183030a0bc417982ef128e29a44d081e1006a17a407c4281848609144c3819d16aa082c02d8280852319c433a8706850328040ce8a77030609ec13986710cea1c1c538824900d60d0c1a2895f147e04647fa42458416016c0ce8a77048a09cc124824b852201aa124c28d033909160ce820b13e6030402d8a7703060c641848ca318ea272c03580270d2a29542d0858f14e2042495a8a390d660be453186d90c76423a121c20b0182016c11a4227856a0672105c0c1033a060c0c2831106e20dac117837314022d544c38dcd14e204644af92810cfe28fc82740b98182016c0c18185044e24bc1258a63048a02e41b8822f130e3dec0448ab7147102e6113892f048e26840608243136a07ec122820b00b6067453b8183030a02fc035821504e606f47bd80b91e41082e0ce82ef041509160608227125e090c4da81fb048e26840ce81950416089c4978243136a091c4d08195042203040fd8a010496298c02d819d14ee061403582811a1a0dc41b98275130e31ec55b8a710cea16a451c86dd011228fc7cd422780b60f845318245049226d44d082270426031a113c0c103f6067453b8227037a08bc05f8272844f03040fd805b033a07bc3b4820b85d209ca060c9d3018208fc11e80f994c60f8449740c193a6082c02d819d14ee0614060892f044e261c0438225100a207c07c8309062201ac16b89f305d20bac4d08035128d0b5e16882ad830e061415640f993a6061410580c1125e089c4c38087044a200c414812302f2016c0668a77030e280407c895f05c619fc536877306560eec16882d700d50b8e1a381fc85af061c4e9820b044e261c0c280c1125e021c11288031052280407c895f100e048c0bc80cd05c627cc500867f14da1dcc19583250776279416b80d3128d0b8e50089d3018224bc1138987010e06745aa80cd030a0dbc15e8a711ede3e6c08c82e3147d089e4e980c1125e080c105805b033a29dc0c3818506320c24188806b02de0b4415a858f13e628e4156808b1042201c112420b833a0d7c1a8835d14e228044c3831913950336927819c81830674927805b03fe0304066415d863204da07cc11906520c0a060c5a908ce11b450f8a630c4e16c4536405b921206740c18185046e0e2c0ae89d300b624bc12f825704b638fc4d080f90416261c72089cb0852163c538925314720d7c8588f952092399c113841d018242b400e92f88417067471f89b513a6) (q (ReplayFast.packedGroup 6 0x8cc18d8185215501764b38a2700ba26f202cc19d04660c24002805b06320c6c0588187046e19ec2b8807f1b0a089402c84611b0108960c2823a80b3259c513805912710016033805b033a08cc18c831b030e0c2433d857100fe361418882fb14ee00140c285bd1b5636bc78c8f3b16721cbc47788e312ce1f34452812706be08140fd820d0c622774035835d047e0b4414589e9065e1e5440382250102021c300893886bf016c0ce823306320c6c0588187046e26e40ff835188be31ea03fc05b033a08cc18c831b0162061c11b806714ee084c00e807f0aba14ec33b829318ee0cb60ff81a704ee174469e43258526164a148c9ad11ba256211bc55907e214f20c3c06701620674119831b06220c2418c805b14ee0abc11b806b05160a141748187033a08cc188830914ee08dc035805b06320c6c05882af00ce0a2c14282eb03fe084c6c280e5003e019a11bc351033a08cc188831901620cb40b780670eae083402d83250d7a0c6c18482fb030a093c129825105f208dc2b882d71b0a0a4486090bd18da3ce216bc01d12050a462b88d8506be0a4416b841086bf06147cd8f9718da3c1a1a8caa700cd0cb6033820d045607fa192c05b033a08cc18c831b01620abc0338311061229dc196806b041a0c942a081fe865b0a2c15b8284864b08cc0ce831906360c44058816f00b609bc15742f9852a174c0d442d7811218ec4994237800a06142de82d712e2262c8609001024e1f3447786290e31019e058819d04660c6c188831900b6060c0c28207046e3dec0b78067055e13b4148826f05f10a464c88a4b19a6024c57889e080cf0a4411b80b10466016c0ce84ed00ce1104169c67109ae177416386de8523016c119819d06320c6c0588237062205bc2d4853b00ce09be33c84d1058e2bb42c94067840e06140c1904d00b608cc35e8415033a0c4418c80b1046e05bc7bd831b209e0bec2de904905f22644485871b11ce4a641e2821b010e24f423081ff08821e340148067002108de0c28183033a08cc18d8207209e0bec2de826f043641241488415046e413417c83c505831c6c12cc8ed116508de1378291014e0674119830914ee323412c8671056e08dc13b429180b608cc0ce831901620c6c157819d04de08cc1848a77191a09641488244855f0cb429f426f84b202c40ce823306360c6402d8021174202cc230826f195a07fc0338d8084df322429f84390cee310a12cc23305f606140c1819d0636081c82785bd063237340028153024e1f34477871b04b2164c17c4259830a060c0ce82330636081c82782fb0b7a0c646e6800502a6049c3e688ef055e1c6212bc19d062229dc17785411601081e058819d04660c4418c8a77040e05bc1618231024628cc2e381ff017e2bd2103c19d04660c441848a77040e08f6114806b044f0acc0138b23046e03e2103c19d04660c441848a770586009c081842905ea0d7a058c19d00b616142bf89e7047a08cc02d85810b0616142bf82270a4a02c42cf819d06360c4453b81ff040e15041a84207844e06741038245856a0a1211ec2270466016c2c085830b0a15fc29280b10b4207ec1228bf90479091611981fb033a089c103828500b616042c185850afe14940588311061229dc1f182b300d6095c16942078466016c2c085830b0a15fc1138525016216840ce8311061229dc136824503f602fc12c83e3039e176c32e8207058109660ce8a77047a096459b4245833a0a34119805b0b02160c2c2857f044e1494058859f033a0c6c188830914ee01ac0ff854104520d4211ec183030a275c82440b1833a0a4c0ce8311061229dc0c28285047a3194174806b049e096c12e80b11222275c0f18f94847b16840ce8311061229dc0c281fb041a084c03580b9178e0adc1768bf913ae42fc79c90b1080628ac51286ad1439089e02d85850b0616042d0819d04660c6c18c81850a7e0fd411380b9064a0e44145826f03da16c40fd82131b02244411e92b5048916c6113832500b616040ce823306360c6429f83f50516168c13b822714ee0674119831b0632016c29f83a90b8631e48ec43258466067418d831900b614fc2c083f5044e168c188830914ee01ac1068c7d05260c922d1c19d06220c2453b826d04de0ba41afcaeb18f909be2d0859d0782104c00e81a681730674188830914ee1d5c03582b3033a0c441848a770eae01ac14580f9033a0c441848a770c06002c05c85c304de31e40d681fb03ca2c0205cca77033a0c241888277051602e2124c671058a177c36f4227833a016c2c2857f13ce0674119831b0632016c29f857f0b0a160c2c08a7703060614824835f049215040108227021509261fa80b10492275a1afc19d0466016c2c083f50afe16142c1859f0b420c6c1888183030a3dec1a8891103fe01bc3c64351830606147bd9049033a08d41c8825304a20b5c1a88a4b05f219c42c982c70db21b7c14b85d70df90d460c181852092108c0449043127a0e7417c42d7932225fc31d898a849307fc03785a28467016c10182330492060c0c2835106be1bfc0ce82d7046a0dfc1b5837304f619ac338904b0ae20be43978a8e85af0b5c101443d909e4a641e2435f840609240c1818506a2067453b904f25021e3c1b582e706af00ec5b94351833a092e101822f04950cd61a48d868653067414582b30485) (ReplayFast.packedGroup 6 0x38e00280e28ad300148e3453f85462c8224ec005115111b600f82a1164110460c0817b174610445618093155510460c0817b15ad0db608984a301cd0566002862102b10d7e41286e886070bdc145c25503ed03e60f2828b01f20c0c0d6435789f623a20e1c5c7038609da1a1c2d703aa0dc4035433589fa041a197c29305090ca62828a9285f3160c0fa42e38df61a2427d848685af074c12781d4847b18e4493823d0db90b4627b84fd090d03e600580f903a50b063388b02852b079c5b1429184b6033a140c19503321a9a138c36d0211095e01081088497092c89b8513203d092e287850d204d09164be801080db01b43af42438ad21d0a11fc7b919bd08f624e8e3684770b9c58a4225874a1e4a103c2e716e62cc4927419d919645cc8c084b1055228dc5f64185878a1d341604183856e0a3413b40cd859a33ea05dc0e501d6158c0a840678bb2173202ec2850d0a06b40d782b5057e2baa02dc05b00ba143c288910e80bb4464289910480b74074809850d2021001602e805b000a14140ce831b0cea1cac53b8067017609d41b782011a52080a05dc05b019a019c02d80050a0a067418d86750e5629dc1b9835680ff0c6c63f406780b6067418d867518e101760ce805b0cea0014282831b066a1ca202dc005033a29dc0c1805b00ba019c03f823304760a1434b8311030a02ec0ce823b0306001402d805d00fe08cc34b831106120a140338a7704522cda0c2c19d0476060c002805b00ba01fc119869706220c24112806714ee08f402d805d00fe06740c18005046619dc2828bdf094e061403385e1040e08fc068823b0d2e0c442ef8707044a38e44eb423f83063db47c68f8110ce3dfa11dc19d0586019a119c2331fea3fac2868fe884674214289851120ed0896033819d0586067402e8067030a08942c58a77046608bc1148027021208ec2e381d305ea01ac18483428477067453b8af504f60bc447c4233833a01740338185044a168403f821d0306001402d82071396275c013842903aa09742ed92b4844b05bc63a82c306224c54164421d81a22dc42c78c7524cd0616033819d058628cc2e3818515dd081e8488fef0a2641e203fc067033a081c2e3807f15de0b0c0c2c18515e901fe002850524a6067403382070bc201fc6bb84410b1e279a103c07f033a019c0c380050a0a494c02e81e11842279a0f0c3a915de2de410e41cf9b1a110203fc19d00ce061c03f85c7039e09c468b80050a0a494c2c3805d033a019c0c3807f0b8e073c1388a3302de0c2453b823c839f06741258066830f0c44941407f94ee0674002850507ee01fc929858700ce017457b81cf05e60b9c178827b030e31040c2916902de1f7a0e7c067033a073c53b806b04522c0421441cf86122cec13c418789ee0674002850524a6161c033805d04ee09ec188818502de02e20c2c23104ae048a05dc1cf017e07fa05cc027020501fe33b807e80cf017402d80050a0a067453b8183030a373482785130a224114033904680ff02c41448e2880bb0014282819d14ee2d5403f80b900ba0db405d803b1ac902ee0dd819c81730674146807f833a0c640028505026e2d5453b827306da06ec100824d068e0b8a02dc19d14ee2b9c02d819d051602ec03f82e918c901fe02d80b900fe067414580050a0a29dc0c28285040e0fdc6bb8413060631da05dc05b071202e403f821302a2067414580050a0a061405d83f7040e0a14175801f01c902ee10983c11aea103205cc0b9065101fe0ce805b05160014282822507ee2a6c2b38c9080b7067453b805b017601fc184831100d61d5c36e80050a0a06740c285650ac20fdc0f0407f80b601fc0c341e18162081a0c3ca450c7102ee0ce8a7715cd016e0ce8a7715ce016a02ec19d000a14145aa831914ee09cc0dd820106e200ea02dc05b033a29dc1008203148a083405d806a80b7016c02e819d052606741888a77061201ac10681870b8631f40d44187833a0c4453b830900d61d5c0028505030a09dc06282070b460fda062c4cb17bd016e0ce8a7700fe0c24188805a80ff080c0ce82950cd609e40ce807f14ee0c240fd806b049e0be203fc31106d61baa02ec19d14ee0174106821100d60c4403f80bb86d60a4c121407f83c2067202ec19d050201740ce8a770eae01ac1888b5a80bb0014282819d14ee061403f8187040e19dc5ef80b1044a13c404e805d08ce02ec3b3840c8177067453b815105ae0a4c3688285062202ec1278b0080bb061c1128185000a081c0ce805d02a2007414986d100f60a1406280ba80bb00140c2868b00ba42dc79d89b9080611b41484225833a00142828185040e19dc5c0405d830a0894289805d1e3108960c28f3500bb1cbc02e4207840e42ec7fe8513215d081e10385110a1a3fea103cda7200d061e0028505033a29dc0c283f71aee080463e81ff062201ac12882d70826159c54d80b1030e42ac0c2851118da3c620c3c185217631b479b40b18cee122203fc0050a0a067453b81852186400c2888513217242cc033c6771c55016654d8e28800b06141038005214e019c0ce823306220c2453b805900b701ac1068c7d05f101660ce806700b608cc18c831b01620c2403f8d85033a0a2c122853b0aae3242002c19d04660c6c184805b0cf615c418c807f1b0a02c40c38237000a016402e872f033a))) (q (ReplayFast.packedGroup 6 0x45ac10d826d040514e60078aa51c1502b60bd817f0042352c05640b982f6003c1378539108a20940108aa5072606040be838d072e0e1405c8c171bd21e1400a801718321d9c71e40b982f6003c137817f058e041c253867104f60c6c29c884123ee14fc41d91d12302211441280210016164c13e83a1154a16ac32280b901061af205cc645001e2a940c0817d0ece2d1c6ff8205017119160078aa5030205f400a80171b4a1d9c6ff45ab830205f46a28dfb0f0a005400b8dc90ece392229fc00f0f6e2a947018e5f1a8a39ca29cc00f02f60b1c0bf8ba9020d003e0078e7689cf108421dc61f18990f6e287803484db09b4590413fa2e61af205cc1d9031500d61d28034815b00840c0817b174220640564055a302168a01ac8dd08f5003e01a800f0d8e3a4a028c18102f62aec0448b6a806b01442738539004e05ec0bf8035094e041c1528055101a357c8b34055a2e6394c5c18ea6806b16dc2d9800f0d8e01441ed853f0b4a14e4010843b004e0e4c1cb81f7104200d4029818102f605f40bf83b50b5621048e080b909a2041c5fa8ad91a322d445d282a5048e015409f811925d502e629c8027001e139c01a8261072605ec0be838502fe02e22d5c3a1112114fe00780350a5e14c41d0817b02fe14fc08382a51d6e2ee4705453f801e139c42680348a73003c273803502f605f40bf880489cf003c273803489df06040be85ab169e2b5402b8c3080a3003c01a805109cf05ec0bf800b0206300423e82a50026014c1d0817d01d209f423bc58311e9014601a800f02f605f40bf8805006a003c0bd817d02fe0144013800f04c20e4c1c282cf0cf2175c33783ab04c20e4c1c684a1164237f415140b9859e01464018106806b003c1d58261071a0e140168817064219cc01a805108ee02e42738723071a16b429f40b987260e342e68aa309dd01460078b4d09a219cc1d585a50b5a0e142ed85cd15461d046404035871a00b41308385102e003c1908b4d09a2191436385a50b6e00d42209252806b003c36388210b6e16cc1ed838d005a09841c2881706422d342688645075616940bd817f08761a6401380b90a7206040be85b70b5a06f40fd80111ab201442d5840b00691a660078385071a0984016881706422d3426886450d8e16942db843b1042129c1da8845247214e410d8eb3106a394a322c261072606040bd838502fe00845338bd88a7f2a4c3a14539904216dc2d983db08223772277c5d10a7d11de0078261072605ec1c2817f0016300408184d1059d11b63d38040848b026492a81b6847f005c0ec823f0321003e00788a883e313bc172879f0dcd003e23b83ad04c216cc2d2817b02fe11b40f8800f0c8a11dc2bd853883e30914322866508ee0eb40bd817f0206041436986c503e2190c3ff41f18cf616cc1c985b7072e17142e985cf07b607c2346cc850d7909161308477075a16cc2d2817b02fe0914236c68d0fbd091623b83ad0b6616941c985b7072e0e1423683db048a009c010882103ee4ad422082350822374c6f88ded03ba2fdc5e5863f17e514e61d6882107421a62122c5b70b6611dc1d6846d07b619ec1c9817b072e05fc0818105059a1b1412285c50ba607c60f892b5104200440c0817f02fa0e342db85ad072e35640288413043216ac6898b051a222fc42f48842848b05ec0bf826110ba040c08286d31c2e05ec0bf826110ba040c08286d30b6e16cc23b83ad08da0f6c2d2817d0b5a14e493b800d104209144ab8a110236382a236c26102f605fc3678103059a1bb42eb85cf08ee0eb42d983930b6e0e5c1ee861108da07ba367c5d70b9e217400792768d333a9c7558e5303ba1baa346c5b30b4a0e4c0bd838502fe13641678027020911de4548ea104c205ec0be817f1d260e9c0148ab3020604142f0884b054a129c34c848d08ee21ac40a92eb05f604c442e86670d1a1eea34cc5e1074e11b413085a502f605f41cb817f01d209f48b38813188e11ec282813310ba49dc33385cf0d322e44367872291bf00542c148dd801221aa454c2610b6616b4252817d02fe039c00f8aac90bb169442e489180122cb2431c5a502f605f42d6802d026214e2412c17b02fe20922b4c4030ad121360be817f1005212e015817b02fe135c0824035830205fc5f88b05006a2b52415d1c50d1520864108e92806306040bf8031005e2a52412c2c7020512be37184ae90430f4c753481f919e180240cc21b1a01205e0bd817d026520266a780091089201e20e8d4e900b0414401c47d01cd1ffe2d2817b02fa16b40998131063e14da11fc5830fcd0016002823e8f7300143dc4225800a08923fec005176d1f7600287dc8ff700146cd47f9800a23da1bdc00506f51f6e00288de8fab001468247bf800a33f23c9c005177d1e3e0028cf88f1b001471d4789800a2eba3c2c005172d1e0e0028e188f030014483477b800a2a5a087c005021d1da600293328ecb00143ea475f800a205a048c00501211d3e002884c81570014055470f800a1dea37bc00523c91ae600286b88dd700143a740f1800a03c2374c00519e50236002808c82b700140ad43eb800a0faa35ec0050f091a4600287808d1700143c44689800a212a33fc0052369180600289ea8b7f001444845bd800a45f22d8c0050b7d168e0028be68b0700143c94009800a00222b8c0052615) (q (ReplayFast.packedGroup 6 0xc4c185899093730e2c1c882a2936b106c667878e935b186469c49a18a6a324a050c00b014113de2e1853109ee2f7a1cbc5c309a20e5c33c4967899e259a4c8c22900d5262e28e8b80930f1fdc2df412182422f7a4bfc4d1099e44c24bec4a118d525c620186e889ef170c29880590911039e27b80e692d7022c02040a1828e02824b3c5c317be00a4090495f94923452058c1f500b202c2137cac51a6e09ba4acc273017e08024abc67525ce081c482494f84a23252389c33906c61c4a065c25101951c1e110874d138627e41b987069267160421f4639926618e2386c3730e19251e1b185a4801b0eac0068a9f01d924f66c48ab892730cec331c31500d5181e3348a7a84bb0974303866292670d2451048bd87ba10dc45e492f80422e3a488c09d0dce135445e45678abe118c04e407d867a01f2038c56700e20542485c33906ca01aa484c50d0dd11a0e8e091f711da09a490386830e31241e1b587fe920708342d581a691f32ef429a831f06f923de3ab806b062618da148c461052123d60238c3491d305ac0b180a911c7080c612832091bb1f7c6bb84cf005210cc21884851536073a468ccc90c01091621182210489117627f845d013922a60b181029123432c442c3d3218921b61eb809c90c70e8c3b4427184e205ba42ed347120a0c640dd828d109b08041b5803a9097160445e48438bc21b046bc8581013920ee2e38486906f00840b18104906b00a45af482b8bb200a43b68add099e072c5588581102e35e428e809c8b1716142c581f490430b3426b882086eb16441ba8b930e81209630e8b6490431774360847f0056075466288210cfa18240418d430db120862cf84ff01062c6c36c4819841e08a40fe443d8c3a108421e83ee82e319540b885a2902f121c5b38bde901b0e2417780ba900b1434387417b809a10740bd4803801a173202ec27b04ee4a2c19c806a801f003c02e47ff801e35ba02cc00f00b11e6e007879a8fbf003c7194207801e081a3ddc00f1c4d08ee007823a839f003c0e74343801e0d0a06bc00f01ad1ede0078e088f3f003c68e4787801e2b923acc00f19491b9e0078cfe8da7003c66346cf801e32ca363c00f106d1a66007886c8d27003c5a4468d801e2d62301c00f0c05150600785408c8b003c5734637801e34322ffc00f191916de0078bd68b67003c67645ad801e2c022d5c00f18f916960078aea8a7f003c63c4539801e1e1a277c00f194d104600787588077003c01d41cb801e072a0c6c00f031905d60078174817f003c05f409d801e0272035c00f00d50f3e02680088243003c2e092c70b0235e42438121129d0e5e2e08027059a074c36d85ff05ee1a4c27d86fc82bf178446888a10dc6057c31b8c670bde075c1e88cc508fe0a9425383ce82bf1b8c01585e111a2228466a86b7094e0a941e68cc507a2057a0b4c16918a50e4e30f850f0dd10e3630f870e83df0e840f74385883a4b8a182c1d7007907be0048b94834b0824463418b88361c020c0c6170b6105fe33b84a1052e1a9a0bec6190b610476286811c82f718845e2411d90560fb205cc7e90cfd02b600c878c810719b436d405385062c72028d1730b4500c6024861b110900b618d8696801f003c3db80b91ca614e401680ad001d00b6016800f0f6e0e4c0be839702fe06240ec81ef0062014c028803715e6047457e405180a606040be8a99023a2af2018c02d03b20e5c00787b7072606240f7818100a200dc48a803080a305fc4a180318b06003c2d985a502f605fc3f387f3037206dc152821b03fe08140c5827d0b260a143ef402d801e1edc5528393030205f41cb817f00622a240f7802d0036039c5908079168e09f41028305171e00a40108e0f1cb238d43b58de10096076400b89990f1900b61cb800f0f6e0e4c54481ef00622a940c081a50102020c0168db71cb2014471a80b703b22454208402d801e2a940d2808101062a243db839302f60e341cb838502fe1b1c0148103054a00b460c8dad1b520e940ec80170d19104602083b58f461a42016c1a5016e00540bd817f001e00a408182a5020a129c3638411154a02040418a890f6e00b42778e5f074a1a2401a91f70a0a0ed429f44ef83b213ba016c17f02f6003c0148105094e1b1c71e80350a0a1444016831b1c9113be96a81b8882306940078a8900621edc552817b02fe380c7078da50c8a37fc01480b703b2040c02082a50f4e337a0d2c03108223a4c01083a7034910460078a8900621edc552817b02fe37840418da31ba637443638029002a07646f48103044a0a9466f43b5863600b20d2c1a5002109b60258224834b05ec0bf8029020a1b1c0c085b70b5a358c5d083b91ab235ac43181fb081613ba028cdb7003238d2018c53900a205ec0bf8031054a041c25383b5108a1e1405cc00f002e02b65448e2e80a305ec0bf8031054a040c0108ddc8063003c3db8e5302f605fc01884a7020a00846ee8031094e02b44228d4f075a16cc2db83dd001e1edc1c98397151207bc02881d91c5d02b60bf817b001e041c600923904d900c61d685b30b6e0ed4422923922d600c405683dd030205ec56c8087174902b60568ddc806302b46ee85b3075a169405c84d9076a211491c916b0436069405685390742003c2db804b006204041ee8411163232b4009800880630e84018800884db) (ReplayFast.packedGroup 6 0x308630c8d9e98330e941d19104982f42ac28690a098272a6c27c809c85c712841714c018746144c50f4bff84520c2403541718e9a05c2421c02b10852e065c0809c97fb188433f4bf7893623225fac4a701052ad655a820297e70e8c026858297e3013420e880897cf007c57c4be5894e181a171c5c30912173c13c833f05c52f7625886a5188e35125ecc5ad06222bba5ebc5b519764b1a0d1c41d03452f2e2588b9486bf0b641af48eb8c42187c8ae425183fe01dc12886c5803623aa171c677090e0a1435182ed0d8a0b8a400c5c30b82200413b41bf837e0f1c01285d9178607da5e4c46716592f1e01080b2978b01bc5ee4bbf8692362201dc2f1007529162b983af09be29125dbc2e905de0a125d7c311030601aa40fc6e3103e1ada02ec02b05ae170c02e8d4704ed2ea61548924974b10d404e48c38552230a457c1d303aa075c10d88ae876b0e943c94043876a010a5d1cf6f009e3e425ccc6170c3245725cbc2f51a9105c630b8170879f0f3c3ea48af815622bc3754b67808e2d9a44ec2830552227400187e084870d2c121425384a6197a5c8c87509652a3e1d18a8e970b086c2084b71a53219324aac7e912a90dee1d2837a96df0a945cc4b6b8746186c33f4b67841202b2308c2312139182e3088def0c152d960ee8cc096bf379c3054b518a320272274c6ed14421b6c1b784e892170a0c5a846a78d421a9c27d8c8a85830b041628801921609ea311c3d303ba200431148bd8ace1dac01288bc96b70b346cb48438aae34b44214b598dda173c2eb82df0c2211a41ee4b5183be005c0c8429180420a4254cc383153122f62d088bc922300944884809874220221c9c04f07251ff61d087fc969f128c7124a4f8c3e293a02ac3a100a92ace1d08ab294ef005453b4a39842228e23d8c04d0f61240e1c88902887b013421e49098c4224220b4c5a102d10b862e782e089b30e8430043378b4213620a0c33702812bc612a92ee91bf0e8446f4aed8ae62bc238ac61d0e29210e01588428f3f0e840c04361803e1e7a0b0c36102c121fe177887e80ef006c03b4a218cca2882116c023045928163398a04846f160411b46f18b9e1bc2534c5cf1b1d251e1748946867f0cfc57646418cde29a22b3c4f90acd156e2ad86408b2316446dd47f987421fe23c0c3a30f011e7e3ab879e918b0824462411d874a18642018049023915f61288317046913662d782cb09b105862be81608e9313cc235809c81cf13c4073425f89820272060c25f0181155625280ec82831d242aa8140969303540984b47822604125a1c3a5044a32c259dc58506ce04bc0b74b398b120da259bc52b24a52cc666c874090ff0954954417782ee15cc43f4b2d8ab215fc04e4b278b02147c215809c80ab108c30e8055076d2c862ee84cd078d226614182090f7a006444c4ad9858e2b1c26884ed0d99261e70a82c50bbe261a527c41b149e2a1a366c2850cee07d44648ad90dbe175c3664b19805a081c4bc4b15805235e228ec51d093e121257bc50f0ebd182648084d70bb200a41668595170a042c304837115ed032e4ea893108ce032a0c2c61d0309120e2ee866f099a30ac6548b0d0a32120a586c4310856027427d8a10960b11945fc4b038cde2f7a580c2a1192109ce18c827295fb0e2410a89bc83a300ac2f081d08f0f009c3c34077828e01da57bc39d09ae17740418c410db120fe41f83c491630804393856511612bce28680e280c3082420180608f8321d43e04af1875e112421246f5a0c20774820468f8742416a2bac68f0de9151614185bf0fee1a1a2a1c5430a8a152c609454397fe150c5fe435b8aea1dc41ad86b31d624af2576c71d124d2bae01386770586261c13b4ae780921ba2572c4fb0d9a322c13b4ad98d2e13b436c4ad7801616042c280b295ab0e942df4ac5844202aa24ac4d70bba19bc24a867895870a144c3c90b0d2d1a961d085b086070a8459f869d06061a92090c5c30241242e16b81d51a8e242a1dfc147077d23fe4c388fe957b14bc5494abb8b82171c3524ab38302108c585477b8ef6215a556c42d07e912560148d2d0cfa35e43b6882b15ba0a9c24a8519039d2aae2ab809c814302841fa48058c422012553c02923b1028e23080a2954b158c2524a9f964e0a8a54cc90b06e204c254bc3a71bf12a5611782c8907f20fc1db4a8f884202aa07cc2b301f12a26026861f17911ec630f87b094f7161463a4a77808a02dc61386bc94e319d450e4a6d82a62dba534c00b14c717742668a5597be292e24392c71af216042ab8d2d0139292630e85b084770ce411d4a458fa628fe43a84b49473083466c806a946f13fc37c4a2b8bb218445f2860c944f093c1c883830b59019e1d38066944b13ec6f94a218bae360a116c22d0399287e30c860111da2ce250ec31b109b09e4426827a942319bc24484870a3212f404e4a0b8b1e1cc2051c0a3163d2136173884d0405280617382cf06fe0a8a15fc2bf062209ca4b5c01f11ca06b40d7825500d5241e4b581b68393071c0e4890693e71784662469d803e1a7212dc25b018d27ae1548b8293d31d1c47288f685570f4c15588c693cb2d0c02049e1805223f408289dd82260f92247c48f0cf90a465d08291016512be15484ae93af170c2e084d10db503f607e813893a731ac299831f01be04da4dec20103fe)))) (q (q (ReplayFast.packedGroup 6 0x29fa19cc3a1074a43e45968b80853f11945828b2d013a26dc2b28703137d0a2614484d50b123392144c05713820a245828a848513135402b89c10d362a441d283a10512440c87c872f21fe2a4c26a805713821a6c54883a10512440c399872f074a43e408089a707e216dc23e8a4d1432294c22585eb09ca0f5443784928513015c4e08101134e0a241f885b7143217ac14f802517aa133c4d8429f978a00e449f428980ae270408089a70fb22f1449f9253077200e450c4057874a015c10281ff16120a2426a86cf1636330c080839f04120a7c19c91132232417c3a691170bba235c88a872f14fe19541ac9111077217443074339899e015a14fca910c522a12144c057099e015c367820503fe0e940808f4b080a101c3468c7b09e613d426686152221015e1d083a521f212fc26a82891986081410085b70afe0e841d290f90a6211f48818101165a2f2434c84651e8e082482d829f1b0a224c39c90ff0e5e24ec02b8968853f0e841c48339053e0e5487d86fd09990a261d084d52206081408092531aee330c02c81ff0b0e16ac34c809d1e8e2a0c104905b07420e9487c839f051238dc2e190ff035214fc39789fb07ba1cf449d45ab87420e9425f90f88a7305cc3a44359952218ec52342d98e0618ec51d425b8c4e26ea0f4c4d50c7618fc4e08deb1351078e05b89348203040426781e30c6613541d281010d9e33940e081990986135c88b81e9086634ac5a581630fd907a63a683a52142075c7d682211982278c3f7824f046a4d741bf838106e20f142d58993082a02241fa8bc5127d078e31984d5074a04043678ce50382066400383a1094e14e46a68411082a10ac1dc821b049e06f41178661099e3a8c74f8fad0986135c04e911715361d341e28a5313f2286454288b71166139422a86550cb2106446783d52222026c35a86a903d20d6416c8795064601aa0e0c4d5074a133c88c4199874a133c889410189aa0e941d090f92206132c268910102021a3c0ca90c50332427401381e30406080438681bd045e07043ff90fd0e9a283412ac9f904c627b20f1c3a1074a43e431984d1220204043478195218a066484e8027195a135488181e31b8643f43a689c10412006c7a341e387420e9487c84d1220204043478195218a066484e802709aa440c12a81fb128e4aac2f4419983ae000c45382a91ac1065633b886c82030e841d290f909a244041cf81e3213a229c0cc8197032a084c008800f1e8e040401090c51f52096c15480b7123d229e1d083a521f208040ff82fb0b4a086c8e790c483c70e841d290f909a2440426a910303ce078c2f4d0fb1b8643f432f85e890db16944264855956e2b3c1fa46cf8b3a16842cf857f0b0e1b3c62147ed8fb22f246b445a5976e0c2418885a50b5518ce3198c188e930e8c1d087ec8e7b252401b8a168bd319543a68a8489ab046460c84d3899e1cf2266c4cd14f228542f589a4899b13344cc85e7134513362f685e9142506361d191072212442c601910c82331cf408c88a7031a19cc26384cd0a5e097e5d98b3916e9094e269825e831b1cf41d2818d09ae445a0c6c3a50e7a444c08c86ab10da06346578d2b0bb244446918655175a29e20c6c3a51f5a21b4355818d074a1cf488988a7023200a426a84c30da602747a5874910aa2f5485091111a46088432a89db04a629e23a4c73d02321d241eb8d23016e24da436c3a5031a046488a88a70e7a1b8c88885d909aa130c4368caa831b1cf44538587085606324b1c2212141229e39e83a50232169c28f8c71114e171c339866d0cea444c7d69117219232049298565082a226485082210552476c2cc82fb1541226628f92530b4e32043698f4b222a00a42088ccd045e08a44588c3105f601ac44c82b90c06417a453c73d0a3e229c391872909ae2ce2453c51f0aca0fda444cb4501d91d661d283a121f11cf61d283a121f20e8c1d086bf8d8e43da08cc73d02321afa39ecabd074a0e8487c81198232135c2c48b308417006c702411984160464319c4cf0d7d082e55e8119874a0e8487c84c309aa18cc33383a3073e0e9488291130da6322c39587251e96444459385350a3e1cfc105809d19020e948098655074644141cf83fb0eb211948508a07150a29044b18c8d0c8e046482f89d9131a31d405291d88c67199c1d28c8507f6306436991131e9618cc85087590e461cf43cd4633874a0e7c64591110caa323482f88890bba445c453863303ae1a72453c2fb074a081418d81ff1b7e4322319c3a50b7618cc4539173063630b48644c8d800616ec10481db0fc5322e2ec8aa2990b3064640c3f5164e0fda63fc3f507ee10ac5a84c7d970a428263cc4cd167131de1d082fb060221348624931874a0e8c88287d9019224c2638cd2b0ab21f620c6c4c301390316339809d031a0312636cadd099e171c96648638c36218a635c79f0846333a4c8cab918362642421c5e1090e210c5ef46af8bb235e435783cc98cf14c43ef4c658a42494a3bbc6f50eee077c85146c98d9232d2629d25316a314945a84c4d965a494a621c09d082615fc1f94c41802a005c791477783b21bd2357c3d90139091602280b704890bb635782ed146e0f32278c7770ee61dd46ca433589e20cd261ac6670e7e1a8202ec677074e01742e6487d896221f2618cac10a3e0c344584c278c36) (q (ReplayFast.packedGroup 6 0x11142328467080a094c7a380b7124624a40e084df05b20f5206bc07100ae01bc5f592530a4a2c6c06b85af08c611942338405078e0f2459085d9004a06fc5e186fb099a446c7d78f4d016e0a2206bc06f00ae01c406b82a7004a171c2ec83c924de121a06bc06f00ae01c49298b5101ae0f1c2e38a7481af01c402b86c100de494c292873118ea2d4426d8beb0ab2086c1e8856701ae13fc280894f11921974170817905f608041e0824d0d3611e43bb81f3046a13c448a89a312a226744cf899b12de250c1a684590a9e02240bb42e1a19a42542f990ca82f30b846b891db1f1e428c32a817885c335cc85242dd905e216a16cc573147e211a0f1ca610c76296a037c07100ae0e841d290f90d8201bc10d81e307a2444c85085f322221764966406f80e2494c03783a500e2078c23183a121f2444c02b86c121420b647d68221139a246c04489750b0a035c4d8865d0caa276216cc025015d01be16c806f03fd0b660f1846300e2318a0f1c3a5074243e4889807100ae1b0485083c9004a3eb411082d9074a0e8487c807100ae0f240128fad078e17644d8911308ca119c2028f4b0caa078a16cc3a522260e8487c86c121420f1c1e485d91362197432a81dd13b2268c0dfc24f037d0a7e01483c8851324a449a863b127d05e6520898d011224d2070c77104a603844958929126a244c2a684dd089618ec29c40e18ee20e941d0817901c2290451884590a9a137445d40e182f202244c1898d0a9a13740704253925a28d4044898481c31dc422580e083d32844386411b868a1b72070c5790c761d22038c1e90b1e16342b5807107e2015c1d090fd07420e9487c8b0322020384615874d220503861d083a521f212145398a61132603844b681330236403a070c3a50742038406a89ed12960b74271883d0f8212d20f4c07107420e9487c83f108b6015c6158b0317be121488191010cd2157c87f848b013a1cbc27d8a5f15161ac435689f70d922a42038c3f111ba01c20ccc5dd0cde2c3465440c98e9a066453086b113f101c60388431074a0fc41fd825322262e1406481e9136103261d2843100ae094c2198fad170a00ac03886ff07e2116c35784070aca03247a5425380e21bfc2198431074a0fc422d82530d2602748898fad21423d2c2b282210193032405b8931123624ec58d8703127d094e038843308620e941f8805722263eb48508221074a444c22d83fb03d244441ec82530cc22c241f0891b138e00e44cb4253874a44441ec911309b6169c37f83a10de24454245872f14de277c52f8a1714fe2c6c2b6845515220f543a68b91108d07a637f84150b761794683865519d622b453289d9114a2c6c31787031509070649a89230bce24da0ccca8d14ba1acc4fa416f951a276c31e8a7880e30fc446e8070810744947db821b044210448554071810610cc1d2911322323eb40b78071044231f2038c5a700e21d2c21983a51f5a444c20a8057000e16ec32888b70832026c0a98029168d01c61f88071063e0662038c3f103320cf4038838e83331c9c1a58cca82df020c0b7819909f607020b7c3a52232268402b83f1010605bc21989cb11fa00a40e2c5010209070602b83f1010605bc0cc84ff0a062cd41e6419984a6015c1f8816f074a446494f81c1222e06640f481c4833306644a6425380ae0fc404185a702de0e9488c843102a623f422e929f0382445c0cc81c592ba25b43568964838329cc52b83a514d64a7c3569116833310cc1d28fad2226020c26d841500ae001c0cc90a108fe2e141ec81c5136106662a483a51d463a7c1d180070b76088404d8419116e1944326856f0a2a20b432b87d282df10cc1d28fad2232444c21884150b8e17842ee90a1222e08840e0872b03320a7c144825311f605ba129c221000e094c4c989850d662142144c2fb074a444c7d690a104422574144896c853f0bec1d291131f5a42841108a5714e60a2635991db06364322129c3a5223207a608d8bb5202506661d2836506ce0d8c0cc41c1874a16443a08ccd06de06664ba89d512a6145c4e1408388620e941f8845b00ae02742b2855f090a446404185c70bba359a041c3a500ae0fc4218845b013a157c24284331f5a44642b281990e9610cc1d28fad222610c422d841500ae23f401481c1222e385c41090a10b320a9404181090bfa27720e0c6ab166106661d291130e461c9c33a866d0cce0bec86491171132428411091ce80af0b640e082d9074a07a419c843107e206641dc828900ae1d3426791170982094c14f856506b21c0c3978a65222a1954170911086b326fc53f8a6f0c7a1c444ef81fb14110ce60f483a505b20d6419c911286b30b6414483590e9a07021acc1e905b213541d28339222e094c6328b4a867312ec62641e985b20a2402b84d5088a116c231846503d21a6c19c81c083d304041d183a1132a26ec4d989ab03d215e4212433988ca116c144874b00ae0ce41ca81e906b218ec31e870513fa07ec4e64425884a21643a2439583320b6219cc46508b60b64144805714fe26ec5208705140e07ec4ec864703310b6614487710e96015c26a83a507423a4488190f921fa1d343a99101099219bc25e829f0672111422d846303d21a6c1ac872f0e660b6487f847d1bbe43ec32a8a1314a2139494a41e9937607a44d942d98e060b64532435986b2) (ReplayFast.packedGroup 6 0x74484f82211f5600940b783a301ae086c1d090f700a6074484f82211f56009409e8591016610dc0ab413d8746443406b821b074243dc02981d1213e08847d58025074a44141cf813d02f2431c0fa88c9163200442ab910f15ae14f43a686af1c7e0c644d39107196e076c82e4179827a0e8c1d090f7074a441441583a3221a086c1d090f700a6074484f82a9220e080c17d9224827b0e8c88683a121ee0e9488280d70436014c0e8909f04423eac01281210b76171c33986770cd20f340ff910f218e442c102874d055222744fc905d05da08345158e010319014e1d183a5220a035c10d8053213e08847d581790cde19dc886813d218d05e61d183a121ee009484f83a5220a0e7c0bc910d027a431c0fa88c9176e2c64008855715ae1abc29e8e3f15e224120bcc02502df1904008413d83ae30b4154813c82af0da4101413d956a1fc2029c3a3074a44141d090f708fe046c863884301ae09741d183a121ee086c93382a5005617845cd81d7074a4414001866f0ce619a48868bd7221628dc0b786e3220e079c029905c823719dc42140d78746035c88440e192ce1e2a06bc21b006e0e941d090fd222601c429785311a56024c2158b510976080c6128b3b01ae2fdc86640d7874a444c1d090fd04c2032e19083632459024e01b83f4811713e427988c8811300dc1c34071806e0fda037c72f21d5015e1548706806f00dc1d1807108b60e94882806f00ae102c1d090f700520e7c5c74071811201c41d1803700de0e8487b83a5220a00a43b68105079217644ee408980de00dc1d183a5220a0e8487b80290eda31b41e485c70b0a159c2434071874600dc03783a121ee118c14f406f806e18ca036c5c71576046c34f406980420e6a02bc5590abe121201bc05700e201bc03481f5119201b401b8c6108ce126c5a84087804a0f22036c06f00ae01a40fa85251192159c33b803700e20e840368fa9078e2c842ec8ae5040616940ff8faf160a1332036c08900d2015c038806f0e6234dc0fa85251192159c33b83a50742022c51a8981141e15dc0b9835d010e137c4948467178a2d444d982d109f608e44a28a430eea0b9425a887b07620c8c199806d12b5022e044806900ae01c403787311a6e07d429288c90ace022c0498467130a25ec5a884fb131e032c1f0898c8197112426f83a3074218fc2f38aed05ba0f52044c06900ae01c403787311a6e07d429288c90ace00dc5f583a5074227344e88975138e15dc26f84490196022448d846716a213ec4ed84b510f21aa41ea85e707c22762065c3a11f523edc5908fb10dca3ed4052c74d13c501a601b807100ae01bc5f58731074201a40528203184a07fc1908bc519b20d8c06589cd13a2278c4ba89c312361acc0448fb5073a3ea2065c05700e200dc03480a500de1cc45f58203184a0c841b181ff178a0e8406589291302021c9158fa8819701c40378beb0e6200dc03480a5040630941908cd903fe2f140458b0501963ec2045c0930116244a065c6470c7e2a12052c069006e01c41018b3b24a501a601b8071178e00dc038806f17d61cc40b588e2806f0e7c01b80a508ce314404f80690021029601b83a101ae01c402b806f17d6440c39880a5019619dc0fa85050a4a038442682fb054a086c1d085bb0462150487e909d056e45ac88087ef0e9a343c38d40e18742440c34b82850a8243f458d82f30d9a032488040cb8742440c80790c5060204f41528256814b029401b808100e2015c0378beb0742035c8818731201e0e8c1cf80e1218a032c18089fd13fe15cc226842710b620cc09e8611074a0e8415484b8827b086c1d091db0c21038646480d92319032e1d090c5046207ec84e8cbf0552440433c802101b232b2052c03700e201bc5f583a101ae440c398900f0196029407090c524a608c40fd852521fa2c6c84e8289197e0aa423282a52202124462940e180de035c02b80710e620e848078beb2206032c052867703ea0b445a88465067e07ec49a893b0c52245a065c3a112420c0486280bd8cee2132052c03700e2015c496890d07d2029427189290ae601bc5f58731074a0e8425a810910f61c4c3e4875d123900de038805700de2fac1d080d722061cc4807821b02ee00dc231876b07ba23249298501218a29ec18080bd1ae2476c48f8105038e427205ec05700e205dc06b83a11f5201bc39880370ed6494c53d900f17d6440c46490c50602141423183dd0a02167c10d80070b7635c49758c15101e43f458d8b0902ae02246878185149a038438c403780e201bc01b852524a500de0bb807100de1cc463a80370d32032a01bc0bd00e201bc3988c7502ee035c1d08fa90a0604f40bc8037141e02244bd4179928202244a2417788ce2c7a05ec07100de1cc463a80d707423ea40bb8b1f00ae01c403780d707423ea43988c7502ee314c26d8beb2206403c0038253027a02f40bc897b131e00dc4a084fd1192494c86285050602305415286b103d21b648804179874a0e840ab8089096a283c52188790d520f542f285e71146290209ec0d7074201c402b8fa904a601bc5f591031d2a3a441d28923125211245228733198624ea065c05700e2035c1d08fa904a601bc5f591030e62403c74a8e9104360e947a380b7124624a42248a450a1204f4065890f1b0a11e462b41778742035c02b8071074a))) (q (ReplayFast.packedGroup 6 0xf1497588151171022e1d18037074243dc02b84d302421e2a044c02d074600dc00390c71b82000a02ec003040a0e8c01b83a121ee00ac84f802d197d001e1d18037074243dc01483a3006e0e8487b805701964b1c1e68d79119207d4045808880070e8c01b83a121ee015c085909f0056178400186770236261c02e84d5020244342da82b3057a443c0e88bff221209e43a681c91381000e1d18037074243dc02b90c7099e0e8c01b800720ba0e8487b810b213e1784015805700061b046bc86072216353444f82a51a7e48b2003c3a3006e042c84f83a121ee178402b8053000e133c4b392cd0f16029420a910f221a35346ab8fab1e9202dc04c8419116e0f14884410b874600dc1d090f70052042c82e839f23b1042e029802d0fd645aa065c0370c6500b61d18037074243dc02b84cf054a0e8c01b83a121ee015c052910d0552431c9168677119200b40fa93470b163222052c057074600dc1d0849521ed02262c08aaa80db1b5464d86de80af306401bc03700da1d6201bc0371a56015a038c0a307e9015e03883a500da00dc8898e9f1d463eb488c83f507ee105421584310a0a339402b90a10bc2104404482a5037a029486480cb019a445a065c053006e001c3a683c5030a28b44d388b7117222cc17f82fd0832205446788ed0132026c8b386bb0d6e1c54123845305b615dc270855107f10296114822f074a01b48898037058a0acc88b8bff00d61d34100834902f228b2044c06d074a015c85085e100e2446401b83f508623394014911303a604041e680892192200412485f7222e19ac2dc80c8811301b41d28057214201c488c803707ea10c4672802907ee141420a91130bc2074c0808053073e0e944108109222e1d340c289fb04a9015e03683a500e2446401b83f500520fdc28284152226014c04490c900ae0bec59d818523b6445c152809280af01b41d28089219206c40388fad2226080c100824d046a334405283a52232015c88b40a5840606c4100824d046a33441b880290127135c0854089836201b41d28071223200dc1fa843119ca00a41fb8505082a444c0298cad05a6445c04483c5030a22b417d91d10402093411a82bf040a0e94001819f04fa064c82f4089874a44648898053222e1b940524071806e0fd4014842b0862046401b8ac10d5e1974640807119ee0224208847f18ea0712044c06d074a29c486489b109b600dc1fb86ff00a6428404489c9139e080c4ec854b05f61c7c59d845123b6278c4ba82a90ea9022601b8cf718ea02242808503022a133412781f68113046408382a519a22aa465f4071806e33dc08c806d07ea0fdc54d842b08622c9c60984fb00e231d401486af0cba26c42668d3d066901c60368119006e0fd454d842b0862014c60989c707ee2c9c27d89db00520e9435781cf2222014c2f385ed13b2151c4cb406d806e01b46958387006e0fdc044809300e201b401b852507ea31fc09e84990ab60802049c071006e01b41fb8c7f040612642ad4089806e01b456580530382022438589c507ee309459d80ca8113014c0e0806d074a00dc565807113be024c2158431099e27444e485510ee607d469b851916a225d40cc8c1309b613ec0b985770dca271c4ed808913c50706036809306a2020c218813d806e01b45658c75049a10ac0388c7f027a304c23f823519a20cd2038c03707ea00dc038852500da10ac5a88acb1a56070425d883b11f9070625d83bd037f14040c6c2710209055e3378a110a4a1222044c6ad089e12da036c03707ee0fd40c6806d04020cfc041406d806e2b2c1d083f507ee055c8078089220619a4282841500a6000c102806d0b9e174c63b90fb0d1e30bc84e8397037d01b61d0803707ea0fdc0ab8acb201e02248818669031a1494282841500a63394036847d18ee43f40c29101144243ec32a89d903f6281a036c1570cd2190c01b83f70a3202240368487006e2b2c1d083f507ee403c04491030cd2141420a80530d8631dc0dfd101030a43f20c6c45f06a22fe40ff4157806e0fd40c6835102ae07fa0c6c0890c72055c0df4083806e020c0c686290c5a288a0c6c037031906fe01b83a1220643fc3978083031b28a43158a7e82df0c041344157811218e401b8acb00a60e84881900f21fe1cbc4ef81fb141231dc18086772189035e2168ba4810700dc4df825b135d014e029821b006e001c1d283a10b760fd41fb820303fe141417d84ed01061aac0ab8e911d2a43e40448acb2206403c0b78aad16a2136c25e818d17f2035c5308a2d0e36264c54288ef0aee11443e684b3024a21d42a987d281af035c0ab83a100a60e9487c808922061d4c31e803707ea0fdc041816f031a2ab45a884bd09b602043558a5b131a12cc43d81618f4205820c6cad911d105be0ab83a10106035c10d8fa90442165484e4157810600dc02983f501ae086c1d284111a56120c0df408380a6035c10d8037074a055c2088d2b02de06343a68083070e06fe4b18fac831b00dc02983f50856086c1fb820309da07fc516833f02f32fe45488627150905be7da82212151055e029821b01ae00dc1fb820309da0bec28283f5082a0e941d085bb21f2440404491030e9a1c6c47392990c9200dc516833f0c4e2a4209ec4bb18fd014e1d183a5074243dc88284cf07460e9488283a121ee035c10d839f00a6) (q (ReplayFast.packedGroup 6 0x2872169cfe11fe63fac7f38fef05a612c45438841238247dc4678a1d1fc60aa443b91d682db02942ed8ff702da13848088db10511138e2e382c0878b08841e2416d89c202942ec85d70bb6171c8088fe11fea3fcc7f38fef08360fe40789241043608845438f6d094e008440b848717be02cc0b68c8889c302942ed8ff7014a13842eb901a896f2a4c25b860689c340447f284df0c362c6411c900c89bf187c14444db80923c7226ac4b1084d134e20d83390e1e49045e744cd8c0a1c3a264c04d08ed12fe25f8f7285a70b4c7f944bf9ef23ddc6ec8f748973188425c42d39fea3f9c1698fea897b186c199918107a6201a25dc9ef073912e602682e0896f129c2828a4e896b12c401a44b3891611ea226cb3d0d49074600982dc814b113405281d109664074410900f20220b3451990171ee2106c026880489673f940e8844d20222e4c7b8804d004e0b342ca810905ae08bc5cb901700d6187c4398f1d00320b72228c4511fc9127601381ce891747dc1a541d1889a02940e8901b2022186c19c924110fa3dc41cdca3304621cec577894703fd0a7e026886283a33f9480780a508e21134808901b03a2016c80e8621053e0004026839b1ee1071e22e81c700690e6e118873b202e075c245429f8c420a7a0e8cd4d1ee201340e890090c36127480a839b26ba405c6a68f7108422e14683449d80560e9c551901909270a0c00b836716250a7e4028339082a311c14f86c08917056c1a282fb23a23682171c50d0ebd0296052901283370a0c17140a5814a066c2264477883a015438784a70a0a2c0a221c57116fa1172213c477150d02960529012840f013416e41d180560e9c33a820703a10296052901a85c70d2c1a691c10fd22c1a052c2e3075602942269011203a109c221900e884f4054808861b203a0ccc465844d0056405c213874d054a112c35d8be520310b8e052844d20221e2c5bc85d501c23dc4807832901c50a5e14b82e2814b404c052848b089a40441d5900f203a110e80b8621004e1a948d3841b049f00c412740a5a026406c226848b1fca40740529019002e124c8048283202e0724221839489274074015811b1586129c15283b9202d029633480a489232254199448b9fca122c2269011201e186c3528a9d1ee201341b3448b8396404a244c41b100911362268ff6890700641e6447d921611e63f4834c88ef460419944658442016222fc2a5033d11761f791c506b1116e1918c0a88b32f94543445586461fca229c4a10cf1114600c824e889f0ccc6eb8344889b0b147f24003800623fa021c003008505c600181708897000c40f444980062b12213c003115d10960018b6680a3000c02843cf80060f3a207c0030a89102e0018b7a87f3000c5244181800606021f8c003143d0fa60018a7687c3000c46843d9800620921eac00308ed05f6001817c815b000c0564005800600121e6c0030f710f1e00188d4877b000c3c843b980061fea1d8c0031a050e960018bba8747000c65043a180061e4a1cfc00317710e76001878c8737000c674439780061e72087c003021d0e56001874e8157000c055438780061dfa1bcc0030ded0dbe00186ea81e3000c078436980063272046c0030119056e001815a86cf000c3bc436580061af21aec0030d210d66001868a86a3000c344434d800619fa1a5c0030c010d1600185be867b000c2de4339800616c2199c0030b450c8e00185828013000c00442ff80061272179c00310d10bb6001934885cb000c8e142e1802e0b76001876882f313440bc42dba53236d216ccfe3056f0aa415b42d39bb23fba11fc003047d0b1612390108583000c33f87e903b2005c0f18cf103210ade0ee819e85670f3414fc4a7193d095e819800317fa48e412b428980062b7a138c0030f8d0976267811884b70e9c97e42078636081c13c42578fd2258212ac61b0471094e001828305521f82127cb8f1e390926154828303b62c72123c0030c362b7a11cc1d903d30aa40cf41e383b2067a0e8c80124c104260818ca3021103362ef80cc839f19c416041c9800607444f9821b054a03c43fd81c7882a2d820e2c293057e25aa05cc003017223120e0c3a723b106f61d38aa6833f000c207419b8bbe19bc1d583970b99066633785d106f1061600f8786801f007c007417995b207d20b9c5db15d504fe00187e0827b173c3348afe801f0a4c0074121800604fc8c941198cd200a452587d0822b19dc085c4cf00522952080c6771055019e2e88066819700a4064c3ab23b102962e7806681172a1c20d9334811322fc01a4083899e121202ec50b00ba452c20e913880bb108c210912c80b3000c6aa4057982e427a029cb0b0d4900de337848900b22c0a016c3d31ada066a003c0030d061802001c3a3006e0e8487b805700a616ec00385c70bc21774884909f221a00b48b587ef26ba0174326864b0e9a443c269848700ae00dc1d183a121ee177488691090e9a443c269841500ba17640018839053d000e02b8037074644343a6910f09a61d2c00182050106078c2ba86ad14f1017601b83a3074243dc2ec91070caa4422003c3a3006e0e8487b8057099e0e8c01b8007218e0174045910f0112427c1d090f700ae1b0423f8843082a19bc334910d014a0a944f99267221216e46a180c8814b000c10283a3006e014c100910905f6) (ReplayFast.packedGroup 6 0x13fe30d87f8898f0a9415d82cb197e083c035443d887a2e7c8a542db8bae1e2445b804b06ca108c11084c70ae230f415284a70ca6193c36f42d98846088416d42d380ea14f46d982d91f760b4c27f8fd085a70e9c6d98c8b14e23f541698fa285b301d429e8545058a076416c91548a8b36cc538854517e625da2a2d12b21c20e9c64584bb228d14f603a85451f56013c29e4577809e0b7226fcf9d05a63eca22ac45513d50c6e33a831b09be09e22b3c4030acd15d61d38c8a8adf187c16e44658c3e11922b3c61b0f0101d6363807481734204841809387a6159a03ac09300ea417a056c015016e0f4c0ee8d2106b902a600a84be80eb02a403a86c7015a024c80940758a6a33dc5de807506a902a63638093015a02a40d8856f202502a61aa80ad012602a43638f1f1eea006402283a90976117c27f902f206215ec81540a9815a024c53886c72015024e05c809319ee2ef429a857500eb0c7c55c8267015201d409a4575836215be67b84070a6a0c7c55c847516d208d22b5ccf7134201d4133456783ba0dba049c56701263f922b3c093084a405a05cc355012602e47f245658aa21e7a05cc35501263c7404980b9202d0d5629a831f1572099c09c8bbf02ca23e2049c3550496024a1ccc2a9078d0d561aa801316fe024a1aac0ad06aa011c7914355815a15920f1c399020d024e04981e3015a3df459980ad20ce418c336844920c2175c1aa45658742418a1dec80900720262049c0ad01263df482d86d320c60ef4009838e877b06c416c8ab10de9024e0f180ad20b63c8c62080ad1efa418c08b83bd054a0aa483380290cda177404945618bba385a2adc04700963c122a9c6a50aa3311c92084b1131115362ec8cae83c702b45389050815b02b41d4801b231a005c0f1435588460884559861706d2129c1e3935d16dd078e0f1835508e70a2430b8fb086ab1e244bb4275891a11cc44440ad815a311414440ad84ea1b1c023801909fe44440238019015a153422f86c706aa445a2a6c6c7219102b600c867506362dcc927820504360c8c3f980ac8a93054c0834275808e006429e40ada2d60a9413a827d0159151e104839c8a830c8c4bb44bb8646204c14184bb0f790d561d4857b0d8e0d5488a453986461f9a224c4230891145639084df84fa08fa0f1c1e30a2a0ea497e444f8afa07fa0f1c51503c606c42278caf004a34ac21987d90bb214143bb84df08c6119c1e480af0436129c3cb44df98e2104c695444f889e14546408c4107f606c453881e30752150464585390eee3ebc78584df1f6115062a081d905b202e4785444f8a2a078c00b8ab10a7214f40238d91089e3c422a2c04b0a7b08944bb45398a8a006429e8f4f03b614e22a2c04b058a08940c0911a8a833d3c866835522410b6602582d884f70bec13d453d80323d3229cc61708c914be30b834c8a2f202c0c94515884a43f205cc617017113962eb913c889f185c22740518c2e014225fc04b08bd092e1d4892e83c7092c36384bf14e2078a271c431166d137e00c82090caa185c3f141e38bba432488b82a9186e078a263c04b024112fe36390f888bf0c8c5d4443d80960cc2125c24b084b185c14443558506109212fca05185619cc2978355098e097a198c01703b20b6622a8cc081273504049424b8752092c55186c7226a32bc8ab8fd3009629c487782d3850608fa12fc25f0ac21ca463c87228497092c1698caf0d8e3f4c00b82c485a71b1c89a42c5809613fa125c6c722a9091e7f7823380a605b40529011048e08cc271824b1bb21392125c50b207108ce8088053049e05b4052823305a61aac16290270496178c0ad87bf05f62bbc25f42c5814a0b14119d01109be08ca13dc1db0b8e117c13d4257844210f2119d0110c3e093c029816d014a171c7f6823308a20b647fa8fed0c3e1d3412b82fb02b5095e13d8331054a112c7f84247a022093c0b68257048d14266fb871684af142c8154247849e3fac05282472022014c12b44e189c240ea169c2d3204a178480244519fce17747f942479ffa178480f4053849e0294808805308a2091c816861b0666460428190010bbe40ec25891f08a0740042f0902289ff0c8c5cf4247a022014c1238fee88a305b481a4053a0221144029850b201d13967fb85df2035014e27184512022187c127816d014a40ac8108fff0836177c81b84b100a5138e2718fe488a30294162845109c7137c8084451814a17842ee90110c3e11440b68fed1fc23f8c15b8ff289c3177c800445189c20292127c0a509c6177c7fb824f202202942718db10bba13d42e48fe5066645cc27281db204633047b9850900421142271c4e309ea404480784e58a16405a271c4e3058a0292271c24f09ea3f9427190111b62406c0ed833322e630b427f44e39fca0294808861b09c5093e05284d309ca4044052816d09a6140c16285e3049e405a285c3d31369093e3c791a708361724013824e8a070b1480744d389ea40440528fe50a061774285900f0002405c30f84d28a17405c284c9550fa9140e8088fe5163213fc26f8255207513fe26f900c89eb05b480a44f3809a134a278c623066513962ef8ff685a7177c2ee8ff8858b17847fb416d814a40442ed85d70bb205b4162900520023fe47fe861f09a90b1605285d702da40442e385db0bb20b1416944e18b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x36606c8486887f0884007843f0c3a0f6402c82a903b636f4041443f801e443a041c4cf074e2c543b6843f1266020a085c887046e042a240c5050602056a11bc6c70016133c0df85c718ce1f7c2438525031a13f463f8b51046e118c1e444318bc206fa12ec41104ba13ba0dfc00b099e2c5441a876d086216f429881bf16a1042e007810b213d097610d841501e107262678887001619cc6148b4d090e149c06cc0d90319042e443800b001e0e9c1d685e1039225fc0858b150eda120421f80838106163c5c641c9801e178444380130bd618740e4834503ae47440c8828304ba442a2f5c00f0bd6443a240c5e109021b046bc89328c672d5c1a6462d8a622a4a12fca050942097a315cf91084a3e02314c29312f1168e6bc85a28c4f410400c8f308c47005478e4615855218460cf8bef027d10f600a8f30801f0e9c21e800e8c1f005c82845f7802e41022bbc0151e15125600b8f7c8493005479e4145802a3d5209ac0151ea50386109844f0ecd037e18082e481b72ddc127400f892a003c06f80e1036204d42678c29005219cc56e8527031a121c4b381cb01b504d609a83e70fa21414334882b053e09247d88fb71f6a3ebc3a68171028a0f8209ac29f0492037c0d883e71f623edc7da8f9d1f661d34154839f08963dc409a8fae81b7007c08880db051706b414581ae801f03844b3800e89a7174488f423984261cd2090c29916c5038606f8239084a03847c3861f07ce03f42bb84d281c308e458c823902421774070412181be08e4212905120ce037c1548239084a01340909062847308e433b83e710ba19dc267802915ba2324129c5b5191109261f3860e847317b411c8f9d0c2a08e611c85dd0bb2037c12482530c22188c7c58f871f123e3423282a90bed188e91c87e901be076c0c88283185a3f7a129cfdb1f0a3f644758252849317743118249040e119630f86212121092602681db08ca0b7431091610492457a311c5d911d6081a30acdc7040d18463ea834d0c423f72307c62111c108e611c866f021508e606f83e7053e23cc7da8f7d04723e72300c22101e10a3e3ab806b051e0c2434245fd8cee2172001c283000517ae2f080e08b4b144c380830110a64704476888c81bf17ac06f85a48bef1d3422545a587ce17842d2876c8bd717ac14f886307ce03f45d145ed899e181a2f5c21d040e3e3a26fc6b109be1a1a2f2d0ab07f2429206fc1bd0bca072c06f44e98bae13a22f4cb1513c116c633285b0815b011405645e786122eba2e6c381153116fe17a880c8b7b237463645bb8bb22fa22dcc22f17fd13e627c88bc8b6f0e2c48145b58afe212a14bc66f14c5073e2ef81ce82ff0a5c0bf449d8bbe12720c1c671030510960c484248b6317446bd43038ba60c0a27ac28306530d1446c8270823f147404e411986521172082cbf307f1040602684ba81bf040406f85d907ce133c014810b259a2c5408c866f082a04d4499843f09ea020c2c7922d020a04441528a0101aa0b3c1b1811f212a16c48278283218516ae25d90a6843b188430f90c081bf17641f380df09ea133c9668415043a16ac91682a50b623eda2d5c4cf259a105408c802b07ce087491682a50b5641a43808857072e41422d5c04f0b5616c63808853234e47046c983f921990c8e19183f88b574344249912681bf0f9c01583ab0022176426792cd162a10fc49981670266037c04141018202428c2f08aea82030f9c08045a5899e2c5401485a3887e167c33e4135905619bc26785d9162a1db40148933087e020c0b3922d020a0bac06a82cf06c604d22ccc5130e1d16362d08b288b17013c287845c8b13012416e45458c2e44ba25bc5910e49109625b842485bf151470082de8b0f463406f92d8884f187c2134425802e10922a0c3ab2319109603a8053084a013c2a04585840a145a212c4252211145e14185168b0701340228f488af30c7c55c803b04cd122e245803a87870444035403b80360f0c588853d0a0a0dc4903803b091a2d7229ecbab17c20f0a0a0c1531c19018e1ae87ab001222ac30d8403041218d41ce806305060502299c50508b9145618f8ab91c3a099a272c31f1572099c387824d0a0a384a26fc7f7068903f61d585331852274c18f80fd0021076603a81d900a612de55c826704360814517443b8a1e0ec6027838d88360e3218dc04f0add0b4e20d843a858b108430f92e283b30b140ec82d30762013c18d833109bd0c6e027831a8763076403a8faa866312dc7d842c583b20b4c03a82c50ce60eac08b802915ba133c293848723220632162cfb9009e08fe00b886283b3005c16981d9009601d42bc853c83b30b1402582d3047e0764025886283b30d948b981d9185a0cc403a83b122a108fe162804b05a619cc03a882b06ca45cc0ec8c2d06620eac2728aa3047e0a0c87f42c585a601d4162804b06ca45cc0ec81b9054a14548638579883a186c22142c585a601d42c1857900960cc416290f08b0719cc2bc882b218915e6025823f04fa25e21d8c495076114f6198910889ff48e440a88c2876344bc1d8912c85a7005c169443d80264be216dcc9700d50b4e03a82d30a7a36cc16d876f16d63f1216dc2d300ea14f416d8db309fd0b6e6d982db064610f216dcdb314e243841a88365238245cc46191490cda12ec8a385cf05b645122a2c5d71aa5) (q (ReplayFast.packedGroup 6 0xfec1a69239011a081418e81fe82e30d3491c8b651ef9024e820800f012605c48378075211a421c5648d65211606ec42e82050962086c335883f211210541fa83fb021d060e628806882e306ec10d82f88127414c82b809320b1003e82e800f20b502e618481830bce17fc167400fa08202e4820800f20a1030600a82dc801f09bc831906100ea41a4175807507be05e400783d30caa419c3a681711a62086c0608ceb015d0bae010826f80ea07cc1ef826f001e0bac843908d1f0a422c18dc4230c010bae1e981dd17f60bac278908e85d711247c6874d1f150b3e10781fe854f319c27b8642852f2e3c798416d8bba240426b82cd091d033e01480cf084a05b48948621002e0e9c16e8049052d09565c78f5483932e3c785416d84aa033e014820704c217dc06785d90016000c15390ab182e188415b8f8f0c4217641f3837b067205b462381c9193d0ade026808981121172153c5f7001615d485382830c3617641f3837b069a05b43f482539aa2099a103c61b019e002c00b85d90056066c10383e706f60ce40b68bf300560e9c5c782a704a61cea153cfb71e1614342184207953a15d41038fb2852f2e3c7a940cf819e17dc852823f847e1e3c0128bf31f1d08fe3bb90a50faa1fa446d88971e61033e5718c411a9a002c30d802b0bc20f9c1d6837b06720d340e58c4717e61fa47d788c7021608142538267193e3eda005c00320be000c067842500160a22067c003074e08fc026804917a2033c5c78f36819f000c1d38d4d171e033a0a0c04907d2050422e429182c604c2129c23102c60a4211bc35d0f5601820fac2332019076602680491e11074665c925b0589072e05282330a050726253825e838308cc81641858806242208fc5ff0405046e119901681bf0c7c55c82671b12306c39f84b6818b031407540638092018a06dcf7d20c22a3c83140cf809a012478740cb8c3243aa002c00517de0f52062caa501c902ce54a806a8107205462f400b8c42187c8ac40038016009426780831192000c2198d2b09f20f22001c4cf010623240058025074e046c04184cf119207d4001800b004a094a041c4cf001600940418433054e34ac1e485c709f2121a041c0b30196020c80840b3899e002c41b80b30bc21b0423f8b15086e140408f4083801600940e080cb218e002c01282970196020c001910f221a442430e80de8107032c04180c5212d020e2f680cb0006031485b8237208a020c85940cb8006002c01284cf07ce032c0fa88c904a6133c06588c9001600941d3811a8197036c0d880cb0167002c0128297099e0e9c0b1918d106e4c7417582cf07060dac1b180b317421ed421780ce8197032c1f3824f0006002c01283a7030a013c0e88010830b188430f91248237058c5c640db87ce133c06d8677023607d4464882b0016133c0128297000608dc2f690ab214a42a485385b521461d3422581d91911036e06d83e70006002c0128297099e061411b90ab214a42a484a85ed214e072485185d915622c543b68911082a14745bb8ff683931d3419e844b1a1e0a9498e8ff7060207220c2c1850395097e41b931d05d6334416740db8016133c1f38003018a08dc012829721564294854909504be428c2ec8ab10eda1b9c20a851d01b5097e820847d0c0e429a0ecc2a52639072e267800b004a1784360847f0cfa10dc2d38d2d0a0220dc42f40c59a9a002a001c00b004a0a5c26783a70ce6072c12f8c291086000c8088011002629c4886909f220e431c212905d13e23d2402384548007002c01283a723b20e9c0058025099e0a5c0e586731086121c2468a71018a000c2128011002630a412f824f0636418a001d095214a42a485390a30c3e000c0ec40c5874e002c0128a71099e19cc2438b4d0a3614144218c2903960a5c4b38499018a1b9c1e483d108d602bc10d843f084a11444f88481022a186c15b4481a23e17cc89142b7856e25c47a642b7856e17cc86644518eee41841b79062887f42948518ff70c3e013c1b786e903ae1ddc8c58c048863100c5734115809e136a07cc0f9022905360a6813687b3012443142f983ba016215ec01d24290a3e2328dce84f73c8c024905c846f0874858861d216d076e30c8de283b3476482041c98e9a2b820dfc0150799045615e828e801706f4005410b805617842d186c081b30d9c1fc4083860209c2007cdc305f21b92005c00b0cee003c42e8082801f003c82e800f2212002c33b8add0a0a133c08d882b022a09bc00780d91f9a18ac7c88fcf1f8e056c30e827a81b3002c33b885d001634dc91682a5099e046c007909f084a0f64887400b801e221c085800b046e3e82005c10b110e003c005823721c9002e005888701b2319c0df40d98016020e44381bf0b8e0362005c10b110e002c0079055010617642f090e30392425c0ed90eb0442187402c40d98fbe149400580d88217221c005810b03b210c42e38c670fbe149406cc4cf01b110c6443810b037e076600791088217042c4438237001e3eaa085c8870216076421886c70c82004c1d6843f212618740df834d18ce0e5c228443f8d8e004c15483d9037e319c25f8ff4886310fc3208431209910fe21f861d06664a6427e81bf18ce1f7c2408fe089fb002c2f08411159a13ba21fc6c70862413a0ecc00f20b9042e44386410016042c0ec8237087d) (ReplayFast.packedGroup 6 0x14c428284ed05f606542eb857b17160b7405c822700e6055c3dd8b5109f61b52113c3f1067d02e67fa804701723cba0cad067001e000405e82fb016214140ad906882e705cc82e800f000202c40ca80bd167610a411385b882e7003c00082310cee2bd40b9842910fe07fa000c00120c50196032838382c60e0a218c3ad059d0f8e078907c878b027c03b4373809e03ce289838c80e710145564001801e01cc00086c720ba187c1e284f31ef90006039800f01e64174834861d002600041d58373078a11dc7be4373a31a00441f18f7c81e741448348013075632b41e28f7d07c60dcc01b8fe50a0a0c0421183f120ca15ec079906087c741a482890670902009c82043c58026150206ac0130a82003a039c00f00e61b1c82e841b0c3e03f47f2804f088501ce03980d520d2003c30f83c509923df21e2c00f00e6035430f841b07ce0f1423f827a81ab01cc83480d5079e3df206ac0d520a10e0e1f18a6706ff118436540d587ce106c8338b771fca0084007861f075603545c7827a80cb058c1d5918d07c6299c2308065087214a496c40d58ae211742538505106e4b6406a848480e74174007807306e641448348fe506020f2428284d107e2181c83243738a6200da039c07320ba2e2c00783ad059e3f947be87890d490b3e2988731159635dc220859d14162a02039cb8b001e0b3c82e905108960eac8c6906920ce3f943a6845f055213fc1808047197e23c438d8f2300e6296219fcf2b008e3fc2167c00f20ba4104166c02315de08c41cd8c2518ce07e62ed832107020e0c0fc875a858f333406d402d843600b20f0c55b11ea3c5a0e7c3f724a635dc671844080673e340788f8a805b1a542ed82c90b5a2aba007d063005a417c828800f039e3df482e841b14e241a46ec850d20ce2a24338849d058e213c42b9347208246048b982331982353c0198784839f417430f841b14e241a46ec850d20ce008433882c7158e4d1c17d823310ce0b342c5400f805a414453890690c3a0f9c1d4905f075a07847be8423039e4104007822108622b24563857b1fca0bec19f9064839f29c48348027039e32b42188013043606ec16741e1805a414453890690c3a0f9c1d4905f075a4634010801303c2003c1a18fe50a220b3c563857b05f60d8e1f89064859f41a482f8fe50a220ea45c782ce86870c640b181bb18360cac2ff41e1830e078411882c30b8e07fc21480bf04ed0b5e11985050a290b365369244843f141490d417b830e0b0c42e81bb1aca009c13985c70ffd02ce34a85db0165036e39b88b081170054792402d811600b482f905d0836187c10f8f7d009a05ec83480db0466139c2c5850f059a121a06dcf7d009a2ae410d80db04ce2ae4126866d1efa175c16b8515046a14141b982cb1c4248c216bc21b0d2a08bc035836315fa3c8a0bdc04d0c3e106c82f850d02f62a2422e82cd909e46048b98d4f059a41040198cc0859b165421b821b02a61ec210fd05d08360b3410f843b0465087e18f8ab902c633d460d85050bfe48c415d821e859b417420d90690a1a48c425382cd20c20b5c5c99041263a0a9444d922717050b362eb905d083641a42869231094e008430f82cd1e460d0c119858b0b4a172c32d4343972641040b1931d1836131a16cc2671572093411a837f127900be0178cc085af08cc0278488859b012400a845c82e3169c2cf8536805b022c1d4802d00ea12d424790411fca17045bc82cd019a009c7be82d7195a012c009843f187e2fd2079c3d31a9e49040c0402da0be022c834802d1efa1874079904102e241842eb822108460ccc55983c725320b6425382a50ca2170c44540f39efa108c1d485df059a1654013821b195a004c21a9065004e108c30e80ab01e62acc16e90611fca10dc02286951e462bf41a144358af602ac830402d81162e4c82083a920d2187425f8415085a10d4672802d0af641940be80f3078e49047f282a5043e0eda016d041075a41840f9877707be197401683d3191e2fea25fd06907ea494c1fd850509f212fc83244f997260ea42bd90610eee133a278c04506c5136e2c08b410a75133e1e9836e897f0fc44f7810e8933011446f43d58836108c7c0408b8932417c1ea9067097e417420d861f0f323f9418f8ab904363424820802715de3df4384876501161414009874b25421caa25fc56520cd12de20d861f0b1512d62b58354893341a4833905f1bb241742a883f8891f01d46939040890f143c52744819972165c18e447f875624ba1f9c60b07e5026e708809a88ab465434244518a62051c424813314161a64565444b875614c42c392d9109212140a5879a887f108c2b843dd87ba2d7a21bc4a716b60f52218c3d5107e419a1ead05f0962419a1e4c4d116050f16337845d0c0a15c21b4cbab16ba0bc454f4363802a02dc50d8364867f14441f8431d88460f12175c423189509be2588ab2811b09bc82a808d14e241fa046c619011909be137808c856b0ad403542cf9e46419c02384b482ff0cfc0bf426f84de40fc824861d14e2413a137c0751715067e1e981dd002a241c6a7409396a2126c0ab408da0ba003e830906301264104007808d1fce077403a90750a2219540c0839506d201640cf8c470fea343c10d82a51a8a17c410184a70dc21ac417d9073181a1c6a046d0410672490444d841507ea))) (q (ReplayFast.packedGroup 6 0x178401584ef082a1044114822f0436057c4398b2300d5057e02581e109e20d9c16e8f4102be3d120f0c4f11e85055e10d815682ff438c87390e921ca0d9c0af82dc8137185c87e406180c2416c7be8003034a05fc1d3802b034a2e3c62081e115720c7c10d81f920c601341ac87b30ebe1084282809a83f33c9402281f883c3310401585e1048e07841cb81f90c362f8a0fcc3a120f106960158cad0036178427784150822086c2788f228283011461d413d8bb604f2030c061028206941d3802b171e3c2c620816d019e3d242718411096a31d478e821f009612ec7a841a5a1f23ea47a380170036009c0cd8cad201e43dc57b90fc8337009c5c785c910e6006c55c8267028e08bc11487ff0786039206dcab101663204593830d01b505060a081f90056178400c81a509c6104425a8c75045a3ec410f819b1f65069601585e11f5601141b384930fce442c2ba81a5220d066e30b819a845b178401584ef082a104410d84f0843f30cc2088229045e178401584ef164617a403584c3061a1cfc593837c83f300647d490f7008a0d9c25d87e721fe30cc0d290fa8283050441080ce82db18240b6414180c20f9c00c8fa921f243f430f842115ee014c18f8140828703f4363805280c3018400186be80c307e40a1801900060d647d487ad00c107e6013800307562e3c7a341438006013402780fd1ee501965c9800180ca00040078003153a08c40ff8205028607e482990d921ae187c23c88c683f3050c0008065046207fc00783ab19b6309454e80230006186c3be8339015e490420a80ec8287000403283e7001e03f4127804f0756008c5c7823104060bec0ff8c25001e0eac66d877d0432299c513822d02a60a9407f8bcd182903b64488d4e80df106c30f8017088501960fc800f00020f9c00180648003003c03780ed043e000c000814321d243941ca87f5153a438c3718655110a17ba0a1c00f07562bbc1188cdb05f607fc009858480df03b410f800f00060004613833d1a1e050c87590e921ca01bc3a685088287309c007834d0fd20eac1418cdb002608c40a140ed81da087c83d90e7001e0eac66d801318ba10a210fc00f0d8e0b32000c00120d503b61ba825505de431c12a82ef001e000c1d58023153a08c457781ff184a336c17d82050efa004c07680af043e1054155910686eb0954177800f000601cc83542ef957a003e6a6800e82eb002c882414d8a72231a074c52302ea0532007c2310706493c1f18cdb01d2003c0ff8205184a2a74011877d14ce02bc1ba8415087608c41f18cdb002607fc1028aef05f6008c28b80ed07360bbc30b91568737186c30b914485df08c41f18cdb00260e6c2e381ff040a2bbc18a8b9316f22a74011842d08c21c7428f80d705de16b40e682a51b3a1a9a21dd0ed055643521c3c04f0069087e30d854481d308c41c18c2515de493c1f181ff19b6008c0748013040a0bec10f843b125e0864513822d054a431407692eb0c3647041c3912e8877416c10fc231184a0f8c0ff8cdb0efa008c0578415040a01cc1558383153a08c40398aef249e0f8c0ff8cdb0026081417d802308a903a61188383249e0f8c66d801303fe081457782fb1726008c074821f21ba41cc21d913c843f008c118838303fe309492783e319b61df405784150026081457782fb17262a7403982ab21e610ec8ad40e9804608c41c181ff184a493c1f18cdb0efa02bc2168a9d14ce0dd457780130736171c10282fb043e1214230851f01ae416c23b838304622ae4927850520b60f8c0ff8205184a24bc08982191b0a26e4074848d240e2f4c4304485843e008c118838303fe309492783e319b61df4057842d14ce0dd4577831500260e6c2e3820505f62e4c5bc8a9d08c2147c38e80d720b60bbc2d681cd0d4e09f40c987e5238209a486242ef85721bcc09182ef0d4111de86b843b2271087e0118231070607fc61283e319b61df4057842d082a299c1ba839b0b8e087c230c3f70e462afc6ae4455a196446c21dc61701d910e632a8630886f106c018443589621f7409f8681092110a6118802315de07fc17d820501d9081e0d8910f040e43421c1c1c304ab0e0c0fc400f801e41b2031d10f20d2018c12a438380460f8c5c7838287c717241cd40ed868a0bb48e882a51bb6063a006c0ed0aae00320b4c58102d1070e11882c3085228cc0e182ef17b107e6118802304060e6c61281f887ab011c46f436396e20cca19fcc4b219d0966267911084af10842c542278b8e21720cac319109a171c65741838a6614520bfc00b20ed05e601284330fb216d415741739e460f347be4157882a02aa07dc0450645035628682b68173060c9534073a0c60004538800f000201cc06a815701720f9c33b83ab02f241a407d824f0a2612542fb825720cd03ee0098319268e004407d8b11188102e61f38677058641a434b93471a6a02e41274157800229c4007800120d2417405880bd0a0a0bec0bf836281ab0354039c00114e201ca05cc9e7094e219a039c07307ce003c83480b9049e1dec0c540b9801e17f4000407382e601cc05c907f07aa3e048228221001e00040bc83e28173003c00080bd05f602c4282807302e605e483490671efa410418e82591b7101ce039905c811b0eac8c6831902c61152039c3ad000209840b9808d001e19dc1d580b1017a) (q (ReplayFast.packedGroup 6 0x90419382d51d323a6c88781fd10621cbc10d929b09be103c2758362814b024c88540a381463eb400c80630126028c7d98fab1f620a0c08b81b10c3e0d1419c813f04e24744920834f0326064419382d50a16135454382b1095220741af8829081e1cbc18340a38032024c03180a3020201342b791208147028c88580a5220a06c4884828301b61f9c4098b0e81b70a0c92082eb221e187456a8271027e47441a782fd0326064412082d50562206c74c8e9b0775029605291092482108c6a783d3220e21cc18f8b690165028e05185830f06029488482dd0c3a443a052c2830fce094a051c0a3008a0e8c3c184030f3e453a051cf6317e60292049c063003210c40318093014503562a98fb4814704147d98cef1f6e036c7d840938146024c677852f2225024e031810b0146024c1418cef097621ac06a4093812633bc25d804501b63d3a049c0931ea9028e00c807d024a0fec1fa84151ea20114278802d014504961d18f508217018c082c35519ee101c5de853510e60c7c23a874306f9036e30e834c814b1e7c7b44093808a12ea031c0630c1e029201bc093006d02d60228f1a814b018c80480a500c63e72052c0190f12018c00c879f2199010e1e981df17da0f4c2fa81f10085018e01380170032018c05280b51ee201146978f1c814b06c402980a52022093c11984e103823ddc0d1903c816b036c80b80b5084612ec3fe901d202a30cc80c406f87562e3a031c06300de012c0278faa80df018c023804b00dd03ee7d780d987a6077c1b7406f9a5e3c2a031c01900de036407d878510ae018c05a910881b301bc00c80d901f70c8c7d840d98f0a12ec42280d9016a4484303813d094e47c488d40d98f06204c0b7827f097606c405a911306021e0c40992eb06a21f2c3c2886b1a6614446a28bcb09520494093854f02aa0ac44118871092d02d63c183f880df02d47db80b501b2006407d8fb100de3eaa07dcfb11f5612dc7d640b581b2006405a84bb01f6448430384a70eca442207dd1132212107430d858a816b02d400c40d98032036406dc0b51f61036600c80d9016a449206cc6c701b2177c05a878522262f2c89140d9816a0364619810a81b3446c3c188a105ba0f4c0ef8625029902d63c1879e81471ff488e4063883a1c02030cf75008e3c3a019c42309e1006600c905b15c6018c00c806100561784019800b08ca143462082b71ef900ce031801900c2310401990791f0203ec792403381463e1c2f0802b09de1054208821b006602ac3048f84814708b479485e1005613bc20a8411043602ac0788f270c123cb2031c01900c241a200cc0630032431203cc0490a8d00660318fa9003212e400c80790756018c03080a307663d6a00cc079075600640318061076602d48994079802e0184031801900f203640ab81050c42013400c80630a1a2fcc17180090fae11747608ec310d6215c20b841f01b6481c1f6828309ba152c94a4157802e055c082c1052269055e00b82e3023a3d6206dc8130fce06c40b7819304d2072c10282fb10321b1206cc063003243da06ac0d503fe08a436240d5840a356c17d803b040502d67ab8045002e0c8c8974079a26e005c89981b101aa3d6c89f801b009a0d94917800910ae108457b875f058a072c28283fb028e04cc03c81530169035689980a3809a005c11b4019803201f60138d2e803300640318f468033018c00c804506ce0fe487e401980c601847ad8019008a0e8489f406380c63e7403e80630006028c06a90e1002e036a06ac06100c601f40518ae3002e036401585e121ca371c06a40d99b960362051cd0b0056178479e90cd008a104427780b70c3a086c20a8d7d067901f6031806121a1018e030806300fa055c7ee8fc90c42028c0b6415782ae05b6001800b1f89055e7db861d014700ac1d38fab092a14340e48049038d01f67d88fb700fa028c3048fb481471784015825c80fb17840158faf0822055c277406380fa00ac2f0800300c205d40318017040e44242868621056d018e03e806100c600ac1d380a301b1018e00b800302ea00ac1d3910f15ee018a051cb8f0b0501f60b6806100fa00ac2f0841109de086c20a84f11a5e3d3a03ec22d00fa178401584ef082a104410d80f10c1234bc7a9407d8bc200ac2778411014608a47aa8ab101661a4c10a807d040105b603084110436178401584ef082a13c40b6802b074e2e3c7a7416d8822086c2f0802b09de105427880ab0ea205fc12e816d1c0d05fe6978f6682bf005c02282090299052630c8de4826f157c204410b89264482074c53519ee386c09b40db879e43ba030c061218a01847ce80db0006432206dc02b02da042c2ba80db005605240fa8ab904ce0c7c11782290d2a2ac405989910df203a41a4859102ce027439285c30b750526025860f0012215c86384e72199042e00190c9005605b40a4866701b600ac1d3810b03ea2e3c06f410b8c1e012c08584a702bd05261d381490baa349a0afc00910d62204863414981b6057c0fa810b0bc22ae4117802b04ce1ffc11483a7171e178400184c31b120524592838901d232f20afd0510c1e012c085817f094e0f6a06dcf9d00561784277841102be208466684110452178401580db09dd057e0d2815f096a138c2088c75043d057e30784b502be17542b0415fa196138c2088c752012) (ReplayFast.packedGroup 6 0x2cfc34e82a102e6083449c81d712d6047c028818519b2080c321872b043617e455d8505036e12343f98c47240e43e2028c0410ba223946ab800d167e083449c811f05421a740eb81730cce007c028409b84d60162028c179185a1fc4467817522263eb41228f4a801b17444728041003e0494035800d00a2440404d8614830b3ea487b910121fa3d1c20181d080a301042e888e5024a01ac006831502aa0614101821b02da061c59982a9222601448b541878ba2355c7da91232036185c09a83a4830b01042e888e5024a01ac0068155003e17446ab817b02fe0aa40c1c17b0c2105fe7da8135222e160c5a1417b8c3631520bccfb51ea60914891400d862a007c3368ce70ec61cac5d88725048600320bac2a9050e12c42468c4e81070aa414384b1010612344698c4e82e71a740f582a10082174433385d714d21bb42518c3500d61d8c51086d7066e0f720b6c53519ee2ef46bb84410b1e167454041018a0a04020abc3c706660aa48b9913b1f822d9489e415591ca010409285ff05b505360b28b10828719b42ce852b0ec22eca0a0c299028206ac51381f68283083451c8939176104fe2538106827b06e40db82a504360dda092c20d03d6316a030c14100c1048646f8f0e8233012446f410b84420be2019c22100650426101820d020b0c4c0354101809215a2076c00302f1033e024818481170624067406580362d72016c1890059014e03280188003000400c404183da0482007c00f003100be7be80ed005e417a01fc59d0b1900be0398019005e410c01f904900823f8402585f70741010612d8040805f01cc01f807500a641ac02690710442108404581011fce139c427922f22e600ba080c07300a600fc838807520d6108430f8019009a1392045c05300e600fc03a906b20e2108430f804d0032095c0c18fe680a700fc03a905d007e01d4026825b1882002442b804100a6139c831404180320b6201fc03f20d20134402842120c500be0178098807f01cc01f906b074e0a3c19c92fd011500fe039905b17160ce40148d2f188205ca01ecb95094e0a941ae87a306b21ecc05b803d075e010401f81b3021a152404a403d854a011400a835d0f4602dc27883e90366054c6fa803c81173c9404583cc81f70f4c25740ed8006036e039905a81ab01f47d840bf8b42104a00cc01902f6009c161818701aa171c426827701b607fc05f81cc81ab0b0c01381d503a604245cb818701a9037e0238f7081b70b0c01385b905e2042206ac5b912b102d630d80848167470426c4019803200b403940a580fa4332031c04b008a3c7202ac41d0061010e02580b4805b005c016403b83b21c3a016c02d1f3a0a7c016801900c602cc01d802d003201540528093075a0ce492083b701da431c86484b10bb6010c8674055805a018c25a90c6807700b4031801900760154059c3ad059e431a02ad0c900aa029621190cc80ab024c02a83ad06720d3492087e901da033434a81d719c226f2049c61921a101565d3833924820cfa01dc105218d00b602a802d0126018c00c803b12fa3edc3108339248211647d8403b80763eb47d88fb70a1637642138faf1f6a129c2ed86ed0cca2e1a01dc61b069647dc7d6826715720c7c16e803b01470124785405581260154031802d0c5a3eaa02ecfb50af63eba02ac055005a3ec202ac02d0126006402a8fab075215ec07d4055805a006430b8fab01aa3eb2016c093003200b402e8054810b107402684cd089901f621386050719017620e804d0c36046202ac093005a018c00c805d00aa19a4153910880ab2f9402a405d92fa18b48874039808a10fa016c02d0032018c01c804d0ade0b743109124807301341b2922f17e61f9c20e82671572081410d818f013200e45f8402d8032024c02e802d220a309c042910d05ba01f433285df220e1bb4887910900aa129c5c3408586724904175910880fb0ce492087a70109010e37685cf0cca0edc6a784a707a213a465483f2805b024c00c804307520b7403e80a30af6445c88c9113084600b2051c33924821e9c042911080fb01141d480a30af60ce42a8807d1ea5028e02283a90cf60ce492087a70aa2021488f845700fa30e2016c02d01e1010e00c80930086011403e814880870ea4021857b135a00245e586172245010e4d6867b00862e6202ec0190126018c02e80a3014902160ef83d3008202146a740a584ce2ae418f82dd008a0294059819b1eb902ce55c8267040a0c7c3338339069a311c3f4818f03ae0b7c01d80de814b011410280a52286122c7af40a3896a018a02ec4b5014602cc2e782671572081410d805c814712d405180b3808a099c55c82050452029406d86171ec221cc05940db8c2e452a052c2ab118e077c1e9808513c9028e25a80a280870d948c087831142010a051c35123ee1e0c3f38667075a099c55c831f040a086c1ce818f04fa075c02e85db1006028c21191450a7a2d3c5ac80de80bb1e0c3f3818f075a028c0a6805c81470d9491783bc81270294051809300c63ecc08084f50c42187c06d8fdc82033f2c06d8fcf05063f2430e832881b7045c0a140a5814a040400c80a500c6028c0268117028615bc5f9915f0c421a92052c0a501264422052c0a50032108c14180a30126018c07e8c2704e204fc1a2833305f60d3c8e89181032606446a783b7040a)))) (q (q (ReplayFast.packedGroup 6 0xf60069119003e1864472805f0672469c02a9105195a00f4102853e80bf003488c861903621a7403681d703d2445a01ec00d2232186402280b7222a0d3419c810f0f52184c91c924107f6067c1fa9111082a01040b48098800b007c006805f0c363084049838f001a186c610800d003e026c5698149008a0024002845f036232b429f808500da00f40a1409b802a0522042c04511ca007c1b28009000a45cc43582a5010a06b40eb81b7043603ec08880eb01ca05ac062405f837a003402f809b218e43447ce8af32189026e19c8c47069a205400f800d0c220a9405281ad03ae026c02c896b0436044409f40a591ca007c13e8299014a09a403582fb01a9017e19c9241069a48e43d787a911ca007c656853f040a083409480a31e7a09247ce8041016e0114035805f0626059409d4129803e32b429f8339188e239430882a5010a06b40eb8059043603ec101811101d603942b1812d025205ac3cd8106810b007c656853f041a239414c806b01f6073c0b280850b99055614981630c8a05542e185c504f209dc07ac30901ea02ea084c11f021105ae2b185af066a0f0409583f682ab007c149816302a905a610d80fa82c70af410985c306590556322811f03890426460820d0211047e00f82990b7e06b2084c5ff00d605ac08f403391ca007c0198163023e04240fd8c728297084c12841438c3245020a0c2111b89032e30d80ca824b007c05d8113024a36140a08afb192105066c28c911536388c2d08581055904fe07580e5091a080c0948bdb020d049692983f71aee0f042ce8440823f2f1c1bf8ba0821317fc07dc10903fd03a600f80fb0b6e03a2085c1110175040e00f85b701d20e041c481110642347c05d40fb857604440758a25018903a60fb81a7042228e403582cb1891026e189809a81ab083495281aa814b059418981390262157406985370afe041a042c50501a604fc23d406d85421a7459f85d3003e19942d8806c80ff007c1c58389053a085c5e0406d85160c0c17b85fa806733d40108291029605a429b400d801a1b1c0068629001a000c03f90c500fe00cc2e885d30b82003400f80a50426347c0ff82fb043602143398003197e0aa44bf913114fa01b2052c07f014a186c006834d01fa000c7a3811502050296006807f000643da042c61b069a233402c406d879213b4036407f801a19cc07e808500fe402402780a480ff021400680fd0ce6007c0bd834d102a01fc1098d1f03fe0bec10d8269181e0162042c0330ba205e48834033801a000c01990c5006600343c5800321ee03540428fa9000606c42f190fd0f7e14141e440d5801a000c0198d57075605546738184815b128458040339aae003407e8673006601fe03f808587561f0a03fc11501aa05ec0424033801a00cc88383ab003e05d2019cd571e92055488480331f55003603f80ad001a4322056c07f0159037e7ce90cd2196185c08540c184920b72056c1bd001a007c05690c7075203048c68f9c8183003486283a90182432c22490cc8183339c867826f219902b600690c5003e02b47ce81831aae3cf4603861b00920fac20d90cc815b431407180ad0a1e084c1339008815b431420e804d0c36301c1f540a3a18a3e7479e819f2195018e1f385830145017603180df1e1500360de800c80a300a4432400d801a014487c400d80a2003402e90fb015a066c7a340ad8092186c060405d80a2003400f81b121ee02b46c5805d0d3902b600f8b7f036202b469d82a50552050488040ad803e2dfc7d48f47008a00541da90fc80bb289c0fb805d0b7d0146028800d2222077412c911280a3003402880fa80bb0c7c07440518d3a2cfc6c58051041a075c00f81b10c36016410d8ab9023d0146333801f054201440d8869d167e08346c5801f024a1a740eb8b3f041a362c2e9801f015a0172092cb7f02da047e2df81f6815b007c0d880ad1f56008409282a5030e07da02ed1071e9a446c1d48b7f048a0172056c0ad1e9103ee08f800d028603ea0c1c5c52319050e0a184bd030606740c84183803e3ed430d80210672321c6ab81191ea5050e88f911d0552186c21a40fb823e003400f814301f62ccc0c18b7f1f69060e08f800d028603ec5998449224505ce0b980fba21a03ec8854173966602b47a94143a23e2ccc8834141842607fc1338317003e050c0c7411f801a007c08f81730282060c0cdc21303fe086c30d82f8830717148c681828323186c199414187ce047c336801f0362355c0c18021024a050415281ad0516061e17a88a90b7d060e28581831f6105ce00f81b102e617148c6817902862db40c3887304260c5c26381ff031f1f142be80e1046a01ec2db869901a613140834187803e17148c681dd07a6060c1b78fb0830711240568f4e82f3007c2e28175a31a3eac224910882e719b4006801f0362355c472817316fe05b40a080bb02220a2a0b9c1dd07a60dbc8844125803e060a08fc01f023e186c19c91a7024a17148c68faf01c601541c2850f1e9a0fec11c9014824b355c7a684372235047e336801f220e050c5bf8faf023e17045b68125054a05cc3cf911a82e7007c5bf8faf0932280c7a684a704260c5c36d87c503c5049669d892509323d3208fcd5722363d340df879e82070054004408382c6008408140518ba6020a006c5d111ca355c020800d0cce) (q (ReplayFast.packedGroup 6 0x12d42ee8caf0052135c4808d7913ba063202ac1db00aa428c23e90a680ab00c402685dd195e015403190a302be3e3a031c01703b63cc47c787b7069a0e5c7fb40558bba1994321859f098233943774031a14a00c484f8617213a0ea4026805500c501a60b2823480c7036485140558af6429c1418062806342940268055213a01a430f8339188e469c20d83e70312428401882d31e6215e4119406987ce062407e83c9049e14141d84055a14a015410e834d102a0ce462391a7213a0f9c0c4841b05a608cc855850d193e1f6c5798159094e12b42548e551ca23e3c20083fd263a0a9451e929480ab087419c801717e642748508f8f02320eac0108296809b06240009095009a06240008c6f009a015404581890002427a02ac189000242a402680550672062400090a1213e0eac034892f1f1e17dc5f940698c4e162479840558312000485281890002013484e8339248212c41db841b213d01360c48001212a013402a81890002000c850818900020ce4623825b00d20ce47c784831e6101a62a684331a561f644b985051a36021a02ac189000201548524063802e18ca02ac189000242a402681890002015485086c72156005c3198283214e181c54984a70a0a0ee4131815a80ab154c84e40519e6201147c7404d83120004021c617214901061fa83f70a32035a01ecd570ba201fa01dc5c31aad00ce18783470521002605c846700d1001600280090da20a4c14283ab003e19140b180f4801b051c0704009800a0eac00f918d0076001400681b10066002401e80411f3900f614c83890ba20eac00f80cb00a200f2020c00900660a641c48005007617441d5800d003e06c4028810b09ee372c060400980660a641c4803b0ba200141d5800d003e06c40048051008200f447940418aee0a641c4801f05ba044405d809900c63eaa004c03b00660a641c485d1000a0eac006801f036200240288c27007b13dc0854009807600cc14c83890ba200141d5800d003e06c4028834d021613dc27f85830012044409a80e505760f24268812b020d00ce0198f9d03620034002803b0ba200cc1d580510006092486590d11e7a22140ee80b708da05f2019c06d006600ec0d8800d0ba200141d580510ba6170c02e82dd028a188c18082e505da04d41528a7d0dfa275a019c03b036200342e88005075601442e985c3028213dc07d8c27043629f437e803d0aee0d3416e8399247245ac15289d700663f3201ecc270b060d3416e923909fe45ac09a82a513ad00ee01d800d007a024a01dc03d1f3a01040068005007600f40018d570086431486890c7201210742cc4041800a00f40018d5700820d3419987a9247246040514041801a00f46ab80050006017c02681cf06660cf428292991a1e010486890cd063a433a020d0db21b2437c86e872f0e2900ee01e80050006003400f814b0082000c0a588e50122026404d8ad100d60c4c0b281390a0a00ec863403d80aa02b400681b1000a0154001801f007a3edc7d48f71010a0a2c13e816f15a602ca042c03d001a0154569800d1f6e3dc41808005009a021201ec00d00aa355c02e81b1003e023c145827d174e00f2047c0050006355c006804d014a2e9c04740a5a2023d1c054900e811f355c006801f069a48e440a808f072e2b6c09a408fa03a405c18d901a80ab0014001801f0296023c020c39100820a640888055018e0f7c052408f800a052c4728099013601ac1898165011e04e478581011f55023e0a58005003e239404c8583001a02440018313011e05940c281390262141429486e5018a107464c83ef094e213c8b9813d03ae06b4069810706d603ea062d10f2212120488640ad98d2047a052c1ad0936127c1748099014a103404e865f01a211ba052c4cb02ce041a04dc3ab003e0044106853e8133000c167409180060b3c613408f8626134433c82cb02ca2d24083408585ca3ed202fc4a1167e1a7454980ad0cd20a041a38926809b0eac0cc4033809a012478a4005803e0554006801f036200142e285d100a200cc88c8f4b02fa00541e6918d1f5901461098d1f171e01fc0ff8893078a052a019c0050066007c0c14033800a1744006801f01be00cc02e8051184e016c1a68339007a0b7404887cf188e09f40a2862308f60c0413a405180ba00342e880df0ba6170c2e081b107ce01440478ad30292026c1e6845f10260214081805e811f00340d8834d007a0b7427f827d020604d2019c0050ba2174c2e185c1001a06c40198c27069a205427f808501d205fa042c27d0342023a02ac01f00a900ce002801f1906001400681cf0a0a2e9c019405f89a605cc0a14033878e0a9419c8c47069a13fc23d84a70065015614c888e80670f9c2e885d30b86170400681cf0a5a339436f84d302ae05cc7da40059aae0014006803311ca0422019c00d000a00cc00f8b7f000b2394006801f000a017402a90c91f5a44647a59013016e0054180836508b61e9413e80bb035a04341824055801a2e9c02a800d00a2017c8688f3d019e431a02fc00d000a0154028805e80ab0154036c00d174d0156002805d01820014006805500bf016c02e800d003e0d3419c82dd0c2200f404887cf188e188c13e826304ea11ea02ac00d000a2394460805d024a09f401ec34d05ba20540a2816f0c45001600290c91f5a3d2c01e81bd21f1) (ReplayFast.packedGroup 6 0x3fda00ec045003a001c00f909d0c8a00e47fb4045803e4252010c10f2155007e0228007213a007c1d48011015a023c798802100a2237a00fc01f008b011402bc0070145011e003909c801300241fa403d801a00f2018c081005d0006000825e800f000c8508031214a001c282925307ee1f6420a83fb1f1e011c016904100ae07fc10d84f11e6200ec03380ab2145015e102821305fe3cc2023c50514e242ac2888ff71aca06ec5aa824d00d1001e00190a1008e015c8558007208217dc047802d00da3e3c13680a0800f362c68f801d214e0bec003909480af29c4016904100ee355a023c047195e018a023c5c70bba42a40de9041005a29c405f90aa8063000c85083a7213e015c2ee90a52152011c7fb8227212a00c4553904080af096c02b909500f206f482040578006022484f90a10a1e015c4ab8ff68113427c00190a11e620124014808914e21792065c8f7061618da031c05100c5016610d805881870034798404d801a189a023c8b5213a0e4c12d8c048073013485484b10072427c28780d080733cc4023804d215212c401c801303dd00e6798804d215212c45bf8f8f087a00e4852404da12a0eb41928017a13a030c00b83a9125e033a00bd0950c4e4104798820914e242ac02680cb2152474400b40cf9f1e012c06790408187425484f909d0186032653890aa8187013c24490a4817f213417d815b214902b60418d56814300347fb40958eae020c0f38855012a176c0f3860d0b66316431b40938126009c06440938106024c208822f06c1024e04080831aae024c04ec1cf09b60fd41578559017d024e045808397ce01de00f8c83000a007c2e883a9213a428c8c683d31f1e31ac852403d803e00f410980ad11810196112808e80c710f4031403f87b2427a00bc8830b25003601f801b002e003403b800f15f20d82006c017001a00fc0a3801b00ca0efc049820f042a01ac173829b01062d4c59584a481270194006873501b204da03bc017028e006c0888093061601ac10780770186113a049c111002e2cbc5b4806a802f0c4c0a6400d828e006c125800d0266494c6bb858f071e1102006c24b1a5e003409782011a3e081400b400d8a5a14841258d2f075200fc06b81470036306c97b80a10d320db4073811301aa041c173800d054500fe228847f01a6126c24f801b028e00fc04e80d90426034c24d849f0036051c01f809d01b2081460f801781be0efc13e802f0126005c0c940df822203bc588833b041e041206cc07708ce1cd2069c01b183e035c06c847f01a6019407b860681b3051c109876700761cd44c5881081af0c645888d650406083c10a8371065601aa06acbab1afe0efa069c01b06d102268d38c4718224872015c02b0111034601584b2819f00ac17040078056001a066c02b0581032e0158ad4818b00ac1f040c180560dea05dc02b162d02e601582f2816f00ac31740b3805618c200ec01d015b0a4c0b140a980560d32052c02d014701cc82140598056016204dc02b0665024e8e8809180560d12047c02b06710216015828880eb00ac049401980ea3edc00c80850136017c7d9808f009e024403a8fa701e63e9204dc019010a013c198802b005e006404280751f660cf48e280a3012201d47d3818b1f49006604d8fb300be00bc00c84731f1d026e0488075013600bc7ce80a388163eda04dcfb100ea3edc0488f9d00561cbc33d833d1a1e14bc40a801f000a3e3c180839f02de0fc438b82a504fa14143a5874d052a026c10281af034e17042e181e518923ed204dc827021d0216015809100ea3e847e78fc90602026c7d982710e5e0de41a2802f23822294002801f02de3e3c13e8085034e0a5410284391f8d026e01580911f42017c00c8f8f05ca114c7e6409181223e3c00c832f01223e3c07c8018812306c433b809080bf01d402f4093800a024a04ac2010e5a08ec0d44093851200ba048c02b1f1e0014160802e811f0c04600407580063ea40478fb100ea142c7d7407580ea00642ed85d10f15023e3638faa810b00640f38fc703ae133a03acf8f000a1094017406380560b72029cd570065010e7c780b71e6100ae0bd8ba7008600cc02981e500562ae418f8535177a33dc06682c6805700ac021803300c62e9a015c04300662e9c0bd805303ca0e24363802b0b5216bc0a8801f05321a742aa402b974e05ec01583f524a6147c209402b808600cc0bd83a923b2010c03a8ba702f600ac042408b8e8e014a042cb9d039d01d60218033010a2e9a021c04302f6001403a8ba6810b2de4577831506c101fe04a8153183501e6130803080db0654076406380a60794109891880a71d5c0294055800a01d2029c637061a198a019c05303860062005c00b000a1094039400b800a109401783e700aa002c01982471c0a004c002802f041600142b38f2280671094002802f157208ac1338025074e2e3c019821880ab1bfc002905b084a440a026c61917b90116130802d809a01145c9802c808b4254018d0a500620114031818900aa005c84f807f215615d4853807900da3e3a03cc283041601e4798407fa13e0e9c1718f8f004a2e3c08e8f3080db1d7c57b82d680c700c40228189002e08fc84f40558006002c8574045809a00c41d380550af6013401885dd195e3e3c00b85ab008a096c7984055809a00c40c4805509c6))) (q (ReplayFast.packedGroup 5 0x16405740118006001c53885a10b52006401985371af2129c1d380050022046c02d8039004600d201cc8db003100d61c3803500963eaa008c01116aa057407f803781ba09ca019c42b09dd00b6007905e8033001c00a80050031009e0038a71000a003c8344023800a3102010c007036209cc6688d65155206ea00dc01b000d00262198008803f01d40034015800e001400a401d801a310200dc00500e5000e00380050006006600780728007001c0028003002b416c007c085000d00062538000800f003c003801506c208bc01382c90b92476200ac00717ce003e0198007800e003c8504007802a00640238007213e3fdc287838d21490066003909f009e3fda00ac0150185005e13e82050171003e001800f2139005600a8016801f001c84f800f214a006400d824f06e6032200dc677000e427c05a808d1f1d006600180a5001f42941d587c3001e19cc855803b0cde19dc003909f1b323e3c20d8e551ca242548548f3100862ddc20d8427011e03c407186b90ada12ac20c82230a0e0ffc3e98d25012d003e00790a4802f001c01f400f800e427c0078049000e01f484f400f800e427c03e804f01423cc2003c019000e112c04c4007802e001c007808f008e3cc41ea8ff6802f001c00780190d8e00f400b802f00de007c1fb85250a32007410a820f040a17dc00680a90fd2064c13e801b214e0a0c84a80bd06220ad4142401b9c46181c07b895e802f006400f83f70a3214141fa86c7000e003c00e8215047a081401e85f700de42ac0018041155a029c051803704060bec054849b003600343f48815032609f44af835705a21a8c33b90a70f7a005a00fc019000e003c00e8407080a0fec10286c7003e19a401090a6803f29f45a8879b17bd007600d800d00de1b1c0ff801d029e01ec4608405016219dc53e8b50803b027c0bb80708033001c00790a0802f426c0ad9098801f00cc04a80170066003c0298757003a008c00f86c710aa031c04c805f0c723ecc04888a500323c3466e8fc30e5e02cc57480b6803300647b840238066020404c8092803b444c019800f13d2005c019800f00a6024c00f801d0301007e01987570752007a00ecfbb00c2048200bca970065003e0418032800f001c238800f003a032c01185c10712009c00b402388e2003c4f4801d88e2003c3ab83a9003a007e0118cdb171208c40cb82110eb6048c15c806a803b11c4007808300a60074045809c803b11c454b800e802f0ae43014007803a015c00f8017000e359418c81bb009a02a4102821b049a184c3f48193068609f47c7800d06560afc021805100fe01aa00bc01d005a015a003c007002e) (q (ReplayFast.packedGroup 4 0xe0038005001e38c471680090006023c62391a701521f3c01880010016013c28780bb243a22041329069088e152c2b984dd0602166c0628161024d00260088007000a003c82840038006004a000c00f000e00140008fe50006001c002905f005e003400d8015004a00742ee8caf20ba09ec005802b0a1a41a2000c007000a003c7f2800d0006001c002905f0022419c004905d20a2002c83482a9005e418c00083528013000c0088007000a414482f802f1666002400a401180060044009c007000a00b2008c01904b60064008800714e201b4011801300ba0192009c00700320044011800514e201b40178d65002e0082008c007000a0044007905c8023004400f8019002617640128007000a02a406092390236009c1528e1f22d5009e1398341051a17fc0dd40138006006410580251c0a001c538800503621ddc013808f0152311c91c8013044e0acc1f281b902e20a9401b815c8027023c00c8e05002604541124011803200a4008800714e200642ee85c7000a089c2ec85a10dca00cc066802e8067000c0038a71013645cc0478c470b52168429d8445003200140d8842f0fb2016c23d9207094e1374246808708c611a423581f30eee02bc6048c1d1846150c10d863b06b606d2008c019000e00140d88011085e0f2c1eb846b0eee) (ReplayFast.packedGroup 0 0x40078007000a000c82e4001800e0014007802f0002045c02a80ed01b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41856 : (runProg 6 (evenMask 217) (s41856,get4 s41856 0) p41856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h34 h50 h51 h54 h57 h69 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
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
  have good : Claims4 f s41856 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R Z7419 u119 119),(R u1 Z4 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4533,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u54 Z1932 54),Z5386,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2670,Z6296,Z2670,Z2670⟩⟩,⟨⟨Z300,Z3756,Z7546,Z300⟩,⟨Z1311,Z4716,Z1311,Z1311⟩,⟨Z2121,Z5576,Z2121,Z2121⟩,⟨Z2962,Z6504,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z558 75),Z3882,(R (R Z7739 u34 34) u98 98),(R u75 Z558 75)⟩,⟨Z1485,Z5001,Z1485,Z1485⟩,⟨(R u112 Z2286 112),Z5742,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3107,Z6710,Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4223,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5233,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),Z5857,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3317,Z7087,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3577,Z7455,(R u75 (R u65 Z125 65) 75)⟩,⟨Z1167,Z4605,Z1167,Z1167⟩,⟨Z1993,Z5410,Z1993,Z1993⟩,⟨(R u49 Z2698 49),Z6340,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z333,Z3799,(R (R Z7590 u34 34) u98 98),Z333⟩,⟨(R u74 Z1353 74),Z4768,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2172 74),Z5643,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2994,(R (R Z6542 u34 34) u98 98),Z2994,Z2994⟩⟩,⟨⟨Z634,Z4007,(R (R (R Z7763 u34 34) u98 98) u119 119),Z634⟩,⟨Z1515,Z5068,Z1515,Z1515⟩,⟨Z2330,Z5767,Z2330,Z2330⟩,⟨Z3150,Z6946,Z3150,Z3150⟩⟩,⟨⟨Z927,Z4293,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5267,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2474 112),(R Z5938 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3339,Z7120,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3647,(R (R Z7491 u34 34) u98 98),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u32 Z1212 32),Z4635,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2028 u119 119),Z5501,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2801,Z6380,Z2801,Z2801⟩⟩,⟨⟨Z377,Z3831,(R Z7629 u119 119),Z377⟩,⟨Z1399,Z4803,Z1399,Z1399⟩,⟨Z2223,Z5684,Z2223,Z2223⟩,⟨Z3032,(R Z6585 u119 119),Z3032,Z3032⟩⟩,⟨⟨(R Z694 u10 10),Z4055,Z7796,(R Z694 u10 10)⟩,⟨(R u96 Z1556 96),Z5138,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2347,Z5801,Z2347,Z2347⟩,⟨(R Z3205 u118 118),(R Z6988 u119 119),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z969,Z4367,Z969,Z969⟩,⟨Z1801,Z5305,Z1801,Z1801⟩,⟨(R u113 Z2506 113),(R Z6088 u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,Z7143,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z270,Z3697,(R (R Z7525 u34 34) u98 98),Z270⟩,⟨Z1254,Z4691,Z1254,Z1254⟩,⟨(R u112 Z2065 112),Z5551,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6424,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R u74 Z504 74),Z3864,Z7705,(R u74 Z504 74)⟩,⟨(R u32 Z1430 32),Z4877,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),Z5713,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3052,(R Z6640 u119 119),Z3052,Z3052⟩⟩,⟨⟨(R Z749 u11 11),Z4172,(R Z7851 u119 119),(R Z749 u11 11)⟩,⟨(R u32 Z1582 32),Z5185,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),Z5827,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3249,(R Z7012 u119 119),Z3249,Z3249⟩⟩,⟨⟨Z1011,Z4417,Z1011,Z1011⟩,⟨(R (R Z1868 u68 68) u98 98),Z5359,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u113 Z2617 113),Z6134,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3489,Z7398,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3542,(R (R Z7434 u34 34) u98 98),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u54 Z1114 54),Z4547,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5392,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2674,Z6308,Z2674,Z2674⟩⟩,⟨⟨Z309,Z3761,Z7554,Z309⟩,⟨(R Z1333 u10 10),Z4721,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2134 u73 73),Z5583,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6524,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3954,(R (R (R Z7744 u34 34) u98 98) u119 119),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u85 Z1497 85),Z5047,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2305,Z5746,Z2305,Z2305⟩,⟨Z3114,Z6890,Z3114,Z3114⟩⟩,⟨⟨Z883,Z4236,Z883,Z883⟩,⟨(R u96 Z1648 96),Z5247,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),Z5861,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3321,Z7092,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3591,Z7467,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 Z1175 85),Z4615,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2002,Z5416,Z2002,Z2002⟩,⟨(R u54 Z2749 54),Z6358,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z346,Z3813,(R (R Z7595 u34 34) u98 98),Z346⟩,⟨Z1375,Z4773,Z1375,Z1375⟩,⟨Z2191,Z5648,Z2191,Z2191⟩,⟨Z2998,(R (R Z6548 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z647,Z4019,(R (R Z7768 u34 34) u98 98),Z647⟩,⟨(R u32 Z1522 32),Z5072,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2334,Z5779,Z2334,Z2334⟩,⟨(R Z3156 u117 117),(R Z6955 u119 119),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z931 u81 81),Z4315,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5274,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2478 112),Z6046,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3359,(R (R Z7128 u34 34) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3654,(R Z7497 u119 119),(R u1 Z201 1)⟩,⟨(R u32 Z1219 32),Z4644,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z5508,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2808 u51 51),Z6398,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R Z401 u68 68),Z3848,(R (R Z7690 u34 34) u98 98),(R Z401 u68 68)⟩,⟨(R u75 Z1403 75),Z4823,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2227,Z5694,Z2227,Z2227⟩,⟨Z3038,Z6596,Z3038,Z3038⟩⟩,⟨⟨(R u74 Z703 74),Z4115,Z7801,(R u74 Z703 74)⟩,⟨(R u96 Z1560 96),Z5145,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z5809,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3210 u118 118),(R (R Z6993 u34 34) u98 98),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z980,Z4387,Z980,Z980⟩,⟨Z1813,Z5310,Z1813,Z1813⟩,⟨(R u113 Z2513 113),Z6098,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3439,(R Z7148 u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z286,Z3704,(R (R Z7530 u34 34) u98 98),Z286⟩,⟨(R (R Z1279 u9 9) u57 57),Z4697,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2073 112),Z5559,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),(R Z6436 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3868,Z7710,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z4899,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z5723,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3077,(R Z6660 u119 119),Z3077,Z3077⟩⟩,⟨⟨Z765,Z4183,Z765,Z765⟩,⟨(R u96 Z1602 96),Z5197,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2390 112),Z5831,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3260,(R Z7031 u119 119),Z3260,Z3260⟩⟩,⟨⟨Z1024,Z4461,Z1024,Z1024⟩,⟨Z1892,Z5365,Z1892,Z1892⟩,⟨Z2646,Z6142,Z2646,Z2646⟩,⟨Z3496,Z7403,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3559,(R (R Z7445 u34 34) u98 98),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u85 Z1126 85),Z4572,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5396,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2678,Z6316,Z2678,Z2678⟩⟩,⟨⟨Z316,Z3765,(R Z7563 u119 119),Z316⟩,⟨(R u74 Z1339 74),Z4731,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2142,Z5590,Z2142,Z2142⟩,⟨Z2985,(R (R Z6533 u34 34) u98 98),Z2985,Z2985⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3981,(R (R Z7748 u34 34) u98 98),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u85 Z1503 85),Z5058,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2314,Z5757,Z2314,Z2314⟩,⟨Z3121,Z6895,Z3121,Z3121⟩⟩,⟨⟨(R Z907 u50 50),Z4249,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1652 96),Z5258,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),Z5867,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3325,Z7099,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3616,Z7472,(R u4 Z155 4)⟩,⟨(R u85 Z1186 85),Z4623,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2014,Z5464,Z2014,Z2014⟩,⟨(R u54 (R Z2756 u50 50) 54),(R (R Z6363 u34 34) u98 98),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩⟩,⟨⟨(R Z350 u69 69),Z3821,(R Z7608 u119 119),(R Z350 u69 69)⟩,⟨(R Z1385 u11 11),Z4779,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2203,Z5661,Z2203,Z2203⟩,⟨Z3009,(R (R Z6561 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4031,Z7774,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5097,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,Z5785,Z2339,Z2339⟩,⟨Z3165,(R (R Z6961 u34 34) u98 98),Z3165,Z3165⟩⟩,⟨⟨Z936,Z4337,Z936,Z936⟩,⟨(R Z1786 u51 51),Z5286,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2482 112),Z6058,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3384,(R (R (R Z7133 u34 34) u98 98) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z247,Z3665,(R (R Z7512 u34 34) u98 98),Z247⟩,⟨(R u96 Z1235 96),Z4659,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z5529,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2813 u51 51),(R (R Z6409 u34 34) u98 98),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u74 Z496 74),Z3856,(R (R Z7696 u34 34) u98 98),(R u74 Z496 74)⟩,⟨Z1413,Z4848,Z1413,Z1413⟩,⟨(R u75 Z2231 75),Z5699,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3044,Z6604,Z3044,Z3044⟩⟩,⟨⟨Z721,Z4127,(R Z7813 u119 119),Z721⟩,⟨(R u32 Z1574 32),Z5151,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),Z5814,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3224,(R (R Z6998 u34 34) u98 98),Z3224,Z3224⟩⟩,⟨⟨(R Z985 u81 81),Z4399,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1818,Z5335,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6114,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3452,Z7152,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z291,Z3713,(R Z7535 u119 119),Z291⟩,⟨Z1293,Z4705,Z1293,Z1293⟩,⟨Z2083,Z5563,Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z6444,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u75 Z544 75),Z3872,(R Z7719 u119 119),(R u75 Z544 75)⟩,⟨(R u96 Z1451 96),Z4904,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),Z5729,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3092,Z6672,Z3092,Z3092⟩⟩,⟨⟨Z777,Z4193,Z777,Z777⟩,⟨(R u96 Z1606 96),Z5211,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),Z5835,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7072 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1037,Z4491,Z1037,Z1037⟩,⟨Z1899,Z5373,Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6154 u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3503,Z7408,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3566,(R (R Z7450 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R Z1147 u118 118),Z4587,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1984,Z5405,Z1984,Z1984⟩,⟨(R u54 (R u49 Z2686 49) 54),Z6324,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩⟩,⟨⟨(R Z323 u3 3),Z3773,(R Z7584 u119 119),(R Z323 u3 3)⟩,⟨(R u74 Z1347 74),Z4752,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2165,Z5624,Z2165,Z2165⟩,⟨Z2990,(R (R Z6537 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨Z621,Z3993,(R (R Z7753 u34 34) u98 98),Z621⟩,⟨(R u85 Z1509 85),Z5062,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2326,Z5762,Z2326,Z2326⟩,⟨(R Z3130 u57 57),Z6933,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z922,Z4275,Z922,Z922⟩,⟨(R u96 Z1656 96),Z5263,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),Z5871,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3331,Z7105,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3620,Z7478,(R u4 Z160 4)⟩,⟨(R u32 Z1203 32),Z4629,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2024 u119 119),Z5480,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2790,Z6370,Z2790,Z2790⟩⟩,⟨⟨Z356,Z3825,Z7615,Z356⟩,⟨(R u75 Z1394 75),Z4783,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2215 u11 11),Z5679,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6568 u34 34) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4041,(R Z7783 u119 119),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5122,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,Z5792,Z2343,Z2343⟩,⟨(R u54 Z3176 54),(R Z6967 u119 119),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4353,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1796,Z5293,Z1796,Z1796⟩,⟨(R u112 Z2487 112),Z6070,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3392,Z7137,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z262,Z3680,(R Z7518 u119 119),Z262⟩,⟨(R u96 Z1242 96),Z4676,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z5541,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u54 Z2844 54),Z6414,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u74 Z500 74),Z3860,(R Z7701 u119 119),(R u74 Z500 74)⟩,⟨(R u32 Z1420 32),Z4862,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,Z5705,Z2236,Z2236⟩,⟨Z3048,Z6624,Z3048,Z3048⟩⟩,⟨⟨Z740,Z4153,(R Z7829 u119 119),Z740⟩,⟨(R u32 Z1578 32),Z5173,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z5823,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3233,(R Z7005 u119 119),Z3233,Z3233⟩⟩,⟨⟨(R u4 Z992 4),Z4407,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1852,Z5339,Z1852,Z1852⟩,⟨(R u113 Z2604 113),Z6126,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3462,Z7160,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3721,(R Z7542 u119 119),(R Z295 u69 69)⟩,⟨(R (R Z1305 u73 73) u81 81),Z4711,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5571,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2942,(R (R Z6496 u34 34) u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u75 Z548 75),Z3878,(R (R Z7734 u34 34) u98 98),(R u75 Z548 75)⟩,⟨(R u96 Z1458 96),Z4926,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),Z5738,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3101,(R Z6700 u119 119),Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4212,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1627 32),Z5229,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2409 48),Z5853,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7081,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1041 u68 68),Z4511,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5380,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2663,Z6164,Z2663,Z2663⟩,⟨Z3512,Z7414,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,Z7420,(R u1 Z7 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4535,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u54 Z1934 54),Z5388,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2671,Z6298,Z2671,Z2671⟩⟩,⟨⟨Z303,Z3758,(R Z7548 u119 119),Z303⟩,⟨Z1316,Z4717,Z1316,Z1316⟩,⟨Z2130,Z5580,Z2130,Z2130⟩,⟨Z2965,Z6508,Z2965,Z2965⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3884,(R (R Z7740 u34 34) u98 98),(R u75 (R Z559 u73 73) 75)⟩,⟨(R Z1487 u21 21),Z5007,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2287 112),Z5743,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3108,Z6712,Z3108,Z3108⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4227,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1645 96),Z5234,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),Z5858,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3318,Z7088,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R Z7457 u119 119),(R u65 Z126 65)⟩,⟨Z1168,Z4607,Z1168,Z1168⟩,⟨Z1996,Z5411,Z1996,Z1996⟩,⟨(R u54 Z2736 54),Z6344,(R u54 Z2736 54),(R u54 Z2736 54)⟩⟩,⟨⟨Z336,Z3800,(R (R Z7591 u34 34) u98 98),Z336⟩,⟨Z1355,Z4770,Z1355,Z1355⟩,⟨(R u74 Z2178 74),Z5644,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2995,(R (R Z6543 u34 34) u98 98),Z2995,Z2995⟩⟩,⟨⟨Z638,Z4011,(R (R (R Z7764 u34 34) u98 98) u119 119),Z638⟩,⟨Z1519,Z5069,Z1519,Z1519⟩,⟨Z2331,Z5775,Z2331,Z2331⟩,⟨(R Z3152 u117 117),(R (R Z6949 u34 34) u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z928,Z4299,Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5269,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2475 112),Z6030,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3351,Z7121,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3649,Z7492,(R u4 (R Z165 u3 3) 4)⟩,⟨(R u32 Z1215 32),Z4639,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2029 u119 119),Z5503,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2802,(R Z6388 u119 119),Z2802,Z2802⟩⟩,⟨⟨Z382,Z3832,Z7631,Z382⟩,⟨(R u75 Z1400 75),Z4816,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u75 Z2224 75),Z5685,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3033,(R Z6587 u119 119),Z3033,Z3033⟩⟩,⟨⟨Z695,Z4059,Z7797,Z695⟩,⟨(R u96 Z1557 96),Z5141,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z5803,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3206 u118 118),Z6989,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z971,Z4375,Z971,Z971⟩,⟨Z1808,Z5306,Z1808,Z1808⟩,⟨(R u113 Z2508 113),Z6092,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3433,Z7144,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z272,Z3699,(R (R (R Z7527 u34 34) u98 98) u119 119),Z272⟩,⟨Z1255,Z4693,Z1255,Z1255⟩,⟨(R u112 Z2067 112),Z5554,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2892 u118 118),Z6426,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 Z505 74),Z3865,Z7706,(R u74 Z505 74)⟩,⟨(R u32 Z1431 32),Z4878,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),Z5714,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3054,Z6644,Z3054,Z3054⟩⟩,⟨⟨(R u75 Z761 75),Z4175,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1599 96),Z5186,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),Z5828,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3250,Z7013,Z3250,Z3250⟩⟩,⟨⟨Z1016,Z4419,Z1016,Z1016⟩,⟨(R Z1869 u68 68),Z5360,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2626 u119 119),Z6136,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3491,Z7400,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,Z7437,(R u65 Z19 65)⟩,⟨(R Z1116 u21 21),Z4549,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1972 u98 98),Z5393,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2675,(R (R Z6310 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨Z310,Z3762,Z7555,Z310⟩,⟨Z1335,Z4723,Z1335,Z1335⟩,⟨(R Z2135 u73 73),Z5584,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6528,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3970,(R (R Z7745 u34 34) u98 98),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u85 Z1500 85),Z5053,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2308,Z5747,Z2308,Z2308⟩,⟨Z3115,(R (R Z6891 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z904,Z4237,Z904,Z904⟩,⟨(R u96 Z1649 96),Z5253,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z5863,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3322,Z7093,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,Z7468,(R u65 Z130 65)⟩,⟨(R u85 Z1177 85),Z4617,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2004,Z5417,Z2004,Z2004⟩,⟨(R u54 Z2750 54),Z6360,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R Z347 u69 69),Z3817,(R (R Z7596 u34 34) u98 98),(R Z347 u69 69)⟩,⟨Z1378,Z4774,Z1378,Z1378⟩,⟨Z2197,Z5649,Z2197,Z2197⟩,⟨Z2999,(R (R (R Z6554 u34 34) u98 98) u119 119),Z2999,Z2999⟩⟩,⟨⟨Z648,Z4023,Z7769,Z648⟩,⟨(R u32 Z1523 32),Z5077,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2335,Z5780,Z2335,Z2335⟩,⟨(R Z3157 u117 117),Z6956,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z932 u81 81),Z4331,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5281,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2479 112),Z6049,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3372,(R (R Z7129 u34 34) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3656,Z7498,(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z4645,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z5513,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2809 u51 51),Z6400,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z403,Z3852,(R (R Z7691 u34 34) u98 98),Z403⟩,⟨(R u75 Z1405 75),Z4824,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2228 75),Z5695,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3041,Z6598,Z3041,Z3041⟩⟩,⟨⟨(R u74 Z704 74),Z4119,(R Z7804 u119 119),(R u74 Z704 74)⟩,⟨(R u96 Z1561 96),Z5146,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),Z5811,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3211,(R (R Z6994 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z981,Z4389,Z981,Z981⟩,⟨Z1814,Z5330,Z1814,Z1814⟩,⟨(R u113 Z2518 113),Z6100,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3446,Z7149,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z287,Z3706,Z7531,Z287⟩,⟨(R (R Z1280 u9 9) u57 57),Z4699,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2074 112),Z5560,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2928 113),Z6438,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3869,Z7711,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1445 96),Z4900,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z5724,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3078,Z6664,Z3078,Z3078⟩⟩,⟨⟨(R u75 Z767 75),Z4185,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1603 96),Z5198,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,Z5832,Z2401,Z2401⟩,⟨(R Z3261 u119 119),(R Z7033 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1028,Z4463,Z1028,Z1028⟩,⟨Z1894,Z5368,Z1894,Z1894⟩,⟨Z2647,Z6144,Z2647,Z2647⟩,⟨Z3498,Z7404,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3560,(R (R Z7446 u34 34) u98 98),Z35⟩,⟨(R u85 Z1127 85),Z4575,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5398,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2679,Z6318,Z2679,Z2679⟩⟩,⟨⟨Z320,Z3767,Z7566,Z320⟩,⟨(R u74 Z1341 74),Z4732,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2157 u34 34),Z5594,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2986,(R (R Z6534 u34 34) u98 98),Z2986,Z2986⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3983,(R (R (R Z7750 u34 34) u98 98) u119 119),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u85 Z1506 85),Z5059,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2315,Z5758,Z2315,Z2315⟩,⟨Z3125,(R Z6897 u119 119),Z3125,Z3125⟩⟩,⟨⟨(R Z908 u50 50),Z4251,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1653 96),Z5259,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),Z5868,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3326,Z7100,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3617,Z7473,(R u4 Z157 4)⟩,⟨(R u85 Z1188 85),Z4625,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2016,Z5473,Z2016,Z2016⟩,⟨(R u54 (R Z2757 u50 50) 54),(R (R Z6364 u34 34) u98 98),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩⟩,⟨⟨(R Z352 u69 69),Z3822,Z7609,(R Z352 u69 69)⟩,⟨Z1388,Z4780,Z1388,Z1388⟩,⟨Z2210,Z5668,Z2210,Z2210⟩,⟨Z3018,(R (R Z6562 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4033,Z7775,(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5104,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z5787,Z2340,Z2340⟩,⟨(R u54 Z3166 54),Z6962,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z941,Z4339,Z941,Z941⟩,⟨(R (R Z1788 u3 3) u51 51),Z5288,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2483 112),(R (R Z6062 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3385,(R (R Z7134 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z249,Z3666,Z7513,Z249⟩,⟨(R u96 Z1236 96),Z4671,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z5534,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,(R (R Z6410 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z497 74),Z3857,Z7697,(R u74 Z497 74)⟩,⟨(R u32 Z1414 32),Z4854,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2232,Z5700,Z2232,Z2232⟩,⟨Z3045,Z6608,Z3045,Z3045⟩⟩,⟨⟨Z724,Z4135,(R Z7814 u119 119),Z724⟩,⟨(R u32 Z1575 32),Z5152,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),Z5815,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3225,(R (R Z6999 u34 34) u98 98),Z3225,Z3225⟩⟩,⟨⟨(R Z986 u81 81),Z4401,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u4 Z1828 4),Z5336,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2557 113),Z6118,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3455,(R Z7154 u119 119),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z292,Z3715,Z7537,Z292⟩,⟨(R (R Z1301 u73 73) u81 81),Z4707,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2084,Z5564,Z2084,Z2084⟩,⟨(R u113 Z2936 113),Z6446,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 Z545 75),Z3874,Z7721,(R u75 Z545 75)⟩,⟨(R u96 Z1452 96),Z4905,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),Z5730,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3094,(R Z6692 u119 119),Z3094,Z3094⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4197,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1607 96),Z5217,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),Z5836,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7073,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1038 u68 68),Z4493,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1919 u69 69),Z5374,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6156 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3505,Z7409,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3572,(R (R Z7451 u34 34) u98 98),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1148,Z4589,Z1148,Z1148⟩,⟨Z1989,Z5407,Z1989,Z1989⟩,⟨(R u54 (R u49 Z2687 49) 54),Z6328,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩⟩,⟨⟨(R Z326 u3 3),Z3774,Z7586,(R Z326 u3 3)⟩,⟨(R u74 Z1349 74),Z4757,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2166 74),Z5629,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2991,(R (R Z6539 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨Z622,Z3995,(R (R (R Z7755 u34 34) u98 98) u119 119),Z622⟩,⟨(R u85 Z1510 85),Z5063,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2327,Z5764,Z2327,Z2327⟩,⟨(R Z3131 u57 57),Z6935,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z923,Z4283,Z923,Z923⟩,⟨(R u96 Z1657 96),Z5264,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),Z5872,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3333,Z7106,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3642,(R Z7484 u119 119),(R u4 Z161 4)⟩,⟨(R u32 Z1206 32),Z4631,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2025,Z5482,Z2025,Z2025⟩,⟨Z2795,Z6372,Z2795,Z2795⟩⟩,⟨⟨(R u4 Z359 4),Z3826,Z7617,(R u4 Z359 4)⟩,⟨(R u75 Z1396 75),Z4789,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2217,Z5680,Z2217,Z2217⟩,⟨(R (R Z3025 u51 51) u57 57),Z6572,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z4043,Z7785,Z671⟩,⟨(R u96 Z1547 96),Z5127,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,Z5793,Z2344,Z2344⟩,⟨Z3181,Z6970,Z3181,Z3181⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4355,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1797,Z5298,Z1797,Z1797⟩,⟨(R u49 Z2500 49),Z6074,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3394,Z7138,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z263,Z3683,(R (R Z7522 u34 34) u98 98),Z263⟩,⟨(R u96 Z1244 96),Z4679,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z5543,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2865,Z6416,Z2865,Z2865⟩⟩,⟨⟨(R u74 Z501 74),Z3861,Z7702,(R u74 Z501 74)⟩,⟨(R u32 Z1424 32),Z4865,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2242,Z5706,Z2242,Z2242⟩,⟨Z3049,Z6628,Z3049,Z3049⟩⟩,⟨⟨(R Z746 u11 11),Z4159,(R Z7838 u119 119),(R Z746 u11 11)⟩,⟨(R u32 Z1579 32),Z5179,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),Z5824,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3234,Z7008,Z3234,Z3234⟩⟩,⟨⟨Z993,Z4411,Z993,Z993⟩,⟨(R Z1865 u98 98),Z5353,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2605 113),Z6128,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,Z7161,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3724,Z7543,(R Z296 u69 69)⟩,⟨(R (R Z1306 u73 73) u81 81),Z4712,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5572,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2946,Z6498,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z555 75),Z3879,(R (R Z7735 u34 34) u98 98),(R u75 Z555 75)⟩,⟨Z1466,Z4932,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z5739,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3103,Z6702,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4215,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z5230,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),Z5854,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7082,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u85 Z1070 85),Z4512,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1924,Z5381,Z1924,Z1924⟩,⟨Z2664,Z6166,Z2664,Z2664⟩,⟨Z3527,Z7415,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3539,Z7421,(R u1 Z13 1)⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨Z1954,Z5389,Z1954,Z1954⟩,⟨Z2672,Z6300,Z2672,Z2672⟩⟩,⟨⟨Z304,Z3759,Z7551,Z304⟩,⟨(R Z1328 u10 10),Z4719,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2131 u73 73),Z5581,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6512,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3885,(R (R Z7741 u34 34) u98 98),(R u75 (R Z560 u73 73) 75)⟩,⟨(R Z1488 u21 21),Z5012,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2295,Z5744,Z2295,Z2295⟩,⟨Z3109,Z6887,Z3109,Z3109⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4231,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1646 96),Z5236,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),Z5859,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3319,Z7089,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,Z7459,(R u65 Z127 65)⟩,⟨(R Z1169 u21 21),Z4609,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1998,Z5413,Z1998,Z1998⟩,⟨(R u54 Z2738 54),Z6348,(R u54 Z2738 54),(R u54 Z2738 54)⟩⟩,⟨⟨Z343,Z3810,(R (R (R Z7593 u34 34) u98 98) u119 119),Z343⟩,⟨Z1360,Z4771,Z1360,Z1360⟩,⟨(R Z2183 u98 98),Z5645,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2996,(R (R Z6544 u34 34) u98 98),Z2996,Z2996⟩⟩,⟨⟨(R Z643 u9 9),Z4013,(R (R (R Z7765 u34 34) u98 98) u119 119),(R Z643 u9 9)⟩,⟨(R u32 Z1520 32),Z5070,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2332,Z5776,Z2332,Z2332⟩,⟨(R Z3153 u117 117),Z6951,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z929,Z4303,Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5271,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2476 112),Z6042,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3352,(R Z7124 u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3651,Z7493,(R u1 Z195 1)⟩,⟨(R u32 Z1216 32),Z4641,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,Z5505,Z2030,Z2030⟩,⟨Z2803,Z6392,Z2803,Z2803⟩⟩,⟨⟨Z395,Z3842,(R (R Z7688 u34 34) u98 98),Z395⟩,⟨Z1401,Z4820,Z1401,Z1401⟩,⟨(R u75 Z2225 75),Z5686,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3035,(R Z6588 u119 119),Z3035,Z3035⟩⟩,⟨⟨(R Z697 u10 10),Z4091,(R Z7799 u119 119),(R Z697 u10 10)⟩,⟨(R u96 Z1558 96),Z5143,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z5805,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3207,Z6990,Z3207,Z3207⟩⟩,⟨⟨Z972,Z4379,Z972,Z972⟩,⟨Z1810,Z5308,Z1810,Z1810⟩,⟨(R u113 Z2509 113),Z6094,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3434,Z7145,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z284,Z3701,(R (R Z7528 u34 34) u98 98),Z284⟩,⟨(R Z1275 u9 9),Z4695,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2070 112),Z5557,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2921 113),Z6428,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3866,(R Z7708 u119 119),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z4880,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),Z5720,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3056,Z6648,Z3056,Z3056⟩⟩,⟨⟨(R u75 Z762 75),Z4179,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1600 96),Z5188,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),Z5829,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3258 u119 119),Z7025,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z1017,Z4449,Z1017,Z1017⟩,⟨(R (R Z1870 u68 68) u98 98),Z5362,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2628,Z6138,Z2628,Z2628⟩,⟨Z3493,(R (R Z7401 u34 34) u98 98),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,(R Z7440 u119 119),(R u65 Z23 65)⟩,⟨(R u85 Z1122 85),Z4551,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5394,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2676,(R (R Z6312 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨Z314,Z3763,Z7556,Z314⟩,⟨(R u74 Z1336 74),Z4727,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2136,Z5585,Z2136,Z2136⟩,⟨Z2978,Z6530,Z2978,Z2978⟩⟩,⟨⟨Z565,Z3975,(R (R Z7746 u34 34) u98 98),Z565⟩,⟨(R u85 Z1501 85),Z5056,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2312,Z5748,Z2312,Z2312⟩,⟨Z3119,Z6892,Z3119,Z3119⟩⟩,⟨⟨(R Z905 u50 50),Z4239,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1650 96),Z5255,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),Z5864,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3323,Z7094,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3614,(R Z7470 u119 119),(R u4 Z152 4)⟩,⟨Z1180,Z4619,Z1180,Z1180⟩,⟨Z2007,Z5453,Z2007,Z2007⟩,⟨(R u54 Z2754 54),(R (R Z6361 u34 34) u98 98),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R Z348 u69 69),Z3818,(R Z7601 u119 119),(R Z348 u69 69)⟩,⟨(R Z1381 u11 11),Z4776,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2200,Z5651,Z2200,Z2200⟩,⟨Z3005,(R (R (R Z6556 u34 34) u98 98) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z654,Z4027,Z7770,Z654⟩,⟨(R u32 Z1530 32),Z5083,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2336,Z5782,Z2336,Z2336⟩,⟨Z3158,Z6957,Z3158,Z3158⟩⟩,⟨⟨(R Z933 u81 81),Z4333,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1765,Z5283,Z1765,Z1765⟩,⟨(R u112 Z2480 112),Z6050,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3375,(R (R Z7130 u34 34) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3661,Z7499,(R u1 Z207 1)⟩,⟨(R u96 Z1229 96),Z4647,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z5524,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2810 u51 51),Z6406,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z404 u68 68),Z3854,(R (R (R Z7693 u34 34) u98 98) u119 119),(R Z404 u68 68)⟩,⟨(R u75 Z1406 75),Z4825,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2229,Z5696,Z2229,Z2229⟩,⟨Z3042,Z6600,Z3042,Z3042⟩⟩,⟨⟨Z707,Z4123,Z7806,Z707⟩,⟨Z1572,Z5147,Z1572,Z1572⟩,⟨(R u48 Z2360 48),Z5812,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3222,(R (R Z6995 u34 34) u98 98),Z3222,Z3222⟩⟩,⟨⟨(R Z983 u81 81),Z4391,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1815,Z5332,Z1815,Z1815⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6110,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3447,Z7150,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z288,Z3708,Z7532,Z288⟩,⟨Z1281,Z4701,Z1281,Z1281⟩,⟨(R u112 Z2076 112),Z5561,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2930 113),Z6440,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3870,Z7712,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1446 96),Z4902,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z5726,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3080,Z6668,Z3080,Z3080⟩⟩,⟨⟨(R u75 Z768 75),Z4187,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1604 96),Z5203,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),Z5833,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3262 u119 119),Z7068,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1030,Z4467,Z1030,Z1030⟩,⟨Z1896,Z5369,Z1896,Z1896⟩,⟨Z2648,Z6146,Z2648,Z2648⟩,⟨Z3500,Z7405,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3561,(R (R Z7447 u34 34) u98 98),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u85 Z1129 85),Z4579,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1977,Z5399,Z1977,Z1977⟩,⟨Z2680,Z6320,Z2680,Z2680⟩⟩,⟨⟨(R Z321 u3 3),Z3769,(R (R Z7578 u34 34) u98 98),(R Z321 u3 3)⟩,⟨Z1342,Z4739,Z1342,Z1342⟩,⟨(R Z2159 u10 10),Z5597,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2988,(R (R Z6535 u34 34) u98 98),Z2988,Z2988⟩⟩,⟨⟨(R u75 Z601 75),Z3987,(R (R Z7751 u34 34) u98 98),(R u75 Z601 75)⟩,⟨(R u85 Z1507 85),Z5060,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2316,Z5759,Z2316,Z2316⟩,⟨(R Z3126 u57 57),Z6899,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z920,Z4255,Z920,Z920⟩,⟨(R u96 Z1654 96),Z5261,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2461 48),Z5869,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3327,(R Z7103 u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3618,(R Z7475 u119 119),(R u4 Z158 4)⟩,⟨(R Z1199 u119 119),Z4627,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2018,Z5476,Z2018,Z2018⟩,⟨(R u54 (R Z2759 u50 50) 54),Z6366,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩⟩,⟨⟨Z353,Z3823,Z7610,Z353⟩,⟨(R u75 Z1389 75),Z4781,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R Z2211 u11 11),Z5669,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6564 u34 34) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4035,(R Z7778 u119 119),(R Z668 u69 69)⟩,⟨(R u32 Z1534 32),Z5114,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,Z5788,Z2341,Z2341⟩,⟨(R u54 Z3167 54),Z6963,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R Z958 u51 51),Z4349,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5289,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2484 112),(R (R Z6064 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3388,(R (R Z7135 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z258,Z3668,Z7514,Z258⟩,⟨(R u96 Z1238 96),Z4673,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z5537,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u54 Z2841 54),(R (R Z6411 u34 34) u98 98),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R u74 Z498 74),Z3858,Z7698,(R u74 Z498 74)⟩,⟨(R u32 Z1418 32),Z4859,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2233 75),Z5702,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3046,(R Z6616 u119 119),Z3046,Z3046⟩⟩,⟨⟨Z738,Z4148,(R Z7819 u119 119),Z738⟩,⟨(R u32 Z1576 32),Z5161,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),Z5816,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3226,(R (R Z7000 u34 34) u98 98),Z3226,Z3226⟩⟩,⟨⟨(R Z988 u81 81),Z4403,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1839 u34 34),Z5337,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R Z2574 u98 98) u118 118),Z6119,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3456,Z7155,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z293,Z3716,Z7538,Z293⟩,⟨(R Z1302 u81 81),Z4708,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2105 u9 9),Z5565,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u113 Z2937 113),Z6448,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u75 Z546 75),Z3875,(R Z7729 u119 119),(R u75 Z546 75)⟩,⟨(R u96 Z1456 96),Z4910,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),Z5731,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3099,(R Z6696 u119 119),Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4199,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1608 96),Z5225,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),Z5837,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7075,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1039 u68 68),Z4503,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5376,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6160,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3506,Z7410,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3574,(R (R Z7452 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z1154,Z4597,Z1154,Z1154⟩,⟨Z1990,Z5408,Z1990,Z1990⟩,⟨(R u49 Z2692 49),(R Z6334 u119 119),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z331,Z3793,(R (R Z7588 u34 34) u98 98),Z331⟩,⟨(R u74 Z1350 74),Z4758,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2168,Z5630,Z2168,Z2168⟩,⟨Z2992,(R (R Z6540 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z627,Z3999,(R (R Z7756 u34 34) u98 98),Z627⟩,⟨Z1511,Z5066,Z1511,Z1511⟩,⟨Z2328,Z5765,Z2328,Z2328⟩,⟨Z3141,(R (R Z6936 u34 34) u98 98),Z3141,Z3141⟩⟩,⟨⟨Z925,Z4287,Z925,Z925⟩,⟨(R u96 Z1658 96),Z5265,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),Z5882,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3335,(R (R Z7118 u34 34) u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3644,(R Z7485 u119 119),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u32 Z1209 32),Z4632,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2026 u119 119),Z5483,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2796,Z6374,Z2796,Z2796⟩⟩,⟨⟨(R u4 Z360 4),Z3829,(R Z7627 u119 119),(R u4 Z360 4)⟩,⟨Z1397,Z4794,Z1397,Z1397⟩,⟨Z2218,Z5681,Z2218,Z2218⟩,⟨Z3028,Z6576,Z3028,Z3028⟩⟩,⟨⟨Z680,Z4045,(R Z7792 u119 119),Z680⟩,⟨(R u96 Z1548 96),Z5132,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,Z5794,Z2345,Z2345⟩,⟨Z3190,(R (R Z6982 u34 34) u98 98),Z3190,Z3190⟩⟩,⟨⟨Z967,Z4361,Z967,Z967⟩,⟨Z1798,Z5303,Z1798,Z1798⟩,⟨(R u49 Z2501 49),Z6076,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3395,Z7139,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z267,Z3684,(R (R Z7523 u34 34) u98 98),Z267⟩,⟨(R u96 Z1245 96),Z4683,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z5547,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6420,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R u74 Z502 74),Z3862,Z7703,(R u74 Z502 74)⟩,⟨(R u32 Z1425 32),Z4874,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z5707,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3050,Z6632,Z3050,Z3050⟩⟩,⟨⟨(R Z747 u11 11),Z4167,(R Z7839 u119 119),(R Z747 u11 11)⟩,⟨(R u32 Z1580 32),Z5183,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),Z5825,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3235,Z7009,Z3235,Z3235⟩⟩,⟨⟨(R u4 Z999 4),Z4413,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5357,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u113 Z2615 113),(R (R Z6130 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3467,(R Z7169 u119 119),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3733,Z7544,(R Z297 u69 69)⟩,⟨Z1307,Z4713,Z1307,Z1307⟩,⟨Z2110,Z5573,Z2110,Z2110⟩,⟨Z2958,Z6500,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z556 75),Z3880,(R (R (R Z7737 u34 34) u98 98) u119 119),(R u75 Z556 75)⟩,⟨Z1473,Z4947,Z1473,Z1473⟩,⟨(R u112 Z2281 112),Z5740,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3104,Z6704,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4216,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5231,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),Z5855,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7085 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4523,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u54 Z1927 54),Z5383,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2668,Z6168,Z2668,Z2668⟩,⟨Z3528,Z7416,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3540,Z7422,(R u1 Z14 1)⟩,⟨(R u54 Z1113 54),Z4539,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1959,Z5391,Z1959,Z1959⟩,⟨Z2673,Z6306,Z2673,Z2673⟩⟩,⟨⟨Z308,Z3760,(R Z7553 u119 119),Z308⟩,⟨(R Z1330 u10 10),Z4720,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2133 u73 73),Z5582,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6520 u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3886,(R (R Z7742 u34 34) u98 98),(R u75 (R Z561 u73 73) 75)⟩,⟨(R Z1490 u21 21),Z5028,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2303,Z5745,Z2303,Z2303⟩,⟨Z3113,Z6888,Z3113,Z3113⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4233,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1647 96),Z5242,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),Z5860,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3320,(R Z7091 u119 119),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3589,Z7460,(R u75 (R u65 Z128 65) 75)⟩,⟨(R Z1170 u21 21),Z4613,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1999,Z5414,Z1999,Z1999⟩,⟨(R u54 Z2748 54),Z6352,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z345,Z3811,(R (R Z7594 u34 34) u98 98),Z345⟩,⟨Z1369,Z4772,Z1369,Z1369⟩,⟨Z2189,Z5646,Z2189,Z2189⟩,⟨Z2997,(R (R Z6546 u34 34) u98 98),Z2997,Z2997⟩⟩,⟨⟨(R Z644 u9 9),Z4017,(R (R Z7767 u34 34) u98 98),(R Z644 u9 9)⟩,⟨(R u32 Z1521 32),Z5071,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2333,Z5778,Z2333,Z2333⟩,⟨(R Z3155 u117 117),Z6953,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z930 u81 81),Z4311,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5272,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2477 112),Z6044,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3357,Z7127,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3652,Z7494,(R u1 Z199 1)⟩,⟨(R u32 Z1218 32),Z4643,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z5506,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2807,Z6396,Z2807,Z2807⟩⟩,⟨⟨(R Z400 u68 68),Z3847,(R (R Z7689 u34 34) u98 98),(R Z400 u68 68)⟩,⟨(R u75 Z1402 75),Z4822,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2226,Z5692,Z2226,Z2226⟩,⟨Z3037,Z6592,Z3037,Z3037⟩⟩,⟨⟨(R u74 Z702 74),Z4101,Z7800,(R u74 Z702 74)⟩,⟨(R u96 Z1559 96),Z5144,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z5807,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3208 u118 118),(R (R Z6992 u34 34) u98 98),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z979,Z4383,Z979,Z979⟩,⟨Z1812,Z5309,Z1812,Z1812⟩,⟨(R u113 Z2512 113),Z6096,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3437,Z7146,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z285,Z3703,(R (R Z7529 u34 34) u98 98),Z285⟩,⟨(R (R Z1278 u9 9) u57 57),Z4696,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),Z5558,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),(R Z6433 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3867,Z7709,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z4882,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z5721,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3075,Z6652,Z3075,Z3075⟩⟩,⟨⟨(R u75 Z763 75),Z4181,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1601 96),Z5189,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),Z5830,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3259 u119 119),Z7026,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z1019,Z4455,Z1019,Z1019⟩,⟨Z1871,Z5363,Z1871,Z1871⟩,⟨Z2645,Z6140,Z2645,Z2645⟩,⟨Z3495,Z7402,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3557,(R (R Z7444 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u85 Z1124 85),Z4559,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1974 u118 118),Z5395,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2677,Z6314,Z2677,Z2677⟩⟩,⟨⟨Z315,Z3764,(R Z7562 u119 119),Z315⟩,⟨Z1338,Z4729,Z1338,Z1338⟩,⟨Z2139,Z5586,Z2139,Z2139⟩,⟨Z2984,Z6532,Z2984,Z2984⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3979,(R (R Z7747 u34 34) u98 98),(R (R Z588 u10 10) u11 11)⟩,⟨Z1502,Z5057,Z1502,Z1502⟩,⟨Z2313,Z5752,Z2313,Z2313⟩,⟨Z3120,Z6894,Z3120,Z3120⟩⟩,⟨⟨(R Z906 u50 50),Z4243,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1651 96),Z5257,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),Z5866,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3324,(R (R Z7097 u34 34) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3615,Z7471,(R u4 Z153 4)⟩,⟨(R u85 Z1185 85),Z4620,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2010,Z5459,Z2010,Z2010⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z6362 u34 34) u98 98),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩⟩,⟨⟨(R Z349 u69 69),Z3820,Z7605,(R Z349 u69 69)⟩,⟨Z1382,Z4778,Z1382,Z1382⟩,⟨Z2201,Z5658,Z2201,Z2201⟩,⟨Z3006,(R (R Z6560 u34 34) u98 98),Z3006,Z3006⟩⟩,⟨⟨Z660,Z4029,(R Z7772 u119 119),Z660⟩,⟨(R u32 Z1531 32),Z5092,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z5784,Z2338,Z2338⟩,⟨(R u54 Z3163 54),Z6958,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R Z934 u81 81),Z4335,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1770,Z5284,Z1770,Z1770⟩,⟨(R u112 Z2481 112),Z6051,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3380,(R (R Z7131 u34 34) u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3663,Z7500,(R u1 Z212 1)⟩,⟨(R u96 Z1232 96),Z4648,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),Z5526,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2812 u51 51),Z6408,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R Z405 u68 68),Z3855,(R (R Z7695 u34 34) u98 98),(R Z405 u68 68)⟩,⟨Z1408,Z4846,Z1408,Z1408⟩,⟨(R u75 Z2230 75),Z5698,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3043,Z6602,Z3043,Z3043⟩⟩,⟨⟨(R u74 Z714 74),Z4124,(R Z7812 u119 119),(R u74 Z714 74)⟩,⟨(R u32 Z1573 32),Z5148,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),Z5813,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3223,(R (R (R Z6997 u34 34) u98 98) u119 119),Z3223,Z3223⟩⟩,⟨⟨(R Z984 u81 81),Z4395,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1817,Z5334,Z1817,Z1817⟩,⟨(R u113 Z2550 113),Z6112,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3449,Z7151,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z289,Z3712,Z7533,Z289⟩,⟨Z1287,Z4703,Z1287,Z1287⟩,⟨Z2079,Z5562,Z2079,Z2079⟩,⟨(R u113 Z2933 113),Z6442,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 Z543 75),Z3871,(R Z7714 u119 119),(R u75 Z543 75)⟩,⟨(R u96 Z1450 96),Z4903,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),Z5727,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3081,Z6670,Z3081,Z3081⟩⟩,⟨⟨Z774,Z4191,Z774,Z774⟩,⟨(R u96 Z1605 96),Z5205,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),Z5834,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3264,Z7069,Z3264,Z3264⟩⟩,⟨⟨(R Z1036 u68 68),Z4481,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1897,Z5370,Z1897,Z1897⟩,⟨(R (R Z2649 u50 50) u51 51),Z6148,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3501,(R Z7407 u119 119),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3564,(R (R (R Z7449 u34 34) u98 98) u119 119),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1138,Z4583,Z1138,Z1138⟩,⟨Z1981,Z5404,Z1981,Z1981⟩,⟨(R u54 (R u49 Z2682 49) 54),Z6322,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩⟩,⟨⟨(R Z322 u3 3),Z3771,Z7580,(R Z322 u3 3)⟩,⟨(R u74 Z1343 74),Z4751,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5603,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2989,(R (R Z6536 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨Z618,Z3991,(R (R Z7752 u34 34) u98 98),Z618⟩,⟨Z1508,Z5061,Z1508,Z1508⟩,⟨Z2318,Z5760,Z2318,Z2318⟩,⟨(R Z3127 u57 57),Z6932,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z921,Z4259,Z921,Z921⟩,⟨(R u96 Z1655 96),Z5262,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),Z5870,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3328,Z7104,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3619,Z7477,(R u4 Z159 4)⟩,⟨Z1201,Z4628,Z1201,Z1201⟩,⟨Z2021,Z5478,Z2021,Z2021⟩,⟨Z2789,Z6368,Z2789,Z2789⟩⟩,⟨⟨(R u4 Z354 4),Z3824,Z7611,(R u4 Z354 4)⟩,⟨Z1390,Z4782,Z1390,Z1390⟩,⟨(R Z2212 u11 11),Z5671,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6566 u34 34) u98 98),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4039,Z7781,(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5116,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,Z5789,Z2342,Z2342⟩,⟨(R u54 Z3175 54),Z6964,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4351,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5291,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2485 112),Z6066,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3390,(R (R Z7136 u34 34) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z261,Z3670,Z7516,Z261⟩,⟨(R u96 Z1241 96),Z4675,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z5540,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u54 Z2843 54),(R (R Z6412 u34 34) u98 98),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u74 Z499 74),Z3859,Z7699,(R u74 Z499 74)⟩,⟨(R u32 Z1419 32),Z4860,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2235 75),Z5704,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3047,Z6620,Z3047,Z3047⟩⟩,⟨⟨Z739,Z4152,(R Z7827 u119 119),Z739⟩,⟨(R u32 Z1577 32),Z5164,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),Z5819,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3228,Z7001,Z3228,Z3228⟩⟩,⟨⟨Z989,Z4405,Z989,Z989⟩,⟨Z1850,Z5338,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6120,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3460,(R Z7159 u119 119),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3719,Z7539,(R Z294 u69 69)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4709,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5568,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 Z2939 113),(R (R Z6494 u34 34) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u75 Z547 75),Z3877,(R (R Z7733 u34 34) u98 98),(R u75 Z547 75)⟩,⟨(R u96 Z1457 96),Z4916,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),Z5733,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3100,(R Z6698 u119 119),Z3100,Z3100⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4211,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1624,Z5227,Z1624,Z1624⟩,⟨(R u48 Z2408 48),Z5849,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7078 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1040 u68 68),Z4507,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5378,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2661,Z6162,Z2661,Z2661⟩,⟨Z3510,(R (R Z7413 u34 34) u98 98),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3575,Z7454,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1165,Z4601,Z1165,Z1165⟩,⟨Z1992,Z5409,Z1992,Z1992⟩,⟨(R u49 Z2693 49),(R Z6336 u119 119),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z332,Z3794,(R (R Z7589 u34 34) u98 98),Z332⟩,⟨Z1351,Z4763,Z1351,Z1351⟩,⟨(R u74 Z2169 74),Z5631,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2993,(R (R Z6541 u34 34) u98 98),Z2993,Z2993⟩⟩,⟨⟨Z628,Z4003,(R (R Z7757 u34 34) u98 98),Z628⟩,⟨(R u85 Z1512 85),Z5067,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2329,Z5766,Z2329,Z2329⟩,⟨Z3147,Z6939,Z3147,Z3147⟩⟩,⟨⟨Z926,Z4291,Z926,Z926⟩,⟨Z1659,Z5266,Z1659,Z1659⟩,⟨(R u112 Z2473 112),(R (R Z5914 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3337,Z7119,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3645,Z7490,(R u4 (R Z163 u3 3) 4)⟩,⟨(R u32 Z1210 32),Z4633,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2027 u119 119),Z5499,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2797,Z6376,Z2797,Z2797⟩⟩,⟨⟨(R u4 Z372 4),Z3830,(R Z7628 u119 119),(R u4 Z372 4)⟩,⟨(R u75 Z1398 75),Z4796,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u75 Z2219 75),Z5683,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3031,Z6580,Z3031,Z3031⟩⟩,⟨⟨(R Z692 u10 10),Z4047,(R Z7793 u119 119),(R Z692 u10 10)⟩,⟨(R u96 Z1549 96),Z5137,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2346,Z5798,Z2346,Z2346⟩,⟨Z3191,Z6984,Z3191,Z3191⟩⟩,⟨⟨Z968,Z4363,Z968,Z968⟩,⟨Z1799,Z5304,Z1799,Z1799⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6080,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3397,(R Z7141 u119 119),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z268,Z3686,(R (R Z7524 u34 34) u98 98),Z268⟩,⟨(R u96 Z1247 96),Z4687,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z5548,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6422,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R u74 Z503 74),Z3863,Z7704,(R u74 Z503 74)⟩,⟨(R u32 Z1426 32),Z4875,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z5712,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3051,(R Z6638 u119 119),Z3051,Z3051⟩⟩,⟨⟨Z748,Z4169,(R Z7850 u119 119),Z748⟩,⟨(R u32 Z1581 32),Z5184,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),Z5826,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3236,Z7010,Z3236,Z3236⟩⟩,⟨⟨(R u4 Z1005 4),Z4415,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5358,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u113 Z2616 113),(R (R Z6132 u34 34) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3488,Z7170,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3741,Z7545,(R Z298 u69 69)⟩,⟨Z1309,Z4715,Z1309,Z1309⟩,⟨Z2115,Z5574,Z2115,Z2115⟩,⟨Z2959,Z6502,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z557 75),Z3881,(R (R Z7738 u34 34) u98 98),(R u75 Z557 75)⟩,⟨Z1479,Z4971,Z1479,Z1479⟩,⟨(R u112 Z2285 112),Z5741,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3105,Z6708,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4221,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5232,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z5856,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7086,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4531,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1928,Z5385,Z1928,Z1928⟩,⟨Z2669,Z6294,Z2669,Z2669⟩,⟨Z3531,Z7417,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41856 ok41856)
