import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s36770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 13288128524) (lf 57349)) (node (lf 270361) (lf 1144016570873266234) (lf 15972810794) (lf 270361)) (node (lf 1630279) (lf 8855274911780210950174) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 88520753315862) (lf 14966972575) (lf 14966972575))) (node (node (lf 2885804043) (lf 3391835) (lf 108861181181966) (lf 2885804043)) (node (lf 12617908397) (lf 9371648630159615164432) (lf 9076843030437243453514) (lf 12617908397)) (node (lf 42336231399437) (lf 9371864818334892130348) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 141300398063658) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 819744752043212816) (lf 747680004066017302) (lf 46732801155093)) (node (lf 101717107859607) (lf 7527046284777389129752) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855378520966094717072) (lf 9372026969911710318676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139654621749430) (lf 74769206706184) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 50029859676187) (lf 918826693899681832) (lf 91266713174052) (lf 50029859676187)) (node (lf 1564735) (lf 7895990175650529263644) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 107756703195148) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 9076680864566774104072) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 1107996566926999564) (lf 2483200005)) (node (lf 25841275035655) (lf 963883580894396494) (lf 1071984262045827114) (lf 25841275035655)) (node (lf 44535120453701) (lf 9298140884738121613342) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826977) (lf 1044923634571608090) (lf 1826977) (lf 1826977))) (node (node (lf 80999653353768227677749252) (lf 3244397) (lf 9076689875064563744782) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 6715389541134645952528) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 9150666020136072118318) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788374734) (lf 17248600134) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 954862087519248516) (lf 810737553325326360) (lf 10066673686) (lf 954862087519248516)) (node (lf 3825639465) (lf 7527091320773662916632) (lf 3825639465) (lf 3825639465)) (node (lf 14564368581) (lf 141302814277665) (lf 14564368581) (lf 14564368581)) (node (lf 1153058410315055288) (lf 639585921125171208) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 981871590655615114) (lf 963864889196724268) (lf 909834881834975268) (lf 981871590655615114)) (node (lf 12819292319) (lf 8043681221830785957916) (lf 12819292319) (lf 12819292319)) (node (lf 1827035) (lf 1157506477624295438) (lf 1827035) (lf 1827035)) (node (lf 3260685) (lf 9529573388) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 82472901722126) (lf 4765048839)) (node (lf 89464347826477860678582308) (lf 1135039058432458864) (lf 130855172161606) (lf 89464347826477860678582308)) (node (lf 128107668906183) (lf 8043681228427855724584) (lf 128107668906183) (lf 128107668906183)) (node (lf 15571132612) (lf 141300398063652) (lf 15571132612) (lf 15571132612))) (node (node (lf 96217938927759) (lf 3252619) (lf 882786895388770324) (lf 96217938927759)) (node (lf 3288702993) (lf 9371864802941729341456) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717199) (lf 8043681238323460374586) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731804368) (lf 1157555959272161348) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 118208171548823) (lf 810737553593761820) (lf 8560172038198548529174) (lf 118208171548823)) (node (lf 9150418326558640242840) (lf 6862900449926877265948) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384967) (lf 10805641224) (lf 14564384967) (lf 14564384967)) (node (lf 68727329366077) (lf 747672307484622856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 846764701413228692) (lf 1116988376039227438) (lf 135247849947172) (lf 846764701413228692)) (node (lf 1564849) (lf 7895963155152276619294) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 909815644944941070) (lf 6241755165) (lf 6241755165)) (node (lf 3326229) (lf 10334978060) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110512261111941) (lf 3195211) (lf 78072573624334) (lf 110512261111941)) (node (lf 10994520702001000833034) (lf 9297843639466133225488) (lf 135255903092846) (lf 10994520702001000833034)) (node (lf 1486230763086635018) (lf 9297942734051098345516) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1117024664621449416) (lf 17248337958) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 44531361898505) (lf 3506557) (lf 127553281785876) (lf 44531361898505)) (node (lf 1482805) (lf 7822131139562495524888) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 8855419050058031251528) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 1157555959674814538) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210760) (lf 837759151492251678) (lf 84670180311066) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 7895963154052764991516) (lf 4094074909) (lf 4094074909)) (node (lf 5973401685) (lf 141296773742604) (lf 5973401685) (lf 5973401685)) (node (lf 17114718399) (lf 9076545756577952743432) (lf 17114718399) (lf 17114718399))) (node (node (lf 86441664369572614550798358) (lf 918834390481076278) (lf 7305793449980110340134) (lf 86441664369572614550798358)) (node (lf 42336097181701) (lf 7822203200455068467230) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087583) (lf 10805739540) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 91262283989004) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3408169) (lf 15972810764) (lf 1138821)) (node (lf 1319065) (lf 1080973872671359048) (lf 909834881834975274) (lf 1319065)) (node (lf 1468220762757857351) (lf 8043681222930297585694) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778321) (lf 88521021095962) (lf 778321) (lf 778321))) (node (node (lf 5033517067) (lf 3375457) (lf 130851414065166) (lf 5033517067)) (node (lf 12617908397) (lf 6641539514444890226704) (lf 9076870068527682142312) (lf 12617908397)) (node (lf 100344827939109294114897932) (lf 9150548925446248644652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438094895) (lf 141302814277674) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10182981059645553156100) (lf 927831143100301328) (lf 891795194289356822) (lf 10182981059645553156100)) (node (lf 135801968320663) (lf 8043555118842196099096) (lf 135801968320663) (lf 135801968320663)) (node (lf 1753300) (lf 9372081014206750490710) (lf 1753300) (lf 1753300)) (node (lf 66528440393833) (lf 909801896485683208) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10404368998033204142090) (lf 981877088682983464) (lf 108856349114404) (lf 10404368998033204142090)) (node (lf 8523341883) (lf 7527082315773431414812) (lf 8523341883) (lf 8523341883)) (node (lf 9150562459341049888920) (lf 108862456250380) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3326211) (lf 8781541966586139164680) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 7785512972) (lf 13221568645)) (node (lf 100617059377319) (lf 1144027565989544014) (lf 1108016358136594474) (lf 100617059377319)) (node (lf 57729259986953) (lf 9372080983420424912926) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 1071945232335880218) (lf 1810593) (lf 1810593))) (node (node (lf 17043571204103) (lf 3211631) (lf 8781695092272004923406) (lf 17043571204103)) (node (lf 855780697969049742) (lf 7895981161854204739600) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929432590) (lf 7896026217641687826484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696787118) (lf 17248878696) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 47830836387863) (lf 927831143637172248) (lf 82470620184598) (lf 47830836387863)) (node (lf 8120639529) (lf 7600896311467144855576) (lf 8120639529) (lf 8120639529)) (node (lf 14295802005) (lf 1157503178686709768) (lf 14295802005) (lf 14295802005)) (node (lf 17114833115) (lf 6124985639985762959368) (lf 17114833115) (lf 17114833115))) (node (node (lf 1286173) (lf 1135001675037114412) (lf 1107993268392067108) (lf 1286173)) (node (lf 17114325151) (lf 9298077833243826683932) (lf 17114325151) (lf 17114325151)) (node (lf 1794251) (lf 88520215789582) (lf 1794251) (lf 1794251)) (node (lf 3244303) (lf 78072573444108) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 8781325797102559870990) (lf 22541666230281)) (node (lf 101716168335497) (lf 1144052854756982908) (lf 13556875338) (lf 101716168335497)) (node (lf 114912455598217) (lf 8855364989270316662824) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 111061479538724) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955787) (lf 3424633) (lf 91269397528596) (lf 113810124955787)) (node (lf 7583703057) (lf 6346382606463792283672) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491791) (lf 8043708259921224646714) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153054011328954544) (lf 909835987185123398) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 117658348617879) (lf 927831143905607708) (lf 909809595886157846) (lf 117658348617879)) (node (lf 1414164371881812010) (lf 7822131141761518780444) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 119311441649815) (lf 909815644542287880) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792886373586534460) (lf 891787497707962376) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282853224596) (lf 900818892459933748) (lf 891803990382428198) (lf 990895282853224596)) (node (lf 1548465) (lf 7379472335485979164702) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 1071934784021995534) (lf 16980353243) (lf 16980353243)) (node (lf 3375385) (lf 1044919782924828684) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261243017) (lf 3490125) (lf 91268994875406) (lf 110512261243017)) (node (lf 1417261) (lf 6420169578360718196752) (lf 1107993268392394820) (lf 1417261)) (node (lf 129207314784459) (lf 8855247897879028072492) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621220008) (lf 891803996489564198) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 97316511015049) (lf 3408255) (lf 135249863294996) (lf 97316511015049)) (node (lf 93091568025198314593222676) (lf 9150296712871999160344) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436416017) (lf 8855365009061525962828) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 1157560357721391178) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119307280507029) (lf 954852741804097566) (lf 127553684439066) (lf 119307280507029)) (node (lf 8389107741) (lf 7527046286976412385308) (lf 8389107741) (lf 8389107741)) (node (lf 5973385289) (lf 82465586855948) (lf 5973385289) (lf 5973385289)) (node (lf 1056895) (lf 1044909887320309768) (lf 1056895) (lf 1056895))) (node (node (lf 105014032031895) (lf 981884785264377910) (lf 9076689888258703278118) (lf 105014032031895)) (node (lf 117111747322053) (lf 6715425577628246376478) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 1157552657516003348) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 1044926379994693644) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1089541) (lf 3522857) (lf 107759387836428) (lf 1089541)) (node (lf 24741763391493) (lf 927853684363739212) (lf 1044943972181000234) (lf 24741763391493)) (node (lf 1468220762757849094) (lf 9298077834343338311710) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1056857) (lf 10805788698) (lf 1056857) (lf 1056857))) (node (node (lf 111061010333835) (lf 3490145) (lf 882783599538503694) (lf 111061010333835)) (node (lf 34637770743847) (lf 7600770206279531741200) (lf 34637770743847) (lf 34637770743847)) (node (lf 990906280989769924) (lf 9298276000423524368428) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1648386740299874350) (lf 17247928362) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 117108257235077) (lf 1116982327450206224) (lf 1107967979624366102) (lf 117108257235077)) (node (lf 1107986675685179542) (lf 7379481339386699038744) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 64327403610181) (lf 9372081016405773746266) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445145505848) (lf 5460875831733246869512) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120407194837147) (lf 1144006675268616232) (lf 13288128548) (lf 120407194837147)) (node (lf 4228243487) (lf 7379535384781250838556) (lf 4228243487) (lf 4228243487)) (node (lf 1558297154291458074) (lf 141302814277644) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3482023) (lf 8781695088973470040072) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 81373390077966) (lf 1543577607)) (node (lf 1384489) (lf 1144030864524427348) (lf 127556503011396) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 7822230227550390878248) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105553) (lf 91270269943844) (lf 2105553) (lf 2105553))) (node (node (lf 43433863553039) (lf 3342703) (lf 9076870019049658892302) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 9371720687753653223440) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 9372080995515052818484) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991999184944) (lf 17248927854) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 47832447049751) (lf 1080953530968047640) (lf 108861718052886) (lf 47832447049751)) (node (lf 12416639129) (lf 7896134288639582126104) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 725164211529007112) (lf 1761367) (lf 1761367)) (node (lf 17114554555) (lf 6124994647185017716744) (lf 17114554555) (lf 17114554555))) (node (node (lf 51131384569877) (lf 837765199141748782) (lf 1107994367903711268) (lf 51131384569877)) (node (lf 516129) (lf 9298140883638609985564) (lf 516129) (lf 516129)) (node (lf 1810525) (lf 141296773971982) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 9932275724) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79790579942186610048679940) (lf 3293511) (lf 7231817309306648477710) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 6346364587667236257808) (lf 15570141288) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 8855419032465845207080) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 7248052257) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 927837190414786698) (lf 3539321) (lf 9932455956) (lf 927837190414786698)) (node (lf 16174686383) (lf 6198817661073102192664) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 9371927876426256826426) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121131061) (lf 141300532609094) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 1116982328255512604) (lf 10335059994) (lf 1253401)) (node (lf 12819325083) (lf 9150296715071022415900) (lf 12819325083) (lf 12819325083)) (node (lf 16577650887) (lf 1157552656710696968) (lf 16577650887) (lf 16577650887)) (node (lf 14093889002893308969022) (lf 1107960283042971656) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 52228882915351) (lf 963869287243235380) (lf 107763280150566) (lf 52228882915351)) (node (lf 1515681) (lf 7895981169550786134046) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 141296774578190) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 107756703219724) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294652502148) (lf 3539279) (lf 747675610717143054) (lf 900812294652502148)) (node (lf 59926403964965) (lf 7379400270195359711248) (lf 909835984165224518) (lf 59926403964965)) (node (lf 1053962173398221003) (lf 8043618180232095678508) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727060930637) (lf 141298385125414) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 792721505079378056) (lf 3539327) (lf 9076680871163843870740) (lf 792721505079378056)) (node (lf 12349513876) (lf 6715371531134182948888) (lf 12349513876) (lf 12349513876)) (node (lf 16174948559) (lf 9372026965513663807564) (lf 16174948559) (lf 16174948559)) (node (lf 7986667575) (lf 1157560359734657128) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094446217) (lf 1134996726899245086) (lf 135250265948186) (lf 101715094446217)) (node (lf 16980091067) (lf 8043555121041219354652) (lf 16980091067) (lf 16980091067)) (node (lf 5973286937) (lf 141297579147276) (lf 5973286937) (lf 5973286937)) (node (lf 2105599) (lf 127552476479496) (lf 2105599) (lf 2105599))) (node (node (lf 7010483411371519295630) (lf 1144014371850010678) (lf 91267250618406) (lf 7010483411371519295630)) (node (lf 117111478853765) (lf 7600878300367170224158) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070935) (lf 141297310842902) (lf 14967070935) (lf 14967070935)) (node (lf 3522847) (lf 344076) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 4630585349) (lf 3309867) (lf 108858899480588) (lf 4630585349)) (node (lf 1315079681179164676) (lf 1080976071694614604) (lf 1107994367903711274) (lf 1315079681179164676)) (node (lf 13826064583) (lf 9298086841542593069086) (lf 13826064583) (lf 13826064583)) (node (lf 1827037) (lf 891801247240732698) (lf 1827037) (lf 1827037))) (node (node (lf 24740957921293) (lf 3211625) (lf 8560181040999756775438) (lf 24740957921293)) (node (lf 61026049810447) (lf 9297870661063897497616) (lf 61026049810447) (lf 61026049810447)) (node (lf 120960239378628) (lf 8855364992568851546158) (lf 120960239378628) (lf 120960239378628)) (node (lf 132507191861423) (lf 13154656324) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 810733705035423876) (lf 734173610880778264) (lf 7453232285785140805654) (lf 810733705035423876)) (node (lf 3825655861) (lf 6715425574329711493144) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 9372081032898448162936) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775325369) (lf 78074452492296) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102815008776331) (lf 900814494413422636) (lf 15972810788) (lf 102815008776331)) (node (lf 12819325103) (lf 8855274910680699322396) (lf 12819325103) (lf 12819325103)) (node (lf 1810651) (lf 10805477388) (lf 1810651) (lf 1810651)) (node (lf 3211529) (lf 693632409685573644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 9076464695083194810382) (lf 2617368583)) (node (lf 57727112241189) (lf 1135024764781297750) (lf 135253084520516) (lf 57727112241189)) (node (lf 128106595147973) (lf 9150404808059149271080) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876131) (lf 294945) (lf 1876131) (lf 1876131))) (node (node (lf 81605370723245044522893318) (lf 3457393) (lf 84672327663636) (lf 81605370723245044522893318)) (node (lf 3288719401) (lf 8043618164838932889616) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717255) (lf 7896134305132256542774) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192074449) (lf 17248993398) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256777044238889312262) (lf 734173611149213724) (lf 130851950936086) (lf 10256777044238889312262)) (node (lf 16711622837) (lf 6198817663272125448220) (lf 16711622837) (lf 16711622837)) (node (lf 12617996333166656798742) (lf 747672307484598280) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 139654889947322) (lf 7453160220494521352200) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 103914386186389) (lf 954858789453594670) (lf 127550597431332) (lf 103914386186389)) (node (lf 401441) (lf 6346436652957855711262) (lf 401441) (lf 401441)) (node (lf 6241820749) (lf 882783596853862414) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 10066509836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92918464454789) (lf 3457353) (lf 78068144439310) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 7526956208386795044880) (lf 15972810860) (lf 1044936279962468488)) (node (lf 8560262142083443769480) (lf 9372080988917983051816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 17247928356) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9346855575561) (lf 3391869) (lf 1107966880112787476) (lf 9346855575561)) (node (lf 11879653521) (lf 6862900447727854010392) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 8855365006862502707272) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 141300532674630) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 48929945329673) (lf 774708756708950046) (lf 91269800181786) (lf 48929945329673)) (node (lf 4094124077) (lf 6641584557038233780252) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068439) (lf 141296371925000) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783983) (lf 7453232278088559411208) (lf 17114783983) (lf 17114783983))) (node (node (lf 34636696838159) (lf 1135006073083625524) (lf 11140956198) (lf 34636696838159)) (node (lf 2105505) (lf 6862972508620426952734) (lf 2105505) (lf 2105505)) (node (lf 1826911) (lf 88520618442772) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 7248052236) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1812045835) (lf 3539285) (lf 891790796242894862) (lf 1812045835)) (node (lf 59927477723149) (lf 7895909104260166680592) (lf 1071965570348187718) (lf 59927477723149)) (node (lf 1053962173398212746) (lf 8043699245025388494892) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1639378441600868428) (lf 344097) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 936845490254913672) (lf 756694357259911184) (lf 9076707892761608142868) (lf 936845490254913672)) (node (lf 31339772698647) (lf 8855193843688383250456) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432081) (lf 9150666037728258162766) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672183) (lf 141303217029230) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7969822190145161576584) (lf 810740302842593320) (lf 11140382756) (lf 7969822190145161576584)) (node (lf 12684992669) (lf 6862972507520915324956) (lf 12684992669) (lf 12684992669)) (node (lf 16711885015) (lf 91270269943820) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 135249057988616) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843072142) (lf 963872585778118714) (lf 13288128554) (lf 8191210140627843072142)) (node (lf 954875284611965060) (lf 7600896314765679738910) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14967038159) (lf 909809593067249686) (lf 14967038159) (lf 14967038159)) (node (lf 3309861) (lf 7248101388) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 13556596748) (lf 90117)) (node (lf 270353) (lf 918844286085726280) (lf 950314) (lf 270353)) (node (lf 47834058006599) (lf 9150422816960100646942) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 141297311449110) (lf 17114587295) (lf 17114587295))) (node (node (lf 5033287691) (lf 3539291) (lf 111060204470286) (lf 5033287691)) (node (lf 1441965) (lf 6198817656675055681552) (lf 1071967769371443274) (lf 1441965)) (node (lf 51132458688525) (lf 8855364991469339918380) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826572574799) (lf 108862456250410) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801187861) (lf 837759150552727568) (lf 82466190950422) (lf 46732801187861)) (node (lf 135802102669479) (lf 7600833261072361553944) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698602709) (lf 9372081013107238862932) (lf 14698602709) (lf 14698602709)) (node (lf 1144050661371592886) (lf 747672307484426248) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 50031738724379) (lf 927833893154439208) (lf 1071947978161569828) (lf 50031738724379)) (node (lf 4228341815) (lf 8043564128240474112028) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 107762944606220) (lf 16711885001) (lf 16711885001)) (node (lf 3260675) (lf 7453376393276635529224) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 127550597431308) (lf 4630683653)) (node (lf 1324083581899038726) (lf 1080977171206242382) (lf 127551134302250) (lf 1324083581899038726)) (node (lf 48933166964805) (lf 9371927861033094037534) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810649) (lf 1157552657918656538) (lf 1810649) (lf 1810649))) (node (node (lf 81000834017446539126980612) (lf 3309933) (lf 909805197302775822) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 6862963493724590800912) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197556239) (lf 9298239972726016966702) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788374702) (lf 13557309514) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1237015) (lf 819744752580083736) (lf 882787994900447254) (lf 1237015)) (node (lf 3825639449) (lf 7600878297068635340824) (lf 3825639449) (lf 3825639449)) (node (lf 14564368533) (lf 88519812939784) (lf 14564368533) (lf 14564368533)) (node (lf 9445854497302006923448) (lf 639585921662042120) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 981886983952629915) (lf 981879287706239020) (lf 1044942872669356068) (lf 981886983952629915)) (node (lf 17114325175) (lf 7600977378459460927516) (lf 17114325175) (lf 17114325175)) (node (lf 14967070875) (lf 1157507577135939598) (lf 14967070875) (lf 14967070875)) (node (lf 3293453) (lf 882783596853706764) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3195205) (lf 7305586271203111387150) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 1144046257687216240) (lf 13288505414) (lf 89464347826477860678582280)) (node (lf 119310502125705) (lf 9150485872852442087464) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 108856349065249) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3342711) (lf 1044916484390027284) (lf 113810124972175)) (node (lf 7583703085) (lf 9372026932528314974224) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491847) (lf 8043699252721969889338) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731804336) (lf 141300398456900) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 118209782161559) (lf 819744752848519196) (lf 8560181045397803286550) (lf 118209782161559)) (node (lf 1531963) (lf 7379409283991684235292) (lf 1531963) (lf 1531963)) (node (lf 16577667287) (lf 9127862280) (lf 16577667287) (lf 16577667287)) (node (lf 14020102025498824900668) (lf 74769609555976) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 990879889489084564) (lf 1135002774548742190) (lf 1108016358136594468) (lf 990879889489084564)) (node (lf 1564833) (lf 8043537107742221467678) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 1157552657113350158) (lf 8389369885) (lf 8389369885)) (node (lf 3211543) (lf 882790193923571724) (lf 3211543) (lf 3211543)))) (node (node (node (lf 92919001391241) (lf 3244363) (lf 1071934784022020110) (lf 92919001391241)) (node (lf 1342097980676988938) (lf 5829873768000938803216) (lf 16509747316) (lf 1342097980676988938)) (node (lf 1486237360156401674) (lf 9371729710346070769708) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1117024664621449384) (lf 882796790993436705) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 82209907429036952849072140) (lf 3539325) (lf 9932996628) (lf 82209907429036952849072140)) (node (lf 64325524299813) (lf 7895918115857467949080) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965261) (lf 9372026963314640552008) (lf 7583965261) (lf 7583965261)) (node (lf 8523817079) (lf 111058459639841) (lf 8523817079) (lf 8523817079))) (node (node (lf 84628054252200188107194376) (lf 900809546275553310) (lf 107762474844186) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 6641602571436743295004) (lf 8389107765) (lf 8389107765)) (node (lf 5973401673) (lf 81366075211788) (lf 5973401673) (lf 5973401673)) (node (lf 140204310388959) (lf 9127149576) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86441664369572614550798350) (lf 927841589735833654) (lf 8560172046994641551398) (lf 86441664369572614550798350)) (node (lf 1459208065542299652) (lf 8043564129339985739806) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376054863) (lf 9933168660) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 11140382732) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 950284) (lf 1335429)) (node (lf 1319057) (lf 1117002669690388552) (lf 107759387836458) (lf 1319057)) (node (lf 12027664488512367419398) (lf 7600977379558972555294) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 778273) (lf 88521021145114) (lf 778273) (lf 778273))) (node (node (lf 10403045515) (lf 3408225) (lf 9530408974) (lf 10403045515)) (node (lf 1433647) (lf 6862900443329807499280) (lf 1108016358136594540) (lf 1433647)) (node (lf 114912724082885) (lf 9150666019036560490540) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648386740367253582) (lf 17247862826) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 99516339658901) (lf 954852740864573456) (lf 1044917583901655062) (lf 99516339658901)) (node (lf 855785096552431766) (lf 8855211858086892765208) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1786068) (lf 9150666044325327929434) (lf 1786068) (lf 1786068)) (node (lf 66528440393817) (lf 1044909887320064008) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10404369013426501148682) (lf 1080956280485314600) (lf 127550328487972) (lf 10404369013426501148682)) (node (lf 4228309039) (lf 8855247889082935050268) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 141300532297740) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 8560199052099731406856) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 135247849947148) (lf 13221666949)) (node (lf 95668787273890) (lf 963886879429279828) (lf 135247850012714) (lf 95668787273890)) (node (lf 57729259970569) (lf 7527046293573482151976) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 1157555956453589018) (lf 1777873) (lf 1777873))) (node (node (lf 25839664226311) (lf 3244399) (lf 9076842997451894620174) (lf 25839664226311)) (node (lf 1071961176731410598) (lf 8043555114444149587984) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858300615) (lf 9371765743541136310324) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 1319020) (lf 1974385) (lf 1974385))) (node (node (lf 30238247673863) (lf 954852741401444376) (lf 1071939182068580374) (lf 30238247673863)) (node (lf 8120639513) (lf 7822257240352062128152) (lf 8120639513) (lf 8120639513)) (node (lf 119311307415701) (lf 725160912994074632) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114833083) (lf 81372987424776) (lf 17114833083) (lf 17114833083))) (node (node (lf 15944730714125) (lf 1144008874291871788) (lf 909835981346619428) (lf 15944730714125)) (node (lf 9371806279240076607646) (lf 8043735265026314502172) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14698504347) (lf 141296773922830) (lf 14698504347) (lf 14698504347)) (node (lf 3260687) (lf 1071934784021839884) (lf 3260687) (lf 3260687)))) (node (node (node (lf 40133852274697) (lf 3162439) (lf 9076473702282449567758) (lf 40133852274697)) (node (lf 128105521160359) (lf 5756068777307456864272) (lf 130855440597066) (lf 128105521160359)) (node (lf 119310502109321) (lf 9150512894450206359592) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 141300800765988) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198828687) (lf 3449251) (lf 7231871355800711905300) (lf 113811198828687)) (node (lf 11879702701) (lf 6862891440528599253016) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 8855419042361449857082) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 1157536168196784198) (lf 974965) (lf 974965))) (node (node (lf 117659959230615) (lf 954852741669879836) (lf 8781695096670051434518) (lf 117659959230615)) (node (lf 1414164371881811994) (lf 7895918118056491204636) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14967038151) (lf 1157536164036034568) (lf 14967038151) (lf 14967038151)) (node (lf 140754468700348) (lf 909801896485879816) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1302559) (lf 918833290969448500) (lf 91266713206822) (lf 1302559)) (node (lf 1548449) (lf 7527046288075924013086) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 1071945231530573838) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 84669643309068) (lf 3408153) (lf 3408153)))) (node (node (node (lf 756688309946753156) (lf 3359055) (lf 7305658328797149446158) (lf 756688309946753156)) (node (lf 26941055131685) (lf 6641530507245635469328) (lf 9076870048736472842308) (lf 26941055131685)) (node (lf 120410282221707) (lf 8855256905078282829868) (lf 120410282221707) (lf 120410282221707)) (node (lf 1958123) (lf 1044926379994693665) (lf 1958123) (lf 1958123))) (node (node (lf 114908697059465) (lf 3441023) (lf 7453367392674450538516) (lf 114908697059465)) (node (lf 103366442524820) (lf 9297870665461944008728) (lf 103366442524820) (lf 103366442524820)) (node (lf 7583965201) (lf 9298086866831360507980) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 141302814310504) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 101715094462601) (lf 963859941058854942) (lf 10335649818) (lf 101715094462601)) (node (lf 12685107381) (lf 7600833263271384809500) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 141297310679052) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 107761266884616) (lf 1056893) (lf 1056893))) (node (node (lf 122606218076311) (lf 1080963977066709046) (lf 1044926380263669798) (lf 122606218076311)) (node (lf 125907840344261) (lf 7896017198347805163550) (lf 125907840344261) (lf 125907840344261)) (node (lf 6375989279) (lf 141297177231380) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 91266713174028) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 872488965) (lf 3162411) (lf 1107993268392067084) (lf 872488965)) (node (lf 29139809902597) (lf 954875282128011340) (lf 108858899480618) (lf 29139809902597)) (node (lf 118211393167559) (lf 7896134291938117009438) (lf 118211393167559) (lf 118211393167559)) (node (lf 729121) (lf 10335821850) (lf 729121) (lf 729121))) (node (node (lf 24740152582155) (lf 3514795) (lf 8781532962685419290638) (lf 24740152582155)) (node (lf 25841409253391) (lf 7822131135164449013776) (lf 25841409253391) (lf 25841409253391)) (node (lf 114362968260804) (lf 9372080991117006307372) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507192090799) (lf 135250735710250) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136316053) (lf 1134996725959720976) (lf 747680004334469142) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 7527055291976643887128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 9298276037806919712880) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955257345633878072) (lf 5534662808028219293704) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 102814874558603) (lf 783720904101576748) (lf 13556596772) (lf 102814874558603)) (node (lf 8523341871) (lf 7600896313666168111132) (lf 8523341871) (lf 8523341871)) (node (lf 12765570287955624935450) (lf 7248027660) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3514795) (lf 9076842994153359736840) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 7231790287708884205582) (lf 2617319431)) (node (lf 26940786663461) (lf 981902377450422358) (lf 13154222148) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 7379517376979811090472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 141298384551972) (lf 1712289) (lf 1712289))) (node (node (lf 43433863667727) (lf 3375473) (lf 82473304375316) (lf 43433863667727)) (node (lf 1071961176664227982) (lf 7527055287578597376016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858267791) (lf 8043618185729653817398) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991998988336) (lf 1319028) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10256632915856673923078) (lf 1116982327987077144) (lf 111060741341206) (lf 10256632915856673923078)) (node (lf 16711622839) (lf 8855419023669752184856) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 74769206878216) (lf 48934106488855) (lf 48934106488855)) (node (lf 15772377275) (lf 82472499068936) (lf 15772377275) (lf 15772377275))) (node (node (lf 85837127663781805736280084) (lf 900815593925050414) (lf 111057922768932) (lf 85837127663781805736280084)) (node (lf 499745) (lf 9371927859933582409756) (lf 499745) (lf 499745)) (node (lf 6241869901) (lf 9529729038) (lf 6241869901) (lf 6241869901)) (node (lf 3440913) (lf 882786895388639244) (lf 3440913) (lf 3440913)))) (node (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 8781343811501069385742) (lf 79791760533807327459983364)) (node (lf 828759099802173576) (lf 6420151563962208682000) (lf 130857453863016) (lf 828759099802173576)) (node (lf 7969930299079227113608) (lf 9150566937645734903848) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 17247862820) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 927837191354318991) (lf 3187075) (lf 882786895388819476) (lf 927837191354318991)) (node (lf 11879686313) (lf 6346391613663047041048) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 9372026955618059157562) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566549) (lf 1071965570347876385) (lf 8389566549) (lf 8389566549))) (node (node (lf 13745439023113) (lf 1134996726765027356) (lf 891797393312612378) (lf 13745439023113)) (node (lf 104466222637210) (lf 9297870667660967264284) (lf 104466222637210) (lf 104466222637210)) (node (lf 14430036119) (lf 141296371859464) (lf 14430036119) (lf 14430036119)) (node (lf 14093889002893308837950) (lf 91268592222216) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 34636696870927) (lf 981883685752750132) (lf 108862791794726) (lf 34636696870927)) (node (lf 2105529) (lf 8043555122140730982430) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 1107974028549603342) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 108856349065228) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294652559497) (lf 3391829) (lf 8781397854696597929998) (lf 900812294652559497)) (node (lf 59926403964941) (lf 7526974222785304559632) (lf 1044943972449714246) (lf 59926403964941)) (node (lf 981897982156300426) (lf 7527172396562072010796) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727060930605) (lf 1071947978161569825) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 936836693155233928) (lf 734170311808974864) (lf 7453376399873705295892) (lf 936836693155233928)) (node (lf 12617949332) (lf 6862945483724127797272) (lf 12617949332) (lf 12617949332)) (node (lf 14027448465) (lf 9298276018015710412876) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 141303216980076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119307280490633) (lf 1144003926154002462) (lf 891797396399898650) (lf 119307280490633)) (node (lf 12685058221) (lf 8855211860285916020764) (lf 12685058221) (lf 12685058221)) (node (lf 8120901657) (lf 2416189452) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 9127690248) (lf 2105597) (lf 2105597))) (node (node (lf 8191075032088930599054) (lf 900822190994817082) (lf 1107976775717978150) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 8043600158137004769310) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070927) (lf 10805755926) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 107756703268876) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1409392645) (lf 3326251) (lf 1071965570347876364) (lf 1409392645)) (node (lf 1315079681447600132) (lf 1117004868713644108) (lf 111057922768938) (lf 1315079681447600132)) (node (lf 14362935495) (lf 8043744273325080887326) (lf 14362935495) (lf 14362935495)) (node (lf 1827033) (lf 891797397272313882) (lf 1827033) (lf 1827033))) (node (node (lf 42333143965709) (lf 3309929) (lf 891790798793261070) (lf 42333143965709)) (node (lf 61026049777679) (lf 7527028265980833103888) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 9150512897748741242926) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 13288128545) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954848893111279748) (lf 756694357796782104) (lf 8560036930209727168534) (lf 954848893111279748)) (node (lf 3825655849) (lf 6862999526919656341528) (lf 3825655849) (lf 3825655849)) (node (lf 12544200349672429617172) (lf 10805583884) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 136904835801273) (lf 7231763262812585050120) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407194820747) (lf 918828892922937388) (lf 950308) (lf 120407194820747)) (node (lf 12819325087) (lf 9150422815860589019164) (lf 12819325087) (lf 12819325087)) (node (lf 14832853147) (lf 17247928332) (lf 14832853147) (lf 14832853147)) (node (lf 3178765) (lf 78067741605900) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 675618011847245838) (lf 4764852231)) (node (lf 57727112241161) (lf 1144031964036055126) (lf 111063962566726) (lf 57727112241161)) (node (lf 110514274869385) (lf 8043618178033072422952) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 1318948) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 3482023) (lf 7305604288900155785236) (lf 87420906365067)) (node (lf 3288719377) (lf 7600977371862391160848) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 9150666024534118629430) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074417) (lf 909834887673495620) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517546408279848181766) (lf 756694358065217564) (lf 10067279894) (lf 84023517546408279848181766)) (node (lf 12416524441) (lf 6346391615862070296604) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822102) (lf 747686057956655112) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 138554170359994) (lf 8559964864919107715080) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 121506572230805) (lf 963865988708352046) (lf 1071984262045827108) (lf 121506572230805)) (node (lf 96718788214909369626001440) (lf 6641584558137745408030) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 1157532865903755278) (lf 8389369941) (lf 8389369941)) (node (lf 3178773) (lf 1071939182068416524) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110510650499205) (lf 3490121) (lf 9529753614) (lf 110510650499205)) (node (lf 1044936280432255112) (lf 7600743184681767469072) (lf 950380) (lf 1044936280432255112)) (node (lf 8560262142083443753096) (lf 7527055302971760164908) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 141303753916452) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 26939175854093) (lf 3416479) (lf 107762072190996) (lf 26939175854093)) (node (lf 16174686377) (lf 7379409281792660979736) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 9150512912042392404040) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 1157560357452955718) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 48932092846101) (lf 783715955963707422) (lf 10335109146) (lf 48932092846101)) (node (lf 4094124061) (lf 6862945485923151052828) (lf 4094124061) (lf 4094124061)) (node (lf 135804116066455) (lf 1157560353292206088) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783967) (lf 8560036922513145774088) (lf 17114783967) (lf 17114783967))) (node (node (lf 52228882882575) (lf 1144013272338382900) (lf 130853024677926) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 7379481342685233922078) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 88520618491924) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 130849265975308) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2885787659) (lf 3359063) (lf 78072573673486) (lf 2885787659)) (node (lf 90673421238059478307651596) (lf 8043483056850111528976) (lf 1107994367904022598) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 8855355984270085161004) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868396) (lf 1318954) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1220629) (lf 774708755769425936) (lf 1107966880113328148) (lf 1220629)) (node (lf 65424767508519) (lf 6641602569237720039448) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948553) (lf 9298239990318203011150) (lf 16174948553) (lf 16174948553)) (node (lf 136905775308983) (lf 1157560360137310318) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7969822190145161560200) (lf 819747502097350696) (lf 882796790993436708) (lf 7969822190145161560200)) (node (lf 16980091053) (lf 7379481341585722294300) (lf 16980091053) (lf 16980091053)) (node (lf 14564384921) (lf 10804871180) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 7453367386077380771848) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 1080966176089964602) (lf 13556596778) (lf 1318945)) (node (lf 1026932878649892996) (lf 7822257243650597011486) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 17114587351) (lf 1157552657650221078) (lf 17114587351) (lf 17114587351)) (node (lf 3326245) (lf 130849266024460) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 15570108428) (lf 90119)) (node (lf 1319071) (lf 927851485340483656) (lf 16509747242) (lf 1319071)) (node (lf 43435608825863) (lf 9297996769550045495326) (lf 43435608825863) (lf 43435608825863)) (node (lf 778333) (lf 1157560354231730198) (lf 778333) (lf 778333))) (node (node (lf 2885902347) (lf 3162463) (lf 127552879132686) (lf 2885902347)) (node (lf 12617908397) (lf 6346391609265000529936) (lf 9076870052035007725642) (lf 12617908397)) (node (lf 59928551710733) (lf 9298086849239174463532) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 141300532297770) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182836931263069331460) (lf 900809545336029200) (lf 10066624534) (lf 10182836931263069331460)) (node (lf 135802102669463) (lf 7822194189957278826520) (lf 135802102669463) (lf 135802102669463)) (node (lf 14631485652) (lf 9150666042126304673878) (lf 14631485652) (lf 14631485652)) (node (lf 136356019486902) (lf 9126903816) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 50031738740763) (lf 954855490918711336) (lf 1107976775717404708) (lf 50031738740763)) (node (lf 4228341807) (lf 8855220867485170778140) (lf 4228341807) (lf 4228341807)) (node (lf 14564270233) (lf 141300398063628) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 8560181037701221892104) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 1108013059601661964) (lf 4630814725)) (node (lf 1324087979945549830) (lf 1117005968225271886) (lf 1108013059601661994) (lf 1324087979945549830)) (node (lf 57729259987013) (lf 9298239963929923944478) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810641) (lf 84669643366426) (lf 1810641) (lf 1810641))) (node (node (lf 81000834017453136196747268) (lf 3342701) (lf 909805197839646734) (lf 81000834017453136196747268)) (node (lf 105015105872015) (lf 7527046280379342618640) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 9372062977818008420398) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913600174) (lf 17248632906) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 17044108140551) (lf 837759151089598488) (lf 909809593067323414) (lf 17044108140551)) (node (lf 8120639541) (lf 7379535382582227583000) (lf 8120639541) (lf 8120639541)) (node (lf 14832804037) (lf 141296371073032) (lf 14832804037) (lf 14832804037)) (node (lf 1153058409375531192) (lf 9076437670186895654920) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 981886983818403978) (lf 1080958479508570156) (lf 107759387836452) (lf 981886983818403978)) (node (lf 12819226783) (lf 8043699236229295472668) (lf 12819226783) (lf 12819226783)) (node (lf 14967070923) (lf 725164211931660302) (lf 14967070923) (lf 14967070923)) (node (lf 3326221) (lf 891790796242665484) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 7453160223793056235534) (lf 13745036271623)) (node (lf 89464347826477860678565896) (lf 1135043456478969976) (lf 135253218738246) (lf 89464347826477860678565896)) (node (lf 128106595147913) (lf 9371846801737359360040) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 141300532297764) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198713999) (lf 3375481) (lf 81371108507668) (lf 113811198713999)) (node (lf 3288670225) (lf 9372080975723843518480) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 8855355991966666555450) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731607728) (lf 1157560357318737988) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 118209782210711) (lf 900809546141335580) (lf 8560199059796312801302) (lf 118209782210711)) (node (lf 33539064422427) (lf 7526983236581629083676) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384919) (lf 891801246032773128) (lf 14564384919) (lf 14564384919)) (node (lf 14020102025498824769596) (lf 9127100424) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8117414157133615939732) (lf 1144009973803499566) (lf 11140415526) (lf 8117414157133615939732)) (node (lf 2105535) (lf 6641602572536254922782) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 88520216379406) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 891797393312530444) (lf 3227927) (lf 3227927)))) (node (node (node (lf 110511187435657) (lf 3293515) (lf 1107963581577854990) (lf 110511187435657)) (node (lf 1342104577746755594) (lf 6198808649475800924176) (lf 8781560013969997512772) (lf 1342104577746755594)) (node (lf 1486237360290619402) (lf 7527082324569524437036) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1080992018976014504) (lf 1157532867514368038) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 82209907429036952849072136) (lf 3359103) (lf 130851816718356) (lf 82209907429036952849072136)) (node (lf 64324987297813) (lf 8043492068447412797464) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 9372062992111659581512) (lf 5436448785) (lf 5436448785)) (node (lf 8121147447) (lf 111061479882826) (lf 8121147447) (lf 8121147447))) (node (node (lf 84122774184073) (lf 918823944785068062) (lf 108861986488346) (lf 84122774184073)) (node (lf 4094009373) (lf 6862963500321660567580) (lf 4094009373) (lf 4094009373)) (node (lf 8120901719) (lf 88520618311692) (lf 8120901719) (lf 8120901719)) (node (lf 9445881518900173848766) (lf 891787497708011528) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 86441664369572614550765582) (lf 954863187500105782) (lf 882796794214907942) (lf 86441664369572614550765582)) (node (lf 1459212463588810756) (lf 8855220868584682405918) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604055) (lf 17248190484) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 882796790993436684) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335435) (lf 3457321) (lf 16509747212) (lf 1335435)) (node (lf 1368227) (lf 1135017068199903304) (lf 1107993268392067114) (lf 1368227)) (node (lf 1468216364308684806) (lf 8043699237328807100446) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 761945) (lf 141297579278362) (lf 761945) (lf 761945))) (node (node (lf 13624270987) (lf 3440993) (lf 135249460641806) (lf 13624270987)) (node (lf 26941189349415) (lf 7379409277394614468624) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793849541) (lf 9298239971626505338924) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648379043718479918) (lf 141303216980010) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 117108525703317) (lf 963859940119330832) (lf 82470620135446) (lf 117108525703317)) (node (lf 1107989974287311014) (lf 9150359763266782461976) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1786070) (lf 9298239996915272777818) (lf 1786070) (lf 1786070)) (node (lf 66528440393785) (lf 74774038544392) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 87421711769739) (lf 1116985077504344104) (lf 135247849406500) (lf 87421711769739)) (node (lf 4228309023) (lf 6863008536317934354460) (lf 4228309023) (lf 4228309023)) (node (lf 51133398212635) (lf 111061479538700) (lf 51133398212635) (lf 51133398212635)) (node (lf 3416479) (lf 9076707886164538376200) (lf 3416479) (lf 3416479)))) (node (node (node (lf 107762072748165) (lf 3473723) (lf 1108016358136594444) (lf 107762072748165)) (node (lf 100066833784994) (lf 1117009266760155220) (lf 108864805060676) (lf 100066833784994)) (node (lf 57729796874249) (lf 8855211866882985787432) (lf 57729796874249) (lf 57729796874249)) (node (lf 2105561) (lf 1157560354500165658) (lf 2105561) (lf 2105561))) (node (node (lf 25840603766799) (lf 3285391) (lf 1071934784022609934) (lf 25840603766799)) (node (lf 1071953480082833550) (lf 8855211853688846254096) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405666967755) (lf 8855355988668131672116) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 2105452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447000599) (lf 963859940656201752) (lf 82471157055510) (lf 47832447000599)) (node (lf 12416639157) (lf 7896044216647034552344) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 1157506477221642248) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980336827) (lf 8559955857719852957704) (lf 16980336827) (lf 16980336827))) (node (node (lf 33537051025421) (lf 810743601377476654) (lf 1044943972181000228) (lf 33537051025421)) (node (lf 516153) (lf 8855419025868775440412) (lf 516153) (lf 516153)) (node (lf 1794203) (lf 747686058359308302) (lf 1794203) (lf 1794203)) (node (lf 3293455) (lf 81366276538380) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3211591) (lf 693632410356760590) (lf 40134926016521)) (node (lf 128104447402121) (lf 5829855753602429288464) (lf 13556940874) (lf 128104447402121)) (node (lf 128106595131529) (lf 8855401018067335692328) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098088) (lf 127554154201124) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 783713206245908618) (lf 3473785) (lf 8560036929110215540756) (lf 783713206245908618)) (node (lf 11879702697) (lf 7526974227183351070744) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 9150566947541339553850) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389599349) (lf 1044943972181000225) (lf 8389599349) (lf 8389599349))) (node (node (lf 963870386419859607) (lf 963859940924637212) (lf 9076843001849941131286) (lf 963870386419859607)) (node (lf 11584834534455803985946) (lf 8043492070646436053020) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16577716439) (lf 1044909887320236040) (lf 16577716439) (lf 16577716439)) (node (lf 2089087) (lf 1044909887320260616) (lf 2089087) (lf 2089087))) (node (node (lf 17044242358287) (lf 927840490224205876) (lf 1071947978161602598) (lf 17044242358287)) (node (lf 2105533) (lf 7600833264370896437278) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 1157555955648282638) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 91262015537164) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900803498022609028) (lf 3440975) (lf 7453232281387094294542) (lf 900803498022609028)) (node (lf 33538124898341) (lf 6715317483540607893520) (lf 1107993268392460356) (lf 33538124898341)) (node (lf 129207314800843) (lf 7379535393577343860780) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1044926383820439590) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 3473791) (lf 8781532965983954173972) (lf 114910844559503)) (node (lf 12617973941) (lf 9371657641756916432920) (lf 12617973941) (lf 12617973941)) (node (lf 14027448525) (lf 9150666036628746534988) (lf 14027448525) (lf 14027448525)) (node (lf 8523800663) (lf 1157555961688080488) (lf 8523800663) (lf 8523800663))) (node (node (lf 119307280507017) (lf 1080953531370700830) (lf 130852219371546) (lf 119307280507017)) (node (lf 12685107373) (lf 7822194192156302082076) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 84664610144268) (lf 5973385241) (lf 5973385241)) (node (lf 1056889) (lf 108860778528776) (lf 1056889) (lf 1056889))) (node (node (lf 105014032031887) (lf 1116992774085738550) (lf 8781695105466144456742) (lf 105014032031887)) (node (lf 112713432342661) (lf 8043591150937750011934) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523603999) (lf 82465788272662) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 1071947978161569804) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1409359877) (lf 3195179) (lf 909835981346619404) (lf 1409359877)) (node (lf 29140078338053) (lf 963882481382768716) (lf 1071965570347876394) (lf 29140078338053)) (node (lf 117661570236615) (lf 8043708244528061857822) (lf 117661570236615) (lf 117661570236615)) (node (lf 663585) (lf 882794047985975322) (lf 663585) (lf 663585))) (node (node (lf 42334217674763) (lf 3539297) (lf 9076680867865308987406) (lf 42334217674763)) (node (lf 61026049810471) (lf 8043492064049366286352) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960239378634) (lf 8043618181331607306286) (lf 120960239378634) (lf 120960239378634)) (node (lf 140203907735759) (lf 141303753916458) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670533) (lf 1144003925214478352) (lf 91269531746326) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 7600842268271616311320) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 64327672045637) (lf 9372063014101892137072) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775456473) (lf 639585916293333000) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407060603019) (lf 810742501865848876) (lf 15570108452) (lf 120407060603019)) (node (lf 8523341855) (lf 7896044218846057807900) (lf 8523341855) (lf 8523341855)) (node (lf 1558296054712582170) (lf 17247862796) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3547567) (lf 1107960283043561480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 8781316789903305113614) (lf 4764803079)) (node (lf 31338833174565) (lf 1080981569252753494) (lf 130855037943876) (lf 31338833174565)) (node (lf 114912455614661) (lf 7896026211044618059816) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 10804871204) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81604190059559036492267526) (lf 3408241) (lf 7453160227091591118868) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 7527082309176361648144) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 8855337975369133785142) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991730552880) (lf 2105460) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10256777031044749778950) (lf 1134996726496591896) (lf 127553416003606) (lf 10256777031044749778950)) (node (lf 12416622761) (lf 9372026936926361485336) (lf 12416622761) (lf 12416622761)) (node (lf 52232641372183) (lf 88519813136392) (lf 52232641372183) (lf 52232641372183)) (node (lf 139654890078426) (lf 7231799291609604079624) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 85837127663781805736280076) (lf 918829992434565166) (lf 111058459639844) (lf 85837127663781805736280076)) (node (lf 466993) (lf 9372026939125384740892) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 10805690382) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 909808493555515404) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605864921497911300) (lf 3408201) (lf 693632415725469710) (lf 79791760605864921497911300)) (node (lf 1044936280432255142) (lf 6641512492847125954576) (lf 15570206824) (lf 1044936280432255142)) (node (lf 8560226109437932765320) (lf 9372026945722454507560) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 130852689133604) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 927837191354310794) (lf 3219847) (lf 909808493555695636) (lf 927837191354310794)) (node (lf 11879686289) (lf 6420178589958019465240) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 8855355999663247949896) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566517) (lf 1071965573770756166) (lf 8389566517) (lf 8389566517))) (node (node (lf 31337759301653) (lf 1144003926019784732) (lf 84669643391002) (lf 31337759301653)) (node (lf 1548349) (lf 9371657643955939688476) (lf 1548349) (lf 1548349)) (node (lf 16577650839) (lf 1157555955245629448) (lf 16577650839) (lf 16577650839)) (node (lf 14093889002892771967038) (lf 7231871349203642138632) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 52228882915343) (lf 1080962877555081268) (lf 111061815083046) (lf 52228882915343)) (node (lf 1450145) (lf 8855211861385427648542) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 1157560353694859278) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 111055640756236) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1138699) (lf 3424597) (lf 9076545759876487626766) (lf 1138699)) (node (lf 59927477723173) (lf 7600761199080276983824) (lf 8781695123058330501190) (lf 59927477723173)) (node (lf 1053955576194228362) (lf 8043681230626878980140) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129722466349) (lf 141298385190950) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 936845490254913678) (lf 734172510832263184) (lf 8560181044298291658772) (lf 936845490254913678)) (node (lf 103366442524820) (lf 7822176175558769311768) (lf 103366442524820) (lf 103366442524820)) (node (lf 14027432137) (lf 9372081008709192351820) (lf 14027432137) (lf 14027432137)) (node (lf 13798732086666477617206) (lf 17247928428) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 7969714099905612644488) (lf 774711505823563816) (lf 84670180851738) (lf 7969714099905612644488)) (node (lf 12685058205) (lf 9297933718055750565916) (lf 12685058205) (lf 12685058205)) (node (lf 14564384981) (lf 10804822028) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 130851011411976) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843104918) (lf 918836589504331834) (lf 9076870032243798425638) (lf 8191210140627843104918)) (node (lf 125907840311429) (lf 7379535385880762466334) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587355) (lf 882787994900373526) (lf 17114587355) (lf 17114587355)) (node (lf 3195173) (lf 108856349114380) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 2483134469) (lf 3457325) (lf 1107994367903711244) (lf 2483134469)) (node (lf 1368103) (lf 1135019267223158860) (lf 111058459639850) (lf 1368103)) (node (lf 14362984647) (lf 8855419026968287068190) (lf 14362984647) (lf 14362984647)) (node (lf 1827025) (lf 909811792090505242) (lf 1827025) (lf 1827025))) (node (node (lf 42334217707533) (lf 3342697) (lf 8781541969884674048014) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 6420241635954756255760) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139655) (lf 9298086850338686091310) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773485231) (lf 13288874054) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087519273109) (lf 774708756306296856) (lf 8781397859094644441110) (lf 954862087519273109)) (node (lf 3825655833) (lf 7600869289869380583448) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230484) (lf 88520216551438) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1153058410315186392) (lf 7305550239107557474312) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120409073901723) (lf 927836092177694764) (lf 16509747236) (lf 120409073901723)) (node (lf 17114325179) (lf 9297996768450533867548) (lf 17114325179) (lf 17114325179)) (node (lf 14832853147) (lf 141303753916428) (lf 14832853147) (lf 14832853147)) (node (lf 3195149) (lf 747675606019325964) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 6124994650483552600078) (lf 2617434119)) (node (lf 57727112224777) (lf 1080983768276009050) (lf 127556637229126) (lf 57727112224777)) (node (lf 128107132035271) (lf 7600959370658021179432) (lf 128107132035271) (lf 128107132035271)) (node (lf 15705342114) (lf 107756703219745) (lf 15705342114) (lf 15705342114))) (node (node (lf 96216999387275) (lf 3506545) (lf 747678904554389524) (lf 96216999387275)) (node (lf 7583703087) (lf 7896125277042280857616) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491851) (lf 9372062982216054931510) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191877809) (lf 1157536168062566468) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777044239291965446) (lf 774708756574732316) (lf 135249997512726) (lf 10256777044239291965446)) (node (lf 16711622825) (lf 6420178592157042720796) (lf 16711622825) (lf 16711622825)) (node (lf 12618104419557713690646) (lf 88519813185544) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 139653681987770) (lf 8781325793804024987656) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 121508719730843) (lf 981880387217866798) (lf 1108013059601661988) (lf 121508719730843)) (node (lf 1564861) (lf 6715371534432717832222) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 891790796242821134) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 84664811470860) (lf 3227925) (lf 3227925)))) (node (node (node (lf 92919001325701) (lf 3539273) (lf 882783596853886990) (lf 92919001325701)) (node (lf 32438747504683) (lf 7895891089861657165840) (lf 16509747308) (lf 32438747504683)) (node (lf 1663051) (lf 7600842279266732589100) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 91270269976614) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44531361898509) (lf 3441021) (lf 108861583835156) (lf 44531361898509)) (node (lf 16174686353) (lf 7526983234382605828120) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 8855401035659521736776) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 1157552661139882058) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84626873552489231146975240) (lf 810737553727979550) (lf 891797393312661530) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 7379454319987958022172) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061472918) (lf 78067540279308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783935) (lf 747672312182259720) (lf 17114783935) (lf 17114783935))) (node (node (lf 86440483642843358226989070) (lf 837769597188259894) (lf 11141021734) (lf 86440483642843358226989070)) (node (lf 1613893) (lf 7527055295275178770462) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 141297176625172) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 7784923148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033271307) (lf 3424599) (lf 1071934784022069262) (lf 5033271307)) (node (lf 90673421238059478307602444) (lf 8855139796094808195088) (lf 9076870049835984470086) (lf 90673421238059478307602444)) (node (lf 59928820162635) (lf 9150503889449974857772) (lf 59928820162635) (lf 59928820162635)) (node (lf 1639371844329504812) (lf 1056810) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 29139004497941) (lf 783715955024183312) (lf 84672461881366) (lf 29139004497941)) (node (lf 65424633159703) (lf 6862963498122637312024) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027399313) (lf 9372062995410194464846) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 141303753916532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269787) (lf 837761900606865448) (lf 891803990382395428) (lf 1269787)) (node (lf 16980091037) (lf 7527055294175667142684) (lf 16980091037) (lf 16980091037)) (node (lf 14564368585) (lf 17247322124) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 8560172030501967134728) (lf 3195139) (lf 3195139))) (node (node (lf 270367) (lf 1116994973108994106) (lf 15570108458) (lf 270367)) (node (lf 1026937276696404100) (lf 7896044219945569435678) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 14967038111) (lf 82470620110870) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 135247849406476) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 141837671120900) (lf 3326247) (lf 884748) (lf 141837671120900)) (node (lf 1319069) (lf 963880282359513160) (lf 891820483057057834) (lf 1319069)) (node (lf 47833655336967) (lf 9371783745845017919518) (lf 47833655336967) (lf 47833655336967)) (node (lf 778329) (lf 84664811528218) (lf 778329) (lf 778329))) (node (node (lf 5033385995) (lf 3318163) (lf 9530343438) (lf 5033385995)) (node (lf 1540269) (lf 6420178585559972954128) (lf 1108013059601694824) (lf 1540269)) (node (lf 59928551661581) (lf 9371873825534146887724) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 111061479538730) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10182981059645284720644) (lf 918823943845543952) (lf 882787994900398102) (lf 10182981059645284720644)) (node (lf 135802505322663) (lf 7895981166252251250712) (lf 135802505322663) (lf 135802505322663)) (node (lf 14631485652) (lf 9372026971011221946454) (lf 14631485652) (lf 14631485652)) (node (lf 139654554370230) (lf 882780298318807048) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10404224882845128286218) (lf 963862690173468712) (lf 344100) (lf 10404224882845128286218)) (node (lf 4228341791) (lf 9371729701549977747484) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 108856349040652) (lf 16711884953) (lf 16711884953)) (node (lf 3318163) (lf 891787500258377736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 130849266565132) (lf 10000343173)) (node (lf 1324087980348203014) (lf 1135020366734786638) (lf 135247849947178) (lf 1324087980348203014)) (node (lf 40136939708425) (lf 9372026940224896368670) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 88521021685786) (lf 2105565) (lf 2105565))) (node (node (lf 1171471) (lf 3162479) (lf 9076707889463073259534) (lf 1171471)) (node (lf 131403384938639) (lf 7600833256674315042832) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 9372080992216517935150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788145326) (lf 15570575464) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 30238650343447) (lf 900809545872900120) (lf 1044917583901704214) (lf 30238650343447)) (node (lf 3825541145) (lf 7527109335172172431384) (lf 3825541145) (lf 3825541145)) (node (lf 14832803989) (lf 725157614459142152) (lf 14832803989) (lf 14832803989)) (node (lf 17114833131) (lf 666607514057605128) (lf 17114833131) (lf 17114833131))) (node (node (lf 981886983952621706) (lf 1116987276527599660) (lf 107759924707364) (lf 981886983952621706)) (node (lf 17114325167) (lf 8855355975473992138780) (lf 17114325167) (lf 17114325167)) (node (lf 14967070875) (lf 78067741761550) (lf 14967070875) (lf 14967070875)) (node (lf 3211535) (lf 909805195020582924) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133315338247) (lf 3293509) (lf 8559964868217642598414) (lf 40133315338247)) (node (lf 97318121824393) (lf 1144050655733727352) (lf 127556905664586) (lf 97318121824393)) (node (lf 128107132035269) (lf 8855355982071061905448) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 111055640756257) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911371) (lf 3408249) (lf 747678904822841364) (lf 96217938911371)) (node (lf 7583703081) (lf 5829873772398985314328) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 9298077849736501100602) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464106941382832) (lf 909835981346619425) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 100066162573463) (lf 918823944650850332) (lf 909809595349286934) (lf 100066162573463)) (node (lf 34638576050203) (lf 7600770212876601507868) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415303) (lf 1157533965012746248) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025498287898684) (lf 882780298319003656) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 990895282853224602) (lf 819754099167117364) (lf 882796790993469478) (lf 990895282853224602)) (node (lf 1548473) (lf 6862963501421172195358) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 141296774512654) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 909811792090447884) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110512261177481) (lf 3342667) (lf 747675606287958030) (lf 110512261177481)) (node (lf 1342104577880973322) (lf 6346382602065745772560) (lf 909834884653596740) (lf 1342104577880973322)) (node (lf 120410416455883) (lf 7822230229749414133804) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020815994978472) (lf 891803990382395425) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 9933062164) (lf 82209907429036952849055752)) (node (lf 11363716799950966136852) (lf 8855148807692109463576) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7583965257) (lf 9372081006510169096264) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 141300801110090) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 101715094462613) (lf 927831144039825438) (lf 111061009776666) (lf 101715094462613)) (node (lf 8389107757) (lf 7379472334386467536924) (lf 8389107757) (lf 8389107757)) (node (lf 5973401625) (lf 141297176444940) (lf 5973401625) (lf 5973401625)) (node (lf 2105473) (lf 909801896485928968) (lf 2105473) (lf 2105473))) (node (node (lf 87421577519247) (lf 963870386754863158) (lf 9076680881059448520742) (lf 87421577519247)) (node (lf 1459212463857246212) (lf 9297942726354516951070) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376054815) (lf 909815645347594260) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 891803990382395404) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 10872766596) (lf 3506473) (lf 909834881834975244) (lf 10872766596)) (node (lf 29140078370853) (lf 1144024267454660680) (lf 909835981346619434) (lf 29140078370853)) (node (lf 1468220762355195910) (lf 8855355976573503766558) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 761889) (lf 10335035418) (lf 761889) (lf 761889))) (node (node (lf 13624369291) (lf 3473761) (lf 8560172033800502018062) (lf 13624369291)) (node (lf 61026184060967) (lf 7526983229984559317008) (lf 61026184060967) (lf 61026184060967)) (node (lf 990906280989769924) (lf 9372026947921477763116) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503584177088541343790) (lf 10805477418) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 99516071190661) (lf 1080953530431176720) (lf 1071939182068531222) (lf 99516071190661)) (node (lf 1107989974287310998) (lf 6862972505321892069400) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1744981) (lf 9372026973210245202010) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950812216) (lf 1107960283042775048) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008792731) (lf 1134999476013858856) (lf 13153894436) (lf 102815008792731)) (node (lf 8523341879) (lf 8043600157037493141532) (lf 8523341879) (lf 8523341879)) (node (lf 1558297154291458122) (lf 127554154201100) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 3449251) (lf 1044909887589253128) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 5682263785514463297550) (lf 1006706695)) (node (lf 100067236438178) (lf 1135023665269669972) (lf 111063828348996) (lf 100067236438178)) (node (lf 99135164195684672269221896) (lf 9297933724652820332584) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777825) (lf 91262015537185) (lf 1777825) (lf 1777825))) (node (node (lf 43432789811215) (lf 3309935) (lf 1071934784425279502) (lf 43432789811215)) (node (lf 1071961176731410574) (lf 9150359758868735950864) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300559) (lf 9372026952319524274228) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991999184976) (lf 15973228654) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 30238650327047) (lf 981874339165716504) (lf 107762206408726) (lf 30238650327047)) (node (lf 12416639145) (lf 8043618169236979400728) (lf 12416639145) (lf 12416639145)) (node (lf 990910679573102740) (lf 1157507576733286408) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 17114685659) (lf 675614713312362504) (lf 17114685659) (lf 17114685659))) (node (node (lf 51129237069837) (lf 819750800632234030) (lf 108858899480612) (lf 51129237069837)) (node (lf 516145) (lf 9150566931048665137180) (lf 516145) (lf 516145)) (node (lf 14698504347) (lf 88520215838734) (lf 14698504347) (lf 14698504347)) (node (lf 3375377) (lf 81366679191564) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926082057) (lf 3227975) (lf 84671925010446) (lf 40134926082057)) (node (lf 128104984289417) (lf 6198790635077291409424) (lf 135253487173706) (lf 128104984289417)) (node (lf 128107132035209) (lf 9150548923247225389096) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621357445551554600) (lf 141302814277668) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 927828394321764490) (lf 3506553) (lf 747678909788897300) (lf 927828394321764490)) (node (lf 11879702673) (lf 8043483061248158040088) (lf 11879702673) (lf 11879702673)) (node (lf 8781587041621250719886) (lf 9298140900131284402234) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131093) (lf 1157552660871446598) (lf 8121131093) (lf 8121131093))) (node (node (lf 117659959279767) (lf 1080953531236483100) (lf 84665214205978) (lf 117659959279767)) (node (lf 12685107355) (lf 8855148809891132719132) (lf 12685107355) (lf 12685107355)) (node (lf 14967038103) (lf 1044923633363648520) (lf 14967038103) (lf 14967038103)) (node (lf 14093889002893308969054) (lf 1071931485487136776) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 34636696870935) (lf 954862087988478004) (lf 1107976775717437478) (lf 34636696870935)) (node (lf 1515697) (lf 7822194193255813709854) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 88520216444942) (lf 16980353237) (lf 16980353237)) (node (lf 3473689) (lf 294924) (lf 3473689) (lf 3473689)))) (node (node (node (lf 900812294115631236) (lf 3457359) (lf 8560036925811680657422) (lf 900812294115631236)) (node (lf 24741897609229) (lf 6862891436130552741904) (lf 909835983628353606) (lf 24741897609229)) (node (lf 120410416439435) (lf 7527109346167288709164) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925323) (lf 1157552658723962918) (lf 1925323) (lf 1925323))) (node (node (lf 114910844559497) (lf 3506559) (lf 882786898610257940) (lf 114910844559497)) (node (lf 103366442524820) (lf 6641584554839210524696) (lf 103366442524820) (lf 103366442524820)) (node (lf 14027448521) (lf 9298239989218691383372) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 141302814376040) (lf 8523800631) (lf 8523800631))) (node (node (lf 119309428007063) (lf 1116982328389730334) (lf 10335715354) (lf 119309428007063)) (node (lf 12685107357) (lf 7895981168451274506268) (lf 12685107357) (lf 12685107357)) (node (lf 8120901705) (lf 88521021014028) (lf 8120901705) (lf 8120901705)) (node (lf 1056881) (lf 111059801817096) (lf 1056881) (lf 1056881))) (node (node (lf 122606218076303) (lf 1135007172595253302) (lf 9076843010646034153510) (lf 122606218076303)) (node (lf 125908377215173) (lf 7527091324072197799966) (lf 125908377215173) (lf 125908377215173)) (node (lf 105785658223678075989245982) (lf 141297310793750) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490079) (lf 1107976775717404684) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 2483101701) (lf 3244331) (lf 1044943972181000204) (lf 2483101701)) (node (lf 1315075283132653572) (lf 981896879892283468) (lf 108859436351530) (lf 1315075283132653572)) (node (lf 117661570236615) (lf 8855364983772758523934) (lf 117661570236615) (lf 117661570236615)) (node (lf 106390194915959185433296928) (lf 891797393312587802) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 15944059559941) (lf 3178857) (lf 7453376396575170412558) (lf 15944059559941)) (node (lf 34637770743823) (lf 8855148803294062952464) (lf 34637770743823) (lf 34637770743823)) (node (lf 120960038027460) (lf 8855355985369596788782) (lf 120960038027460) (lf 120960038027460)) (node (lf 140203907735727) (lf 13153894433) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136348821) (lf 734172511369134104) (lf 7305658333195195957270) (lf 117110136348821)) (node (lf 1515577) (lf 7822203197156533583896) (lf 1515577) (lf 1515577)) (node (lf 64327672045589) (lf 9372081028500401651824) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775456441) (lf 6124958618387998687240) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120409073885339) (lf 819749701120606252) (lf 884772) (lf 120409073885339)) (node (lf 12819325111) (lf 8043618171436002656284) (lf 12819325111) (lf 12819325111)) (node (lf 14832853195) (lf 141303216979980) (lf 14832853195) (lf 14832853195)) (node (lf 3178761) (lf 666610811518697484) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 666610817961197582) (lf 1543626759)) (node (lf 22542605918217) (lf 1117010366271782998) (lf 13154287684) (lf 22542605918217)) (node (lf 119310502125765) (lf 8855256902879259574312) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 17247322148) (lf 1925349) (lf 1925349))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 675621315750838292) (lf 81605370723237347941498886)) (node (lf 3288719405) (lf 7527091316375616405520) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 9150485880549023481910) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279994892218925104) (lf 16509747233) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10256777044239291973655) (lf 1144003925751349272) (lf 10067214358) (lf 10256777044239291973655)) (node (lf 12416622745) (lf 9372080980121890029592) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 141296371269640) (lf 65426780905495) (lf 65426780905495)) (node (lf 139654890078394) (lf 7305586267904576503816) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 85837127663781805736230924) (lf 927837191689322542) (lf 1107996566926999588) (lf 85837127663781805736230924)) (node (lf 466977) (lf 9372080982320913285148) (lf 466977) (lf 466977)) (node (lf 6241869853) (lf 9530515470) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 81371108376588) (lf 3490065) (lf 3490065)))) (node (node (node (lf 84122371432581) (lf 3424585) (lf 747675606019506190) (lf 84122371432581)) (node (lf 1044931881915957384) (lf 6862873421732043227152) (lf 135255500439656) (lf 1044931881915957384)) (node (lf 8560262138234951729288) (lf 9372062974519473537064) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899561) (lf 141303216980004) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 3375485) (lf 1044916484390076436) (lf 1187857)) (node (lf 16174686381) (lf 6641539518842936737816) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 9298077857433082495048) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 1157555959406379078) (lf 7852433461) (lf 7852433461))) (node (node (lf 48929945346069) (lf 756694358199435294) (lf 1071941381091786778) (lf 48929945346069)) (node (lf 4094124085) (lf 6420223628153316507676) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068487) (lf 88519813791752) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711701987074490430) (lf 7305658325498614562824) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52231030431771) (lf 1116991674574110772) (lf 127554489745446) (lf 52231030431771)) (node (lf 2105521) (lf 9297933719155262193694) (lf 2105521) (lf 2105521)) (node (lf 16980353181) (lf 1157507577538592788) (lf 16980353181) (lf 16980353181)) (node (lf 3277083) (lf 127550328438796) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1006739467) (lf 3473749) (lf 9529802766) (lf 1006739467)) (node (lf 59926403915789) (lf 7822122127965194256400) (lf 9076843028238220197958) (lf 59926403915789)) (node (lf 1053962173263995018) (lf 7600977387255553949740) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 68726792233005) (lf 1157560355305472038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638256168252850312) (lf 734173610343907344) (lf 891794097865015316) (lf 7674638256168252850312)) (node (lf 1499191) (lf 7895963151853741735960) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 8855419053356566134862) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672215) (lf 141303753916524) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7969822190145161576596) (lf 783718705078321192) (lf 91262283989028) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 9371720694350722990108) (lf 16980091061) (lf 16980091061)) (node (lf 14564384969) (lf 17247272972) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 9127755784) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843104910) (lf 927843788759089210) (lf 13153894442) (lf 8191210140627843104910)) (node (lf 1026937276964864197) (lf 7527109338470707314718) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967070879) (lf 1157532866440626198) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 111055640805388) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 4630618117) (lf 3506477) (lf 111057922768908) (lf 4630618117)) (node (lf 30239724216359) (lf 1144026466477916236) (lf 1107996566926999594) (lf 30239724216359)) (node (lf 1646665) (lf 9150566932148176764958) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 909815645750247450) (lf 2105567) (lf 2105567))) (node (node (lf 42334217805837) (lf 3178861) (lf 891790799330131982) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 6641602564839673528336) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 8855419035764380090414) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773255855) (lf 13288611910) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087250813060) (lf 783715955561054232) (lf 9076545764274534137878) (lf 954862087250813060)) (node (lf 8120639543) (lf 7896017195049270280216) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400518164) (lf 88521021857818) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315186360) (lf 8559928836122088685576) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 837756402579759242) (lf 954857689941966892) (lf 891820483057057828) (lf 837756402579759242)) (node (lf 12819292335) (lf 9371783744745506291740) (lf 12819292335) (lf 12819292335)) (node (lf 14967070923) (lf 725160913396727822) (lf 14967070923) (lf 14967070923)) (node (lf 3244301) (lf 78068144259084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 675618012249899022) (lf 4764917767)) (node (lf 89462576903014139050622984) (lf 1117024659922944112) (lf 13288439878) (lf 89462576903014139050622984)) (node (lf 114912455614601) (lf 7896107275837910876200) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 107762944606244) (lf 15638241477) (lf 15638241477))) (node (node (lf 113809185431691) (lf 3539313) (lf 9932406804) (lf 113809185431691)) (node (lf 3288703017) (lf 9150503874056812068880) (lf 3288703017) (lf 3288703017)) (node (lf 122609439694991) (lf 9372080996614564446262) (lf 122609439694991) (lf 122609439694991)) (node (lf 132506789224625) (lf 141300398391364) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 100615985504407) (lf 783715955829489692) (lf 7305793441184017317910) (lf 100615985504407)) (node (lf 16711622809) (lf 6641539521041959993372) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215052822) (lf 9127075848) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 84671522357256) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 1080959579020197934) (lf 7785512996) (lf 121508719730837)) (node (lf 1564857) (lf 6862945487022662680606) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 891801246435426318) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 84665214124044) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110511187370117) (lf 3162443) (lf 1044913185855143950) (lf 110511187370117)) (node (lf 32438613270539) (lf 8043465042451602014224) (lf 15972860014) (lf 32438613270539)) (node (lf 50033081294923) (lf 8855220876281263800364) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 141298384584742) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854089) (lf 3473789) (lf 111060607123476) (lf 26939175854089)) (node (lf 8855234388183685070992) (lf 7600770210677578252312) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465169) (lf 9150548940839411433544) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 1071967772794011722) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107210772) (lf 819744752982736926) (lf 84669643440154) (lf 84628054252200188107210772)) (node (lf 4094074925) (lf 7600815248872875294748) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 88520215609356) (lf 1777753) (lf 1777753)) (node (lf 17114718431) (lf 8781397851398063046664) (lf 17114718431) (lf 17114718431))) (node (node (lf 86441664234464075638292494) (lf 900819991971561526) (lf 135251071254566) (lf 86441664234464075638292494)) (node (lf 46734412161093) (lf 7600842271570151194654) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 9932382228) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 135247849357324) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1812062219) (lf 3359067) (lf 107761669537806) (lf 1812062219)) (node (lf 12617908397) (lf 9150287701274697891856) (lf 1044946172009840714) (lf 12617908397)) (node (lf 59928551710789) (lf 9298077842039919706156) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441399271468) (lf 2105386) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 46731190542357) (lf 810737552788455440) (lf 7305604289999667413014) (lf 46731190542357)) (node (lf 11437512784544570728470) (lf 7379472332187444281368) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16174948497) (lf 9372081009808703979598) (lf 16174948497) (lf 16174948497)) (node (lf 139654621749462) (lf 639585914816921608) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 32437673631771) (lf 900812295390167080) (lf 1044926379994693668) (lf 32437673631771)) (node (lf 9298010295745849426076) (lf 7600842270470639566876) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885013) (lf 1318924) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 882780301540491272) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 1135009371618508858) (lf 884778) (lf 270365)) (node (lf 1026937276964839556) (lf 8043618172535514284062) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17114587343) (lf 88520753250326) (lf 17114587343) (lf 17114587343)) (node (lf 3211559) (lf 13153894412) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p36770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f429fbc2bd0d6d4fd612d8c44a7e7023400753d78c924f5a9f8c7770ee20a9c35153ef8852127c6a553ed9d9e3b7424f8eeca7d7050c99353e98a5214c428453a38db64e8a774c3250e2531163bb8771188a19147744c458eee1dc46228ce2a7cf1f9c44453e58f9a232c44647918f221ed29f1c8b30fcf239c3f3419b8336003a9f0c8dd0f1e21d428e53df82c61f740db53dd87b210740a480c9031a4de29edc7750ee2156c37f53d982ca052a9e9c66104a94f3e3bb87730ee24f3c9e98d169dd3192c62a4ec59d8a11fc7744c458c8e31129ebc04d1aa14f563ba87730ee234643758d08a7a719d464953d18ee61dc43bb8d170c620f641eb83cd01f20a245628c93013a19d46ca53cf8eee1dc43388677191d4f363bb87750c6218b42298660a79711341fd53c98eee1dd4126866299e31e543dc4c8187ae1dc43b98cf50eee33c41e68289190219cc74547df83fe1f7a9e3c8cd0e254f169c18dd0a7870f8c65eccbd042d1f763ee88db0f954f063c888b8a77f1c4c21993bd919a4eee45d8858a773215c46588b6a76f00a412d53b58f2a20429d9c3e909314ec61eb83d304b54ebe047800ea75b103c9d5c3e52753210442553a781f614ba9d2c2c909d61ada9d1c3630e914e861b485c30e261d249cfc8c7273b236c46c539b804a0f9c42487fb04354e663fe8224997b1fe4423c887108d32ae3b88775197a1dcc65f83d3079a0bb49c88caaa72f1e543e95395879a0f4c177539387a60f3417653918db63ad2745ce8b1b2a09bc729538fa5b239d29c6c08308c14e2e04581a6a713079c0d053878eea1dc437f52f1890209bc06c8aa48f2f234c3cb4807900e4bc420752b5a56a3bda9c2c55308394e0e045800ea54b0b9495253818ee217fc31a41958b9606540e34b75a7020d741ac8b74a7032d941b38b9ca6ff1db42b285db0c2d4df61dd8711268620da9b2c4f526c94dee9a081b6a69f187c3b8934ea6f30f1430f81f6a6ef064c00753758c2e1d4c47288889b0b081c2e58d84a6e70e7c166822905514dc699f8756a66f1dd499b536f832a003a9b6c20706de0e5c1ed536b873e4d1a948c3cf077e4a429b4c0b1015e2b529b3c36b06a54d961f484529b0b17cc31a46c98eee13ec3644d839b0636141ed53638c3e18841ed53618eee1b22233c46709992c5656f80ad16294d7e41a83baa6bb17cc286535b8d5a1a329acc5770a114d5e2338494a6ab15ec2c08508a67f4cfc1dd5353841a094a9a8c7e306961e4c417534f899a134c33686a2a69b0c2c9a5c20d001d4d263ca8894a68f08a418553458ed21db462b53438f1e23229a0c6170fba236c4454891840e17540e3487391b621ca434c7931122185a13ec36704f9207e30d84cc89130fa4297427d8b7e19dc13e8489103e224c434533f9066239647388e48f8723543e1533d84a64cee106822e8fab23043ea4e3f9c8238fc1ed53398c7e0ff299bc65f0e492ba657586db15d135d66bb8d7507b50dce169837304fd4cd6337848ea6670824993862d07b51f7e0db82e90fbe2096465882483e308140f8533189421032997c20504122b4273fce7f1cf60f6a72fce5d1cbe0f6a996c39706a546d636591b4a65716049934ddd9bb637741ed532988c24b241325327841205e2992c0b92642213a991c7ff10c14c8646087a8a63f1d64383482991ce20a298ec66b0c791d5e3b485e90ead4c6e3b48756a633236c3ee53178ede1ad498ac3bb117222ec41c53138ed61dbc33d53118a52142a987c61710fe239c444530d91ce21ea985c8b310d7239c43553099026227e469889ea60f4b4440a477b84c6204c3bd889f0cfd4c163bd889f0cf1200e40187c7915a1f1a981c7770ee61dc467f868519f54c061eb92ff879a0a22428c88710a14bf696a84648eff1dfc00352fb8112119497cd2c904cd4bde040829304cd218e11182190ffb1fcc3fe481b8eee1dd4431478b8f16206a96ec8190f0f001c3c2c7870f094b6610e92dd25b14bd63c58806a5e7201c20892f18f16214a3d3c8d50f4d4bbe20f842508523b146ad8d0580520fea65dc7770eea19243258cba90c719243258d04902f23044314781902e085c3c087f68ff71e2c3fd52ed84e2086c975c7f310254ba603c81ab00360292956c007255a086a3ddc8d30f754b9e04e8d94a5cb10e433052e380820892970c29504c54b7e01c829b044d4b763ba877107a60f1437f87010aaa0c2a96dd2a30e6d4b6675c86cb1d6904260d5801b02111fce46987f28f37234c3cd52d7805614a409052d5800e218c969c8c10efd4b463ff8222a59f022423152cd804a085a965c6cd19f5328e432846498c31ddc3b98ca318c14b2640c8865910e2192963c49f258b1194961c411253e2182960c463257f0f9c95ec85f1083234c4204efb9df64aee3ba87710aa21bfa95cc6cb05fa380a651c7770ee619d433b8ca298c331843388c5ea56f3ba43658ee6a56b1b2c77a4efb9df63be2950d2a11d214ace01e82fd04494ac610c92af800e4ab63f988d30ef14aae010808704ee1214954c1ab01494a9e23f83e6a54b008410d52a3879a0f141a952a18d963a5294fc8d510993bee3658efaa53b230440b529b8aa6143294cc8150fff23543ff5297893e104294ac041044d4a4e1eb83c525230834154528f89ce0b1c32486b4a51b0f5c1e9822904a9) (ReplayFast.packedGroup 6 0xac46684cd39dba13342508cfe99a31dcc3b88cff01be329c34387730ee233fc3bb8ca70d4e02c46e64caf917a323e44987b698ab0b2427580e2984f15746844c2389ce19142b793be980f32fc38187f0976b037c3b987710c6218b41eb83d304b6116462c93d719cd2ece1388e4e973f154c0a447cb8f9632025bbc02908760fea3f8c7730ee24f543f88d08966b0804195857302be4fec3894ac391c21f8e44987e28fe304b470247df8fbe2ecc5cf818516a91f7e3ef8c07030233423cac7950fe11f7664093cf0fb92ac6323832911b34c5435b47df830605fc61147dd8ee20f5c1e68d95050a1e3e3c78a81013e2ac23c7c09b013a2dda070c43b00d9037e1e6862707b21dc43bb80df176a072407080270f1e071c521800f076a3bd2070c78f1b3603843b887770c620f5c1ec80f915861e3c31383cd01be2ed40e48d5901b237443ee802b09311f763b8877707b2189c1e680df176a071c04587de8f1f0f3431383d90ee21ddc06f8bb503921dcc68b87751a2a1b6436d940081c31dc43bb863107ae0f6407c8ac325fe32043bb8771191e4f3c97340df8ee61dc43bb8d170eea345431883d907ae0f4c1e683c501be048c07080f926662b0c59a878f1902026c692804918aa366c36d8caf06e61f2e9e78d948f2703ec175478f8c6220d40efc627092903863b8877700861e3c68080e1166a1dcc68b85c306d21f2c3ba8d150ae60cac3c980fd03be32ba3c9c1ff0fb903863e5883501be048c3b987710eee345c1b485c303fe1d9c318862d0c4e0f641eb83d3079a05dc9ff80fb03661f8c3c988e101c21d223e5c83501be048c3bb87710c6218b4313861f07b20f4c1e2817d03ea309c0c08d0f0f962cd40bb93ff0a52366c7618ee709221204640478f81be048c3b987710eee345c1b485c30eea34543b3862d07b20f4c36c856b0e8a23743c788750a3a03ec07f88d88fbb058c3ee81b29957009c00748d982ee2cd241ac7730ee216a433787348fbf290c00747cb8ee21ddc1e2861f01be048c1ec81f5184e04a42818d068f1b0f341eb827f19024f3c74540df8eee1dc41eb83d3079a0f141448c8f01be1e346ba82711af91e3606f87710eee0f341eb8289191e09cc13b8e3681bf1dc43bb80df0f1a23643b98d170b861dd468a876727464e4c65743b58c62189c1eb83cd011e03861428495279e320206fc7710eee07fc3ba8d150f96037c65780e1166a15cc195815f03bf03ec9ca40e18c5a0f641e980e102ee4ffc70140e1918e1dc43ba87771a2a1d9c31883d907ae1f7c683856501c22b0c07c93f502ca018c0328c550cd20ca46c88de90e2206aca0640e18ee21dd43bb8d150fbe341c2b280df195e231c44587e90ee6345c2e181ff0ece0ed40ef83ad06520c7c62a8cab19c604fc0b28c270bce185c0f280e101ba34920efc8c70ee21ddc06f8caf0eea34543ef8d070aca0ed444588350fd21dcc68b83690b8607fc3b383cd078a0eec9ca93ff02ca1c3c3758cab027e309c2f383870c2e334c1a9817d281a077c0708d2499c70f641e9862d02f6010c3b887750eee34542b2888b0f621dcc68b85c303fe290c3b3806900ba338c274861726fe03942f38d0f014e309c0cd9378876b1ddc3b883d3079a0ed41628c5505d61dc43ba87771a2a1d9c9ff816527621c4a3efc7710eee037c65788c7106a1dcc68b836903fe1dd468a87670c620f641eb81410286309c655831f071a0eec3ef93ff02ca044c07c8d01158615ac162871318aa4ec632193b08fbf1dc43bb80df195e1fa40ff87751a2a18c431683d907ae0f4c0bd87df28162b0c03180f527ea19a40538de91b2206ac0ee540b8eee1dc416282c118aa0dcc64747df8eee1dc4032806915860b1462a40df906a1fa43e587730ee21ddc68b836903fe1dd468a87670c620f641eb86db064a502c59a87df0c0e15942b78d0719c6380c0a08143184e32ac1c683bb03ca029c07a8ac301be1ddc3b8862d07a60ebc16280db18aa07940348c2702824c9a06fc7710eee1dd468a87df0ade338c2b28d070c0e1f2ca058b35064a20d43f487731a2e0da40ff87671ad605040a18c2719560e341dd81e5058a037c62a80691a491f7e3b887770eea34543b98d170db61f7c6cd53f580c6019462247df87b20f4c3b887770eea34543e5940b166a18b43ef80fb02ee0c943b98d170db61d9c463870f106a1fa41b481ff0c620f5c0d5940d1a0e05040a18c2719560e340ee83bb014e036c9fa540d91161fa43b987710eee345c2e181ff0eea34543b3863107b20f5c3758cab027e309c2f3861703be029c06e93f581ea2b0a3efc7710eea1ddc68a83250ee6345c36d8767118e1c4c3e5940b166a37ac3ef87730ee21ddc68b87751a2a1b6c70186430ee21dd43bb8d1505c206a431883d907ae0f4c0b280f91586026c64093f50c6218b422d802b07d204823efc6430ee21dd43bb8d15064a1dcc68b86db06d2170c1eb83d31ace35ac3ef81651a4a096c11e8c54a8170c940ff857301fa057a406c8bb10194f7e10093de906f0eec0b088370f9b232c3e65409906e0eeaa03c63f0cc14d3e3bb87710c624d3c35354058402058c07394038f9a232c3d954019a02045c65753ff8ee61dc43bb8d170eea345436c86db1a02044c657482791ce209a9fec1ff030217849a0d34103694fee46793f99126)) (q (ReplayFast.packedGroup 6 0x18640781b10ee61dc43ba8d1901be0f6430f83d707a60f14754864718b2096c0338069158a2cdc03081f9185202b40578ca719fe4a342098c0680c3037c1eb83d304b601840d8843b0ee21dcc0338ac501f6334c46480430eea34640348b370ae60caca0283b50ece080c0b187d1112622f4359868104aa29241e683c5001e08bc9468cd105da104c9ee8118845f0abc117480f836210043b987710eea346406f8ce709ce19142b7880f0862216445d87cf04ea348413c80fb10ee2cdc195816290ef1dc43b988771962037c3ba8d1919ce1914407827504f234846a884e70ade06c4200843110ae232c446876707b2187c1e281650226042c0fc8dfb1a062edc61481db0b7a185a43bc80f01be1dcc3b887751a32339c32282751aa209e407d8d211dde393c273856f03621004218885911761f3c42d889310761d9c1ec86310c3e0f5c1e2832505c6058c59b816503f237ec61481d901ea0eec1648ac484f33bbc72787730ee20f4c1e68ce284eb037c3b9877119ce139c3ba8d190ade06c420086450862216c44988cf0eee1d9c1e983cd0cc218fc13a82f518463ba465842758eea1ddc0d887730ee2106c33480df19ce139c68c856f08021914218885911761f3c42d8893117a20ec1ec862d0c3e0f4c1e280fb10ee07e461481fd0aa209d46ac81791ab62cdc386816284eb1dcc3b8861f078a0f640fc8c2903fa1dd468c80df0ece0f4c12693010626324c65f82c3063e0e3435b83bb04f209d46bb48778f7206c2407c7730ee2339c0d883d90c6218b41eb83d3008603dc562804b166e05e43dcc5530835146e6e88dc30e1237521dac7730ee229243188627076a12645db809b19e906c63b9877107b218c4316862707ae0f4c1e681b101ee2b1428d817b03922cdc5db8d070f71146e40787710ee618c41eb83d9036203dc56287770eea2ed431f88770a36198243bc3d7078a1dc43b9863107b206c407b8ac50c3e134c1578cd08a371ddc3b887730c620f5c1ec81b101ee2b145da880f0c7e1dd468786630c8603ec1ee80df09d60b241018d190ece18b430f83cd0d024d3c35a822904fe22e465f8c9311760c7c3c688cd0f9e21dc9b28d030ad61c4438986e127aa1b742ae8cb10246057c28d8b370b7a042c5db4d0f901e1dc43b9863107ae0f640d880f7158a2ed431f87770eea0f4c1298662901f06c431887730ee2189c24c93d119e91ee66b38d2d01b236823dbc7b9056320fc42e41b18ee61dc43ba8d1901be010c15886450c8e339c62c8cd300d2019c59b8ac504020cac2b984eb101e039ca0287b70f721ed4449883f117620ec44a87cf03620582683c0fd10230bd465841b18ee61dc430f83c507b2048c0fc8c2901f61d9c31383cd1ac207240ec81db176e0eec0d88616876b0f6431383cd038e0ed4007480f81be1dc43b987751a320ac43228ce70c8e31640338ac500d22cdc03086310c5a190c22885171bca203c9c9811e901f1dcc3b883d7079a0fa440745178ee61dc41ec862707a60f3407d81c905ea2edc07e8cb08563145c6698811089a23243b887731a022b1410180430562224c3db80e70ee61dc4318862707ae0f3424c880f851233d404e8c9285631dc43b98d01158a145c40888c919a6010c3ba8d1901be1d9c40788bd0d6a1a04158821d049a31641948242984f03fc2de93de91931dcc3b880df07b218c41eb88c89023145c66980df0ee61dc43b383d90c620f5c6e18ecf1a1e204435a88c989d603d456248118c6218b428b845100523bbc66980430ee61dc43ba8d1907a60f3445c88bf117620fc4088c27166e01a462c8329048a23240b28ce39bd20bd41728cb0984f1f3c4668d211d9e1dcc3b887751a321d9c316861f065615cc38881610dc214dc0918c2699a7037c3b98771058e0b2462c80671589145e02187730ee21dd468c80df0ece339c273856f0a2e334c59b81651a0e3bbc6e18ecf1bd2338c219885b112622f468786b5251e0b2462c80631589343e3b987710c62187c34084a509a633fa671c7730ee218b431383dd0a32338a683c5170ee21dcc6698b3702ca1dd468c8ce70ade037c27387770ece0f4c1e68669049a018c17a8ac519620b2419282b10d021ad433088b90c7e22ec61193c6856318c430f83d7078a0ac2669c51702461dcc3b887751a32339c2b780df09ce010c3b3815104020cac0b087d10fa6224c41f88cf10ba1c4c21983dd1a0e308e3b987710eea3464316862707a60f3417a852f19621b7468145178ee21dcc6698b3719ce010c28b8c231a0f009c680806c98471dcc3b887751a320cac06f87670c5a189c1e983cd05ea32c46838c231bd60f740808ce28a2f1dc43b98cd3166e187c1e283d903f230a467380431cb237bc28b8daa9a0f1dcc3b8861f078a0f640fc8c2905ca375c6d0851783b6145a680c63107ae0f6407a4cd38ee61dc430f83c507b207e461487770eea18b41e98177004e2324334824d00c62b146698dab0ee61dc49808c931b8e09c46d84cd38ee61dc41eb83c5015a0aa465348c98ee61dc430f83c507b207e46148a490c62370c7678dfb039a388c007808f19a5145e0fe87730ee21dd468c856f01be191427387670c5a189c30f832b025234242ae86e10e22232446688cf119622ec449888d10b21f4430b843302c6145c1ee80fb19c714bc68142b189a6) (q (ReplayFast.packedGroup 6 0x1dd4390471f8eea1c7a38ec7750e3907ce10281f283ef08140fb44578416115a3a4c2090e91202e465880a99bf1cfc39d4cdd8d56126c352483d8776185c9a4883c90670eec1a588291065336e41983ba99b30eec41f883c99af131c20e4cd583ce4e2a26ac001042d133e14d829923910ace26a861d099d0ab615683c105651f4e03f87d299a74f249e64cd1a53e1fd2087c041021d32fe01d92c4997b016406647838f06001a65dd3ab081932d601283e48f5b221c3d64c9d9d0a3a242128e8099331dcc3b88cb4987b1ddc61e8c990c96191c66c4c998eee1dd467c864919b5314e11d822498a300941f34c3d8eee1dd461e4c418eea3102626cc4d19763b5a620cc5118a619146204c3f8eee1dcc64c86731939206e3ba881b187d313e94f8814989b128c2528eca90371dd4626881b189d32ee2508ee0987f313466f8647187d22ae46088aa98a31ddc3ba8ce11a16192c6284785800e1e144024cb7803a085a62ec04118b9326e67e8c9b0d0a33e2626c777189932d639a8737079a0f1462bc5ad06a530de61b8e60989b313440d8cdc988b1dd43b880df188a315c3248ce49963009c17a4ca78b561432649c5ab08f1312e0f3814e98731044426c007109a23543be4c338eee1dd46198cbb196a191c65b4c37a5723ae2619c7770eea30dc61c8645186530f66248c4b0c8a30f262bc7750ee2311462b48a991aa22a2639c49b08c931769798226989f19146274c598a621042614cef3093e3b42611c0892651301e62f868318b92ede3b88c870c62117431384950eee31dc6418c5d0d0a2b125dac42507c52cde6cb82731de52b166cb84851de52ace344868701bd23265598abb01662a3a45cc0af01622f8a43dcc810eee1dcc674868318ee19cc675487799ae31cc3398cd48fa7073401b87a98172001c96987a885630ac43e9485980960b0404c940490231dbc16386490d6d203e16a80f4900f17d43b2417182e2047a22bc4ff05ba03da22ac4550c56115a233c4ed08cd1fc601381c28fbb13d42e386348d6b1dbc35a47d189fa03d23e5c2bd0d65072610381c88f6b0da43a3478d805218fc9e5474982860cc411747038c32187424a451b8aee17e427786348a2f196432d806e88df185c9f381e4885f15a41ef842e836f07fc1b28099036d0f663b585bb0dbe1d2213cc2e521b909d619585730c2e4f940af422f8af605da033c0630199018603387730ee20f5c1e6827500c2009c13f8c23192639646cd826f1d210186313863100ce09e42488061011a08ba13cc7730ee20f5c1e682850f1a324a13ac7730ee20f6431883d7079a03e4562827504fe1dc43b98cf5192602743e542758c62019c313849880cf01843bb877507b218c431383d7079a019c13a822f011602340e3827901f218c431383d7079a0a1424a87dc876b0a4498b42798c7e113433042758ee61dc43ba8d1907b218c4316862707ae0f4c1e680290056072407c82f502f62edc5628cb1166e03f46f58d2d0dba012c68183f119cd08be3b987711492003a087c8070449019e03080a70ee61dc43ba8d1901be18c431683d3079a043c13a8d030ad608bc322864719ce316422c806700d2010c6698ac5166e080c27580e506561ed445d87cf02c603ec080881084eb09d4117c279045e1dcc3b88a490056003a13ac22f0ee61dc43ba8d191492037c3228ce707e2003a117c10f00c2029c3b987710eea346406f83d90c6218b431383cd0116071c5db81ff1d5219143238ce718b21164033804319a601a45628b3709d60cac2b980e50f6a22ec3e7851702c506c624a83f8821f037c3b987710eea34640878ce70c8a3aa2087c43b0ee61dc43ba8d1901be0f5c1e9825b18b2191c75440618ee61dc43ba8d1901be0f5c1e981b100c2043c0bc8dc30c8a191c6738c590876096a0bcc7770eea10e4a03410f80c206c43b987710eea34641ec863107ae4aec28d810f158a03dc021844504e9043e08781790a1e01846d58dbb004a374461187730ee2009c08881151a52358459b8bb70096012404c8cbd07c9043e0308dd1184606c43b987710eea34641ec861f07ae0f4c1e28d030dba32c4284855303f2368c6148179004e043c6948b37009601240938ce718b232fc2098253045233420bcc0611ac20ed46e3406183621dcc3b8877507b218c431683d707a6203c030844501ee2b143e88179045e050409f8cbf0e064f546ad80d91b3908be3b987711852203c0d8863107ae0f64030844501ee2b140578cff082634242f387751a32159421c822f07a61f4407d80df09d6080c52487670c4e0f341768cb10a120444086800f26022edc2868c9306c211bc04c937b091e170467a47d18ee61dc43ba8d19166e15cc19581b1101e01842228439045e03ec06f863107ae0f6407b8ac509d60b24101864308021d9c30f83c50fe2048c2a9938502be34240a487c90fa207dc473889310f622f429c86b50bb61a0468885ab09a11fc63b887730c620f5c1ec81b1101e018422280f7158a187c1e983c503f230a405680af194e33fc2098d09270e04a43f88d2f197e0124189822918b108be3b9877107b218b431383d3079a0bd40bd8c230a5e32c459b822f1bd5018640781b10ee61dc43ba8d1901be18b431383d707a60f3403082f504f232c43238c5904b610ec0348de50a5e2cdc117c1011a05) (ReplayFast.packedGroup 6 0x162c1a192faa8ab09540375453841a18f2a28c2e50431513e1f1884110254f0e01293c2a89b3a447618ee71cb202240128ceaa39302248e48460a5271ddc3b883d7078a18ec10692930556131c3504c2f8eee1dcc617864719193bb677684251dad512e0e680b8a8930a6c01c8222a88f01fc3c353dba7b60c2a76ec9c50d0626fa75ed39d1075328e6738caf18a9326e6518818992f325c3bb87750ee2326a727c08908c1345603b8d1498e701dc6394ca5a6761ddc3ba83d707a6095499e84450cc1301e3bb8771180d32869e088ec992f2acc3bb87750ee232843418ca4990f3b7476584251d79318e3418c96980f321c6038c629c7f0f5c1e983cd078a393c71f84251c89321e55987770ee2320c3428c86a88b01ec1315443806a2132a20c42507c650fe9d4840ca87b1a7c3b2543b86661c8aa1cc2cf01e950de0e181c706ea047aa1ac5d118230dbc0e34ba9982205fc5d45433855e0b341165431874a07daa17c069067605ea20ac57d0aea1052a16c5ad0a152136426840ca857107c3325429873e509e198830c98470d0c6115425806600f479b5423893e1182a10c5ff0995507e3d28866a83b11fc1f384632837143c2c5850aa8334b741325417835602943cf877ea82b0e6c1a954138a1e1422a08c50f0a09503e2d6850ca52b0bdc94a540d8f061f5c0c4540b8b5a1cf2a03c73d0e6e17249d0540189524c2c35a53ffa5ba098a9fec4f726c14fde242847f1ffd3f96242847f1fc94fd60038841254d4f9e2c08176a61f0b5c3624591a61e16429f2c7410b6a20f29efc4f108314cfe99f8754a7bb1a9416e80d0814709cc05151c9a392219a9ebc78b116139862268e60a79f154c9c2841b09de4f3a9eac3e727a3143c28553cf883614342209328a79b1dfc981881711b54f2e28585090a824ca29e3c4b11de94efe9578216a7631cf49d5c735274b0dc43a553a3802e08a467553a186ee1d2a9cac3330e414e2e258843d08314d26285850907f216849a453878fee4a74132431593ce0c4618a83bf06214dfe01190bea6f7143c6d5cdab07cd4de6293850aa6d714a4284850b07f2150421a932891b7107c46d53698b1614c428653658cca198419e8720a69f08d498b53498aee15729a3c2391e154ca62cc85a10c694c5639d874b077a1d92981cdab07c54bfe01880150f054b9e27b86c4a5a713c436252c58d5a193a961c37d0e751eb63d68818a5731e94424528f859e0aaa946c2fd007a089a8e4c78b04c53bd621a84189ddf10e420c4ee9846e341a770c29904c5398601493389c4712541fb4d03802e340a702c7ef0775380e2c584649bf70a4c01c82269bdf01042074deb90de22226f4c439083537963328661067a375e2bc87209bab20ac9af4dd18c7e18f26e3c1651b77009c0384dab9082001a6d0c3310291356e00d87869ab30a4c1314d518852103a697c03b09424b0c230413982a6005401881391a5b1f1c3c14d29805e1e1a690c1e7019907b699d822b03da3466197830e86a30d3c1a883da9a2f231c9ce87449a2b03640514d1184e23422687c4f11a15236e46d84189a170b6c9b04d09847a341e00b82169a0700c43c34cff8f46206267ec2a7045533ae99d822d051608c46754cf589361062675c78104c531ce01780d900261dfc3cf80a2984f2114447867e966b098c58ac231051608aa558c86911dd239e14f88210ef1236e24d846091ab1df494f840e918300ec46048d3890a1182465c6a90b1631ca460c4a1082122ee1638ab090b313a442c4275840209d2456c76b274122862db93fc91330cbc9b548978ada309a44ad36916291f2e3b787ca82e3009c0b848938eda2cd2217c4e1085d1ed63b587b4910f1db49d1485b8ede4fda41fc32f268d1c4e3b687128e231db438841b583fe06d20d9c1ff03651d4e3b487528eab1da43aa474f8ed21d3a3a8c7690ea11c3e3b6870e8e871dac3a140e78406039a071c20301c51ac63b786b08d5f1dbc35746b78ede1ada0b1c20102c5057e100815e82bb08040ae4161840205823a2c76b0e891d1e3b587468d671dbc3594823907e208a3f2c83f0fc920c6449885a8fdf224c3f7478990621e223ecc8310fb11f0641887c08f4b20c43d247a3910e1e8a437c8bb10dd208645d8820903b22ec40e487d919621f243ac8cb10e9215e46588569103236c440482b91b620aa43fc8e710fd1f5e45687d68f7f22b43df488f918222823cfc8c10f3d223646a88988f3323543cc488b91a6225a30bc8950c2d22264478616910b223430b483b9116185a41cc8890c2d17be44285ee877720ec1dd477990720eea003c779000d1e263c480068efb1df400341e183fa07820f1c1fd03c507760fe81dc81cb080c07241e583fa0792408c4e710211fc610387f088cf17cc23348078ee2201a407c20b101d1f4610587d0845f082411743d986c60f6262ac20318a9339e3b793a499cb15f49b24195840e0652671cab3260503e610580f881e7082c07940f1841603c207bc20b01ed071610381c481eb082c07a41c3840e070a0e0c2070381071e10381c683f308140fc41f5840a07d2363c7770d8d1b163bb86c48d871ddc36146c18eee1b02670c76f251d05ee104817a82eb08240ba4177841205da115c20d04551d2e3b9874a8e4b1dd4392422d841a08b23b2c7710ec91c8e3ba87228e43)))) (q (q (ReplayFast.packedGroup 6 0x321410b867119dd09f67528c9d0eee1dd4330841f27922c2c044827d1ca6354c7688017288509f664e8cd307ba4f243ba87770cc608c413e884f0fee11f46a38e4504e2341a23ecc9d27921ddc3ba8661083e198c118840d000200d469b8271042d09f604487730ee24a7440b8e4f08ca121423e858b04fa0d0c39c427d84ce099415b8ce304e209f2578cbbd186a04a45784ced993a206a667cccf02fe2ec263ecc7d19d934966828c7e9a1b227c42f4cfb84e6472267cc3d707a60f341e28cf9090a360c23f8cf99d7e12046ca4cf784e233d623f93c299e718c430f83d7078a13441578c0699df393c43287f88f6f1edc2184c578eea1dcc62b8c7e98fb1dd43b98cf30ce631f2674c7770eea1dcc6778ced0db632b2663c02128a1327e71f8710993b18dc3b987710e6a16b43b887730c6e4b6a64cc02507c5325e725849f1c892ece7448bb31dd5323604080b6990f3bdc1388e5a989b4a7c2064c49911e19f2622c0df0ce2018261fc237021d30b631c800e976f16ac23b4b378cea19cc663487b8c62189c1eb83cd050a12545db8c3f10f6365c14c8d7c90f71214139887b1d192cce1eb83cd050a128c7468b37154a02c462d47418e8220f2326cc4d18923ab4752864d0eee1dc4318861f187a126c2668c2d1d0a362c24282730cd62ccc8e44c2d985a2c2c3ba87711c9e2184365929f0812103429880410dfe311473b4c2d8eee1dc42428c2d1af9317e145945698af1b3463e4c4d8c62187c2658c491d4a3ab47508eb10eee1dd4356849f193a33e2624cea51d5a19343bb86310c4e187c76c8c4d1892132c77c86ad093e12546744c4d9d4a3ab42428d9a98933a4476c86310c3e30f424d84cd1c9e218494f840d008239d4622c66b27e130f63bb87710cd61a8209ccd6b1ace04e46924c2d8cd6515c599c28b0d451936326866b19311d9e62b87368c9b19343b3841f0eea1dc4318861f07ae0f142658b33192e0aac6168701045230f4622864d0c3e30b43b887750dfe0f5c1e287670c62132c5998c9705561c0420f8229187a190c6438ecb28be14a49f78749005201c2616c64d0ece18c430f84cb16664adc6168c45893e3a82619c67704c530b63bb877519f21ab495a4b338c62193420f86430c4e3b5c7768ec1085231346aa4b0b87ae0f4c1e683c51cfd206e33594531615193695d92a125763ae43658ee70d962ccc20f8c2d103608c420f8767166633d4321938f041a18f43358ef90d5a193444d88651c9e11ec23f945b1d85206e95d83d3078a311437786ed1866206c2a9822b062530b6044828b2526106431e849b0cd630b413182711cb130b640a88a926b63be2599d2bb25692c2e3bb87710cd62c2c35047678ece2ccc3ba877107a60f1461693db0e0130b696c8e770e124e3a585c7770ee20f5c1e284c70cd60aa435147678c8a192c321877707ae0f4c1e6876704b60a046828c2c907f50b40fa47679892107c32186450c9651ac5998419107e327c115876700da0f5c31880f5155b02fc0074767879a0f5c14080df0bbe15bc3bb87730ece189c0138059039234145568c8d18be2c2c5b9820309d20aec2da839306560da441e4c9f8c8a192c1e683d70502312406f883f0bbe15bc3bb87730ece18c431384951a0a32346168b0b18f616d4114820109c221a463588ef071e1ba43a94c49993e08b4031805d079a0f5c140883f0b16190c322864b28d615bc3188627189205f467b9377092a33ec682ce8b1a0a38dc1398d769a0b09c413b8d7c99f7037c2ef87770ee61d9c6468aad16e631ec2da820309d20da404d934099ef1dcc3b8873898930f343b98771078a312264fc41f0c861914325946b1666106c20c883f0e92009c3b9863d0b161dc4318861f079a0f14007866b09a2022c624c3530e71311e31383cd0116071a599d45d166618c430f87710ee620fc2c587350cd6132c3258645083e190c3bb86271dce3b6477c8425093e3b0c624849528b52cce3b886310c3e1dcc41f858b0e6a19ac265864516663b2c0ef8c9d0eee1dcc22f9464966718c430f87710ee620fc2c587350cd6132c3258645083e190c31384250852311c24a8b32988f1ddc3b983d7079a077c623845f19f619dc1408c82988f1ddc6238ce928b651820efc63103bd32763bb877325953136014849507f52cce20f8c871a0a352a41fc64501be18c431386e328ce20fc76d849525dd20fe32186450c9651ac31e866b0ee21dd437f85550e02519c31383d707a60f341e2883f0e924ccc01393931666140c2d68c41838e0482599c6310c3e132c3bb87730ee20f341e287391a1a33dc1a986cd189a4f1241fc63128ce187c32186450c9651ac31e866b09961dc43ba86ff0aaa1c0406f86e328c615bc20f87770ee60f1464e8c411a1a2ccc67b883f0d9a0cac2f48c9f0e1e0e4c71fc8c511ca1d4a64ec41f0eee1dcc1eb83cd0a06517c64e82811c7e09c464686cd1d69519e32280df0dc6518c20f92bb28ce51a477e546b8eee0f5c1e9820d04aa262aa34c7770ee61b3468685030835519e06f86e30eee1dcc318862728be123c7628efd28cb1b3467754639dee4aeca2ec6310c4e3b4424a945ca8c3127c760545f8c62189c711545d883e10942148ebf1a0a354aa2dc3fb276f0f5c1e993b6a8af1dcc3b89456a5f34be472754598472088aa2bc7350e6e) (ReplayFast.packedGroup 6 0xe0c18c935e956b4e743a348358b86027c33b81b515861d1a40dc13f02ed1f7619286db0e1d1dde16186b28eeb161c19f817a8ee70b7407c47718b0e05da349c6930d891d9e01381c88e6705dc0bd878d0a5e15542e2850c8ddb09cc0518cff28891b8e2c387248c6b2bbc61880ff16b118c631c86628c5b16a4285461f8b8e1734285424b84960c0c116406180c24daa28dc061279d11f603093ca87b70184994435180c20d421ebc0610fb90f4e030851a879b01846c243c580c24db2179c0610c690bc603083da84fb0bcc1e382f080c320d403041df807610320bcc181173904e63f9821680c301847528bbd04fa1dd41eb83cd03be2ecc95d813905020f1423f8ec502f237dc7208e810aa609c43768c88878b2ef40ef827d079a0f5c14083c5257611f45d9413984fa04e40ef8bbd17660184752877726022e9c0158d051666154c6b58df1090a18c21e2c7770eea31f209cc7730ee20f341e281390c761d9c61a413983be04e413e8ea5193a003c30f86e319f22ddc1ff827d0c5a0f4c2a993850a5203240bd81488dc7327413e800f0c3e022c31e8c3d07ae0f341428c47177a077c5d981391d4a1ddc9c2929b01921ccc59b8d711c5638341398631974a31ea30fc27d193a206c13e81390c62187c26893848c4f263c4c5867312e904e631381df0271189e0308bbd1d4a12146b54139977a2ecc30f83c5156a1b8c0fa87770eea189c1eb83cd050a071c09c8c7c8dc701846f88bbd1d4a18c4313861f07ae0f341e2808b092a35ac14281f91a02368c2428b8880c32ef43bb87750ee60f5c1e680610dc63034689867505023242606cbbd0dc601843bb877507ae0f3433886770502322a5e9c5ed072a4dd25d4c3950ea92e9e13e8c9d1036317a5d2c6830d0a4722371c061177a1ddc3ba86310c4e0f5c1e68495051231f223ec6e31d2a3bf41eb83cd0502321c62b4179977a1b8c762406184fa4aec0918179186e0f141e9830f00c22ef413e8c9d0eee1dd41eb83c51036317c1558ca50cc611f43718ef088fb1ddc1e683d705021ab46828c6a82f30f141e9812304fa4aec187847d1d4a1dcc318862707ae0f341168179091e0bb41448cf91a0a31fc63286db289905e60bc93b6966709f43168627083614241f8852e88fb048c23e8ab58eea1dcc3b883d3078a2ad4007820d061627bc3808c36958b23943aa4ab3974a30340bf8cc290f716b40d0447d84fa048c030847d185204e40458d01193a2acc40d83d7079a0a145de86310c3e0f1426882af10f635846e68cf304e636c243dc6310c4e12545de8ea5166621ea559c3d7079a0a143188627092a2ef413e8ea50c3e0f142428d6119da1344157887b15662b1209cc3d7079a0a143188627092a01d45de827d1d4a327495192bb17a62cdc2428cf91b3a0ffc3738138966f1ddc3b98c45174e2cdc6624ba78eee1dcc5d48673181e05fc5d34c4598de2da40bf8bca97a709f495d86e31c5904e63188627092a2ef413e8ea5193a121467c8d9d16ee14a43748138978f2cec5e98183178d30f6676827c98530f34614819518892ace5598c611879317e77d827c988b1dcc3b88627079a1ce40c981c6987b1ddc5598c62985330a40078c358ee61dc4617c63b0e6930a600787730ee20f341e2863b0e6e065c1a94b8984e62f2c55287e1815e02b48e4447d8fc2048c30f83c503ea07e4045827d171205e4614800f26024edc68281df0ee631fc617847c98531dcc3b88b8b8c761cd40ce8736971318c4313848f0fc23a943b9930119f234923f0c7e106d22e223f0c7e11713048c30f83c503ea1dcc3b88b89031e064439c4b898246187c1e281f903ea022c55a81df177a3a943bb83d7079a2e240158cf905122e9c3398b6897134e445de877707a60f3417a8b8b0ce22e2255acbbd0eee1dd43b883d3078a003c980820d06161c0461b89970ce627aa3f0c1230c3e0f140fa817d03f2022c3ba87710c5a0f5c1e983cd0b861f849998177004e03ec0d9800f0fc60834470830b0e8a1c0436d8c3705da271a3f0c1230c3e0f140fa81f9014e1f843188627092a2ef41eb83cd05123ad43bb83d3079a1b6c17a8ab518d219dc6564ab58ce219cc63247e18c62189c24a85c3035205f475283d7079a03ec0d982890fc21f8c3c888e10e8a1b6c9c98119004e00ac07c8cf9156a33a4632809918a9301e0da8c5501bf1e443f0406180c21b3413e86310c4e2ef45d9848f02f2037c64e8ea910361ab477c4bbda56a4aec13e4bb3988a3202585c32b0ae61c4435a93c11199193635a8caf01c909f696c8ea50eee1dc4318861f07ae0f4c1e683c504fa126c26584cd0cd64fc43518c5f1cbd11f67758ea5090a364213ecc9d0c9a09f47378b0b08fa32743268eeb0eee1dcc318862707ae0f341408c85190619c424a8c76961732743268ecf1d4a1ddc3b893ed09421a9c1538dc288fb32743268bb284fb3a941eb83d3079a0f1413e8e5f1ce232743bb87750cc2107c331823107ae0f4c719825304e2113467a8e6484fb30f41e683d7050232749e487770eea198c7528b0b011209f4614847d192e127c1388d472746301a23ec27d1d4a30a464e87770eea4f2458580890cc608c476b8d551cae00d41388017277d09f664e87770eea4f245858ea5079a0f5c140866304621dcc13e8d551de6395c13880171906)) (q (ReplayFast.packedGroup 6 0x2f0c02482c5064e0eb43ef88b9183a13ac5d7940501f603f417a8bec975f081410383cb07aa0264559c289178d22e61058205152a07ec31983d50d8a1a543498c1501a62f8c26f88b9070a347477643ad9de60c9c105820502fe2a54162804906b607ec31983d50ed20e244138cd9077606ac4788c8f01ce18242758755183a1a043624373840a0fa40bf820b152a3bcc0fd8207079618a45598373075a0c741958bf3183e3bc460e84eb175a1f7c5d786e10df6306c2f2875311de21a43a58ef6975f18bc9ca4bad8c5e1be49ca437387d205fc102820706e60e141c1838917c62fcc3ef869d84522eac5d6869d0e752eb61ea83c305552eae1e586290e951a4e31983d50d2e1b121b9c3e902fe082c1028a950c660f541b982bb05922f8c60e86930d8a1a5c39e437387d205fc559820b040a2a541ad8ef30c5e07eca0483bb0f9a323c5c18c0906e62ccc60f437387d205fc1028ef304162a540fd8ab306b650243e683bb191e2e0c6048ba1183a336447183cb0c521d2c1f4835b02fe08141038ef718421ed43a286db0ce62fb41b98bc6974318cc1ea865d26c12e0e02584e9169b058c0d580e6956708143b7876d183a3bc460f4a7b8cde18f21f4c207079618a41f4874b1761209e02482c51b86058a1f4c205040e2d341c3820b14f63bcc319873f06ba209c5d7873907d2190c55982c105760b245b88b83175a1a5c9874ab38ae60cac3b581fb19b22344366871287d31cfc19585730e721dac103820b14f618840fd863307aa0f0c9b08bad059213ac66c88d107d21c4498b86e10d021d921f4c8e3040e0f543199361175a1cfc10286290c8a2e8477e87430e8e1b642df8bab15660fa499a873a9dfb081c1ea863326c22eb43228ba111c608143388ab31dfa1b343a24efd840e18cc31485bb27662eaa413c73f0e721cfc31083c3104e1d945c7c66b0e75209e1ae876b040a081c5a68387041629ec77981fb0c660f5437086f9171e049c18e87590d8a2eb416482ff99b6209c17f4efb910a21f429d4c038416081454582c918012e6e1028207180606045cd4179840a081c0bc4acb840a081c1048acb03022b6277ccc550356057a77bc17f0b863082779c205040e0824572817f159d3bc631983d50cb64d82776c0e50f221de2702c127063a38140f2417982f23012775c3cb07aa0a02773ce1f1db735bc2428e269db33aa4020885308193b5e6b582f29da3172c0e24ecf84de085a6acc0811ab13b2e0ff820303fa298c0328b429cd707fc101807b0141353619b81130b0205ea69cce6b1a9a08e469c4e6b846e08f47354ec585321a32761c5cf06fa04340e44ec183223afe2e581c69d7305142fe81f49d6b0ce43924eb180fe1e22756c0850f113aa602087889d4b106c277841c9d4316042824e95800207340994e9188ee13b423c4e8d81124fd2745c02907f13a262e384949d0b13c43634e818876106a652c019194939de01784a325f939d643384649ce3143c0904e6f8506266a732c0092711397e33793b0988f13b430f850d188e142a72dc66d08f1396621c863f0cc9395e13b8cb69ca7081c1048afb01fe2d8a725c7590d413916102820915be04b46094e41841608140674e3f8416081425d80ce9c6f1ff410b4e33884e08dc9e14e2d8b523732706c205040e01d47168dc100fe3832716c205040e01d4043808310f636926f8c205040e21ea6e6cdf11b9938ae2a885089c1b21ec70f4b9f840a08245cf4df79bee3a1c0428e1e9bef021c0448e0a9be3022403d8d8c9b9b35ec03e8e868fb706cc0f087e70fb5370e3e694089b6317b41ca81e29b470da43a24d9d8f2e001a6cdc2ed023909261248d4700e534162798d049b2f0cd4196822c850f111420c428385060f241434d958076128461c4d9180e201ac2bb84fd05e5362e16484eb0d6936161d286030d2e1d926c1c32b0ae60584a0180e48b7313942dc88849afb0cac3874d778c0607e26b8c5f70a1935ae2be85750835359e1d185fb0dfa1d926b0c08d097611d26aac66b0d491b2636493df26c120269ce88089aa7338c36384ff00dd352e33684c108e91f063e088489a8f0cc41164d079a0e34de69b84a3094a48ea69bd24b09424902692c3a90c0607da689c4f301f1343e36d913a9a0f4224840849f2105341616780c501e917fe1d385fe9a031a8467fc6a919f30b449b04c878be2321a67ac6ad0cf933ce198830a99df17f4a184ced9d7a1d12674c5d503911f663ec886699c713ec3634cd3854e4cea662d23d084e48c224bc5cd05e5124e24b86250925330e031817a995b1c0438385790e49329621383e28bff17fca1e4c9d815a014264bc5f30bf21432648c5a90a19322e126822a99134c843e24c878aee0f5a642c4a308c93206199872498ff0e840a28c7d8bfa07e263dc6010c061aa2635c2d306da0bc2634c51907c93196040878898c7082c10280cc966300ac08d4a5d841608141048b3114ba02bc5714c6189e21a6416886c698bf1094327840d10a3214444d46c189f61b0262bc5fd03e5311e2ba8c3d8bf20bca61bc7590dfd30d635186a91a1e08aa618c5a908ed30a623f8e4e981b0e6c2fb819d03e92ef63ff929f008237bc375822497671a8406286a2974f02345d2c66f08ed2e2637d93948eef19cc3bb4b598af21c8a59bc5550a112cce19e933695df) (q (ReplayFast.packedGroup 6 0x9d614580cc83a32cf40698b4702f302c46d2414d879618a43a58739040e07440a68185040a060c31483cb0e962d4c1ae85b504ea082c5318179169e13ac3b781fb07aa0a2441d939d0e1a1d1a144c207040a082456385670ae62d2c45c8b5084eb07440a68185040e08140c18621079618a41e185db0bbe17745a587df168e18440a681d1030a060c10282070bbe1f7c2ee869b168d05e60e8814d0306061410282070c660f5436281790bbe17743ef8695168d05e60e8814d030a060c13a8179040a081c31983d50d8a4d845d58b5306ba16d43b586430416298c1048ac70c5e0f440fd88690c2e2214470939710ae1d141448b43009610cc1ee837316a21c843ac873886e708141048207158e18bc314832b0db2058c9d38b48851309d4102820717562d4c1058a6304122b1c1e883cb075a2e845a88b3906561b6c0248b3f0f26058a13ac2050412081c56385710ae62d0c1d68b5082f3053410281d1030a060c103863307aa1b145d58b5306ba1dac340820b14c6082456381fb0c12137c2748b4716860ebc34c83ad0fbe2cf45a8838905760cac99f414d83a2082c10281fb040e0f2c319862907aa2b2c0a68b41151609d41b98b9b06560a2430484eb09be30045fc86c5075e1a643a586810fbe2f640bc839305760da499f4289839e07445658373173615cc1958275040a081c0a68b410b6e18840fd83cb0c520f0c34e8869119e0a243b286e10e1e1d2c3668178851309d40e88acb06e62e6c2b98205040e05345a085b703f61a7430b939719e221a4467832b04162a2c31983d50e822fe414493610d26190c5d58bd90e2605e415d80b10db22e0c0718bfb07d22fd2144c205029a1a0413a81d115960dcc5cd8573040e2d042db81fb0d3a185c43488bd0656082c54583d107aa0a223a0c68104ea07445658373173615cc1028207029a2d042db81fb0d3a185c43488bd0656082c54583d107aa0ebc144cc0118060a2435a8647177e1d04021825a8e834e5c6788b4c8d3b0744102814d0bb617745fe8bf90d3a1a6e34d870a8e1b19cc559470b879618a42b6469d8c420f2c31483c30c231d9430886210c66154426546118cde15b63a5873a8513190c0a68205180207441038b410b6e082c54586811756362c0bc88b5273a0a221d7c63307aa1a54362437384ea08140a681d1040e0ebc2b683730bb6177c5fe88b90fbd09d6102814d079618a43b582748adb08140a6820703a22b2c31783d10ada159c2b88bfb17fa2fd445c87df07d21c941d68c03040a30041d7820b15160f541e186430cbe2efc024832701ce1ecc647880b117a090c35a821d0d021a141558bd887d308141058a8b040e2d04319862901364ecc5fb43ad8c660f541d643af840a082c545863307aa13ac2748c0117ea0eb632c936086e707441028207029a2d042db820b15162b2c0fd863307aa21a430b88e119e24e5c1b98c0126c23bc432c8bbf17ea0b141938b8286e707441028207029a2d042db83cb0c521d2c0bc82898f6a19cc7758bc684eb1d2c60241d38cd61cf20a6c14d039f2eac39c414d839e082c10381d1030229bc2f0862f07a208140fd863307aa05345cc86c50d261a545d58b791726034c13a8179057602b426f8dc50ed61d646e987211b9e2e6c385870d0e8105360e781d10302081c1e58629029a2e6c0e981d1159615cc195820b040e060453784eb05921dbc0e785e103f60f2c31483d5107a1d2c1408b74829b082c103818114de13ac164876f0bc22b2c10281fb079618a41048bad11722e340a68b95024e0c746ff85670e9638049f2817884eb081c1e5862903a716d43a58b9c839f082c10381d1030229bc5658205075e0e540e981cf07220e343ef8b79171a1a4c5d68b99173613ac6c180490d3a2d6a0e8c205040e0dcc5ff81d1199609d41ca83910fbe1a4c64a4275840e0dcc5cb820517fe18cc1ea81d119961b145d58ccf06d2170c3408209165e0a24666857306560eb41058ab903f609d43ef85ed0eaa23bc478886919b2137c15d8cc90d32325213ac63307aa1b141058ab9040a2ffc0fd86930d2a325466482bb0bd6137c41e41d78bda2ea20eacd170e2507461048373165e0a2466683ad040e2e5c1058ab9040a2ffc0fd83cb0c521844164857306560da413a81d703aa07441dd8c8f27f23be213ac3690b8613ac1648573065620f430b81d3039e33c462a81ab04e90a261d6837304122cbc1038b9704162ae41028bff0c5e0f440fd83cb0c520a24193831d187632cc7788bad19961f7c275874b0e422ccc66786e11982170c2b88bd2875b0dcc1028bff040e0f2c314876b0c210a261b98bb1175e0eb41048b2f040e2e5c1058ab9040a2ffc31783d103f60f2c31483d507764d7c1f4939d19821d2c3928ccf0cb2170c3da8ccb0ce60a246384bb1840a2ffc1038395071a1f7c5d68cb2975f081c1b98b97040a2ffc1e5862906d218463a58cce87d34fe4647857117050eb61058ab9058a0b2461d8ef119950dce105820503f6081c77983e902fe0d6c54a83730c0e18442b385710ae6306c6048c1f075a22e43ef8baf1762336416282c917862e8460e4bb18c5e08141938b3317852ebe31783d111e21d4c3708720917318bc1e886f70e410eb6102820707060e245f98bad0fbd0dce10283e902fe082c54a835b1de60f4410383cb06e6) (ReplayFast.packedGroup 6 0x18dc3ac8cff0fc92ef614a93fe97630e940fa4413850e0934115822d0e16104a5d7c239046e3c7a5d6c47f27992eae176837502352ea6138808525592e9e19b857b264d2e962ba852e974300fc3c34b9d86d60bb25cdcd9705d92e5e19b811a971f223c3fb4b8d832e2d925c4c6370dfa1cf439a837126592e0e1cb82f096f34cec68c822a96e30ef41e483c7061e096c1164b69877e07e25b2c36f03892d6e2a08d6b0a112d4e23c8e9118792d361d186a896931894315852e96871d6439a4b1999522fa40948b18968316fc4344b1f96822fac0938b1e968304c40968ad6966714245a0850c8cd3082410381188827104c599866895fb0b3c07b469995fa422a334c4130cd213c434c86c4968317142974b3f90920f9a599c2d10cd12cbe3a5932d0e6d2bf6172903095df1d643804acb852a516255cc5c50b9a11da559c57f0e392aae04387889547151428447bb8b521eec6238478953f17141794a97888a106a329c6370d42194c3804a6f990e11e246cc11926560482467c88f108922ee1008e0482f308040bc414d84060532144c2010511074610181d09173020c6ca46ed80f61bb2399c5810e6522be0fe8bd2914f1db445d43ad87060eb20e9c20303a516e610185b891070d5c577406180560182051c07b014521660418d2e906f15c442c45e1859217821b9c2bd06e520d600e8ece904f004c68a481b86ce20d213ac57304e902a627580a884b3170c6d1425784b20f3c12b47e58cd6392a3f0c5731af91f7e198881a8f7719bc61847b584e651123c9c04104451dee2e187b48ee70e8475c47718afe3ad23a0c08d1c7d1c9e1d48d768e1b160c59946e3867e1b8a385c57917111b3627f87728d3b0cfc3b8469b8b0a50ba349cbbd0ca11a3e00c842b07c91a2e19d81768cf313cc07a4617884a3262308c3c1079e0c2a2f0c4eb01c632bc05445db915620022dbc30926750fb62b786450e210fa616582a8875f0af435a43ad86ae0c643bc43738d0e1ad2177c3cf07920baa13ac32b0e21074e1ac82c119b1073e67880e482f315cc195883682b708a4155414d859213ac46c40df82121eec00340dd8aa2143206dc4c11cb502a616486b2808b01140a68205040e068c7058e2704160f2c319862907aa35bc1428273015212547738aa48153081410381a3029a01141ea83cb050a389c7058d6f04e6082c5518aab14ce0d6c2db81cf0bc2082452883d108ba164c44187e5036603ec07e82ef153d01160a68205040e068c70581cf1c4e082c10480451db6387c06e8009011a036c6b78da51a6209cc24380ad015202bc0368e15288a107c0708815189a386206ec47b1749036e0468d6f01b23692022c205040e068c0a68e271c1601141388e08808b18cc31480db092a0f541e582810089025e06f80e6808b036c1028207034605347138e0b039e18cc3148d6f093201ec0ad80dd04ca2d9440c809702f201146d280a90f0d01161328813113e2064104804515f905e61048afd00520fb4698804b18d9056e7058d6f00f6081c1048b711612025c0bc815b288a2064409889f03a600a41f68d31009631d20e9c209161201160e98d31008a1e1a0e9c08d04160824720806d098219f42268e290d5a38820bcc20716e2025c705807b1b4a02b40548159a5ba511206ec1cf0bc20e1c22e8205040e068c0a68e271c1635bc03d80dd1b4a078c3f4888102b21dec0adc08d0416081413a41598b6a164a06ec14d040a081c0d18e0b1ade01ec0e78e27015a098c409889f0cfe19bc66f40db829a081410381a31c16073c7138d1f03f60f2c1ea82091ade0a1403d8b69160231e463780970b6e17841c3835b02b2387c5d385931b4a220c44080db01ba1f9466c883b02b606ca0accd1f03f61f840f187e90fda1f9c98c87910366074c26f81791072098c0ac881301ca227c164867c83a711848e4885f10ce0aec44f87890cfa011427580e483a30c9c41341cf8c520f2c3a581d1039e074c1028207034605347138b8f0e7619bc7058373075a19c410283cb0c6618a41ea8495050a2f2a1d6c20507960f541428bd686e70d6c105820507aa0f0c339825d04e6308454c8be70b6e301c05382ae85130cac2b9937c839f08140e781d3040e068c0a68e270c6618a4385866f0e4e3014338849517ed05e6145820b040a126c0bc41d383a2081410381a3029a389c0e983730e9a0a241458693182e1a7c71485db0e7e1a3c39d88af116219bc432878b1bee387c7058c3308c10a261b981d3040a0a245ef83af17c90a261b981d3040a0f2c31483ad05120fa41028695175630621d6c14d040a081c0d183cb0c660f543628c01075a382a2edce271c520814105863307aa1b1454b874d0d16229c44f8679013635ba1b9c1d3029a081410381a30e7a1ce4337873f1bee0dca1d6c25d050a2f521b9ce1f1c4e3b9c230930510bd074e0a68205040e068c319862907aa0eb42ed81d30e7a1b1433783731839176e24d820b040a176c34980d31b4a2eac54c80b117cd05e606981788bb718a41e5820507d31d2c61243ad829a081410381a30c6618a41ea873f05121b1460e873b0cde0dce70f845f092a303a144c73f171d07460a68205040e068c105863307aa298c1448b4f0d8a2eac39c86930d2a0742144c205040e068c0a68e270c6618a45d58b530ce22d1439d866f0929))))) (q (q (q (ReplayFast.packedGroup 6 0x507e1bc880f0c4a071a576c20303fa08045268e790c2a0ee41db83b10c1607ec0218ad311162b6412e8ad526e60e7c16782af05522b44340821d283e0bc41be837515d62b5c107823f101623ac45b87550eee2bb434b8ae6a83f07f41008ad3065a2b5c71cc20f1c71505e1b78352a8230704a1a8027023d500e3f893eb8ba2141a9efc1910b964e7e3f8800ea65b4e7c3894ed98bae1d2a696c0371039317e115830a986313fc9ef4b1f8e92070c2e585068f7b1e7c3de4ae9807230c2425c37905e20b4c4254ac7831e222e1b7932c90970b54035481d9a5a4d7a3e5c20103fa2ba456b470f840207fc10181fd158e015c53146e586622c7a30bc33127d502560208239004a109430b8c5f2806103465d84e31096214c3f9888b25ea0864328822504460d7c18f856b0dba3b6404a827b119a1b94387427b858620749e0827b052a1f2aa01c6170cea317a9ffc39103c52e0e1968b82a7eb0a541114ee79dce098a9f9c119023e17440e34b1f8af64faa58ccb1f16313b5e3fe879282ef044c0bb44d39dae134a9f8d3c1105922b636d88aca7cb0d5c9f253ef89fe1b1a9f6c5d7038d4f961908cdaa7bf0b7407a53db873e0b4417853cf8b061c72083c153002a041a9e5cc37263a4c7c199863f0e492d0e3358b42a79310a4a2153c58b8a15d42f882f2a7674ecc1fe53c380fa120423153bf87420c329dec20d23894ede2fd873ca7670ffc643850aa74f17d428653a38be60bca9ccc639066a0ce433353979392273420189d0892f0ff41fd8575092d4d9631c9364a72b26fc4c9867313854e4e149829b24014e461378c14987f109c61f48bb871a22ea65fc083197d05363b7814c915f1da445747bb8cde1eea1b9c4dd06e5038601480e0976f023c5db4c93811e324a6aac33705d91b266aa8cfd05b61b229c7c36d06a54e2625c841ca6ff4abc774537d8bf21c1a729c20d27e512ee04684ba8d1b1a34020929f0ffe10347298792a6eb12046d54bb78cde2eda649c66f19254db617e8dfaa6d715d43824307860e0a9499d535f83fa0804099464f8d0e193a634c01f18d14d0600f8fd2a66f2014a245335810601dc8015333806608dc968d2d10ef9394e118942a98cf394c633532b865e0c32994c3a90ec94c96038806d05b20952346c6ab0d194b7e3c292dea61f00e46324c538066314a982d30d0a7d39de0418e76a6034e6410b4b8f971e085a110c2170442098a977c29504e2021413152dba8220f9296cc07f006e073496c87829db7022476d4c15810230526e9c07f006e07346e98782823b071c08e52d98f8e04f2965d31b03ca1e563ca88f098db007c63652c5898e0a1a95ec39d0ec9355626382a71aa94aee92792b98d96493295bc0391c294ad623f92c09c6f08e401c8e36982b00e460a52ab835633220bcc76d02f14a8e14d80b8a5431544949c6cb240949fe36590e89f8f0bf48744efd8d96154492e41d38636074a77cc6cb23393bde8ee8ef38d96477a778c6cb21193bb638893bd0861062e044818a9dcf4c2433e47c1804a1f0276dc7d918311f0617285190f813b3e13882628f8312043e04b35966a20d275ccc29257a4a9a75ac0871ceb02148fd47d385321f4a72dc087010a486a3ecc47f0fb1392e2a8931e9c7f0a641334e378f0a5122262c4c509660bca46dc557098a10723ecc84710ca236c64c418ba59e1f640c54e29835204726cdc2090796081c1e88d9a9c4301ec7e34e1980623c5260ac7871829385624380771b55382601e8daa9c0b2f4c1f34e0184e237fa6bbc03d1aed37fe01b829927fd104e2098a969ba71f5c0c544438a8e110c20d4d6185521a923a0c39f055112ee3a084ba98e700dc7584a6f84ee31ca25dcd6109761064537841c9b8b08ec11146c38d861b0416e82db00dd008e01185191b55369624292ab283e118a6d1c08709422ffc73a4d958e0e320437f4d7d873607d26bbc239277d32fe2508cbe8bb71ab42ed4d318c561c92697c74b0e6d347e93f863f24cd34762f18efa9a331d6439b47c182121f041f34d17804a007c7ea4cff803e33fa68ac07d1b5533fe212930299e309cc1324cdfa5720292601c0211805333e00e807b04de4ab2666cc4d21a1316624d8c589997107c0384cc9890e09dc0524cc180f2505a659c7590e7932a611c8834992b08e471b945898f30b9492d4c7584de33aa3a6c74d0e0d31c613792a498df121c6d540df85ca01e406f4c6d890e01e46d54c6980f21e22626c277254931261538c34987b01ac3e8807098774ed445f4c33a39609dc7f04c3180ee1e1a612c03b264a1032610d18f0042436a60fc4a505361f4a60ec02526fd2fe62138bf8978f005c5e34be7806a2f9a60dc0352605306613887f91032305e59a92cc8a0b14c42824c1590323562607c4a5187130261388d58980f126c61c4c058076511a601c2e52559300699d832f04551d363a6869097ff00ec7584bfd80fe21325fcd43f19492fce2128f4c97db08ac99d832f04b52fae8ca823b22f12fa611c8cc697cf00fc7994851881a21449624bd7806a2f5a5f2c06d00d62f8e20f823127852e3e5c7867c97bf00542138c688ca71d643294bd98af605d25ebc42708191a2e345806e97a731244224617884a50fc30b45db8d1a176ca2c4af982a62be25e3c031255e34425e1c2cf05e12ef601e8bbc977f) (ReplayFast.packedGroup 6 0xf7c58b425f8402080c52a8a4f14a2295c035820f04be00447178ded007a20721ecc1f90c3218743b380f500d50de65298a5104ba295a11fc243276a23420dec0b5037a06440c683a1066204fc0df800f004e1d2475087de837b02d41d0813f0ee607d430c85f7037a070a10ac7c31ca209bc6c941bf841a0c2a0dec10d0a0d06ee48e825d123d06e6492800e832708045848b03160e2c0457f845f08063b1a05fc20104ba2c945798b1b165a2ca41078214816b07f410080b5123202fc73c8193026e2b4c0dc81bb06de0dd456c8ad704ba2b540de8e3915a106f69c19372837739e405f80b503fa08040c9813715a606e448c93771cf202fc05a81fd0402064c09b8ad30372080c526891903f62b6412e8ad508660cbc6658adb27061f420dcc1fd0402080c526805915a2016c56d8029001207ec02187c3104a06e40de836f06ea2b640d38ad704ba083c56a81bb1a0a2b9c56f84ff037e2b849e28ae3082e08562018e42837f080c0fe8201149a0f7c56e85ab05cd06e610081fd0406293402d8adb004e1d9c67481b88327080c0fe8201016a293473c83c905aa0b3c5698ad504ba2b640c98029004e016c3b3882519d22b6c0dcc5d115ba0f7c5704193817e07f410080b512324dda09dc0d501e902d610181fd037202d41418a84816b06fc0dc8165017e009c19880b5072e064c9a640b5840606fc08681fd02162a2447b8165017e009c73c820105ee2a2c12e825f150e2264541820f1bda50ac9b7808b1b4e00dc05a87ab0f8e141409d41bb87720edc3248811187609120dcc1bf021a02fc0dc81bb004e0cc473c81fb03fa0194109821508660de40c9823f15190de60fd83310866018c0b981651cf20f6427c82f30b4e069c1cb8c5e847f07f40c9808f06f22094173823e88670e7c5e143799d1613e40d8421580ca018c086810b037603ec30a86130c1e07f40218215011e022c6188bb917922f3c5e28bd50c920de4219885510e61b5c28f437987ba0f7c5e582e789f2124211fc79d07be1f120dfc749281e02fa0cac20f0f8608fc4048746817f02fc0ca81bf042a080c0fe81c106f22a144ac8057001d08560fe8027287e50ac1bc821385aa09fa0dfc195042a080410181fd149a2b4c0748136832b02fc10081fd032a0dd40df8919195607020dfc375021607020cac0bf042a39e40ca8331037e1fc40e181c702ca0434a1580eb00ca0f641098e53077a0c2a0dfc195017e39e42e885d50b1e06fc1ec82e68b1f174458f819487b307f402b806507f2209417483d907be259400743d992d2003a174c963001d065605f82151cf2080410181fd149a2b5c074888b15b2097456a839f1a0a06541ec85d10baa2b841748adc87b302fc0fe820112324e7a174c1fd04020df457586df0c26183c33b83d911ae237443f887505d2070c07d851c85d307f41008adf0c1e182c2e58ae508be163a0cac1fd04022b7c0fd88911d7e071c1788add08e62b942eb833308be1f2c77140bf842a39e410081fb040607f405f8195149a03a405e8ad504ba2b641b78b832821065605f8215011a002473c81fd06620ba407480eb017a01941e282130f3a06540e185d107f21f1441283df151b2fd412e8bda832b085417480bd0662018c0b28c5f077a06549bc81c6904b36041378e3c8f8b2fec12e8be08f3b2f7412e8bf685d302fc73c820303fa0b9c1b7837d06ea2a643ce8a8f0baa070c17487c384e209cc6b9479d83fa080c05f82e706de0df454c83750cee3a54174c1fd040639e4545825d150e2a241db83b301f60594086889915262a0c36f83d9041e237441282e885cf184c30783b70766080c0fe81c1038e03ec085810d0baa175c5448a93151e2a6433b86df07b22374412887505d2147c10783df150601a454640bf8402080c0fe80bf149a2a141bc82e6817f085407480bf026f0de413f40bf842a02fc075808d001208040fe8ad300c6019409b82138baa070c248810d036104de0fe8bc9179a08045698215011a01d473c82f717961f0c09b879d02862f4420b84031d3504de0fe8bb9179a07fc09b800104264d7c3e287d50312117c72347c39ada38742428e248f3b35a46fc84851bf9084e0fe820115a6084c00e8021178a042c6b14137903a00fc09b8e6b0832361a09bc20103fe07f43ce87a10f861f5c09b81890a62117c20b8ec6842b39e40fe82f715da507c731805700c60194a1e816502160434a238075042a2f245e78bbb07f22f2c1ef8d811b7237d471e801d1a592eee27c8891079203d210ac1fd1c0e09bc6ae8d69042a2eec1088d2c842b08546964e0783fe080c0fe8e071b4e37b401b942f26bd511e0fe941f15da398c02b943d287e018c085800f12ba38e44ab543da87a398aa21c961001d50fe4ac800ea87b07040e183c90c4a03d2731caed1cc63a560e185d1163d398e10181fd283e2a1457683311cf20bdc01381650216043474a9373150e0974545836f078a071c73185d5151d3a560fe820315122a1410081ff1506083c7038da71bda021401b8d2d1d2a50be3e293210faa02d412e81869cc7080c0fe8a9308f601a41238a8d07f20f7c6dc82931cc5507e5768379283e0b9aa15c20303fa23dc00742e7840607f40e081c701f6042c08685d715122a4c54c86df0c1e0edc1d9874511ba20941734aed8402080c0fe8a4d15da)) (q (ReplayFast.packedGroup 6 0x87405a8143027e0e8405f80a70662016c30a83b90762182c0ff8203018e032404580bb14d2317c53a877303ea29e4034860314e22a04201868909520a7c411887080af010c013805d00be015c34e8a6514e229fc325823f0e21050e05f805b03fe080c0fe8a630e1e24e40a180bd001d064e2018430828707fc02d81fd016a080c5318063167202fc49c8ecb0e1e39e430a861307720edc3058043167a064c436819503721b840e0822b028606620e0c939014e10c442e93b504860a542548198837b100c25441b983fa07fc02d80bf0e1e080c53189390332064c43688eb00b607fc0fe8b3d016a080c5318063167202fc76580a71cf2185430983b9076e0ec43058043045606f4466871116a206e442e93b504860a5498d84a916aa1be40a141b9886206e420186fb169506f640693bb048610c40dc829508064c6c5a586fd16a9064e0fe81ff00b6010c05a80bf0e1e3b2c1018a6300c62ce430a8613076e4d0c42b81bd168e08ac0c981b916aa1b8437c8b510c961c420dec1ff03fa24e41018aad14c5064e42b934300b607fc0fe8b3d016a080c5318063167202fc76580a70662185430983b70762182c021822b0d1206e4370931b11da21bc25484031696064c37d871116a106e60a184310c86192c5a885872875050e2018b4b02860c420cccaad168d02fe05a805b1cf218541dc81ff040607f402180bf14c63b2c0318c3116722d3c3248199168e19e468282d5167a2cec0dc880b116e338435b829904e635720dcc3b9076e090c122829304de35720ccc649040607f40ff8a630c2a184c1dc83b703322d541d181b906e6338459e8681059e0aba0dcc3a3066222f445f8831276a10c41218403043a2d2c0a186fd06250666324818c817f02d4198805b1cf20ee41db83b10c1607fc1018043074204fc0fc872703e206fc30e861b0c021f7c01381bd017e097c5388a75150201a45328301031a06e416882af0e821a0410e875504864ed4478418d8c2a0ee41d8860b0d061ad46508754817f02d409f83a103e207e430d87df004e31fc300841d0c3a0cc40df872700b639e40ff8203017e018c61880f5101e06e416786a7038206345bf8b6b001e09740cc8b92831b100c0c641c196de2e04007825d03322e520c6c1ff1b7a3b4c0c68683170d02fe20f81bd016a04fc1d081f90c361f7c0138c7f0c02107402d81ff040629e453a84031d9a01bc6de805b1cf207fc1019373049a02fc53441bd816a04fc1d081f918fe180420e861d0e4e016c0ff82030c8606f4031806926e629e453a8a8114e229a420186891da6342c35341bd8c8602d409f83a103e207e430d87df004e187419881bf00b639e40ff82030382085412f8301037a33e40dc41bd8c86191c0de43018662317a12fc06501ea203c1678b67001e2dec12e819917210856532806516b9070663f80b5027e0e840fc8601083a187402d8e7903fe080c0e08a6516c22d7c07a8403059e36f40c68b568383190c05a813f074207c40fc861b0fbe009c30e8331037e016c73c81ff0406192432581b9186206f63718a7e837329f407a880f001e0b3c5b98199170a09745cc41958c86192c5a885871901064e321864b16a21bec5ac418d85160a4c1158e66817f0a4c73340b580b639e40ff820105060854564405b816a0e8402d837503f60cb417880bf01d2064c0c6843305aa39e456381bd040232c428f419383ee18640e340bf9cf202d456383a106ea07ec19682f1037a080410180bf109601ac1668378817f0dd41968cb080b706f473c860f07720edc1d982010406010c14180bf043a064c1be81c1032a07040dc819306de0f1c05a83a10182317c0a281e700b507060dc819306de02fc14181bd016a39e4100820304520de405d80590a3d06e60c9837d06de0f2414180bf041a08740de80b5074239e4100820303724dcc1bc80f500b2187428f81bb831a07da0dcc0b518fe06f473c860f07720edc1d982010406010c61e800927be1e740caca5514a2293c0ca8a6083270a0c05f81bd016a0e8473c820103f6163c0e0818d032631fc0dd82f10f5606e20ddc3a1079e0cbc18083d8832706f40e080b50b1e3b0414180bf074239e40fd81ef03ce064c199832f060633f499481bb018201ac3b385d70e7106ee0e0818d0b1e3b04100820306f2030c283419385e2091c1508c5e817f06f405a83a104be06ec05f81c103ce0c2a05fc1bb04be0a0c0de80b5074239e4100820306de0c2c0a281e700b623cc1bc80c727be500c007405b850606f405a8e790402030406180bb0a3e002c01480590fe2016c2e885d5082e02fc9ef8473032502fe10080bf0a0a2c3a0ddc283037a02d41d08e790402080c63f81bb07920dbc3a0837901ea18740fb818d03221e7607a87d10cf213e42398417042a064a0ddc0b518fe097c14181bd074239e410081fb1d82163c0e082f1031a1e740dcc1b903760b3c166806a8f5702d4760879c84bf0a0c0de80b51cf20bdc1e783c706660cbc760825f18fe30f43ced3eb0ecd097e0e0858f03ce097a0e0c1c1004e4fca2c7c18f2821097e760825f0182030c05d85078402141c28fc1b9037706ec0074507840200a4013876700b633a42e884730a0e20942828b25164e0f7c595450796122bec5818b0d15fe2c04582845f0dba0f7c93345058402209412e8b131622) (q (ReplayFast.packedGroup 6 0xa4036806b07960f0c1a98045040a4d2c744809107fe034c281870d04521c1230ac6130c4218cc2688873041218543ce813102522c8a3e2c0230f8a007401088111ac91f1601183d107960f541e18d75003620446ec4023804618cc31484988d9f2a0443946c98626118404d864f813e2942230c20b040e08241898ac9013a292a011ce990046007c6bf4453846220d2011c023024b16a43378045103a11da011cd7f0046373443983cb07863bac0398461062604943c488670c9e382c70f8453259d193e6e688731dd601cc2308313024a4deca16407380e629c2189c20704120c4c56643d9811621ea189c20b04122c0404c8a58830f01e44398de71b8206ac0e6818706262332039c20b040a081c0398b4501322a3a039c20b040a081c04f809d14c5008e7758d7f00f201cc1ec86c90902193c74780231bb51b2631786290a5e01e410582071bce3b943e281ab0a32220453b464f98d2219c0be83cb0786114c52743d99b3601cc6bf8c69109201e428783d918a211862408ea287b336ac2408e4880e73bac1ec80731afe0d0c022858b10e600fc002848108c23a0c960850f1d1e142436585511d2511861a18205040e20921ecc20b1dd621cc1048e871b1a39241378a71024a2972039ceeb10e600f400280731af2397424088c904de38c2039c20b150605f410283cb07860f6406680cf0516126c03984811af64bec229c58b02570d4c0224073851621cc018800504160814104812b25f234f471a846110be210464c841f00e608a45f7812516410f667758873006200141ec8d231a7a34d4240826f11910f660048a83000a05f4105820900d601b4118824d083e114c36483d500120f441e583c30c9e36646ba8d8f07b21fd43fc888d108e194436783e487b33664663821907b23592327c48107c6210c4228849111a4a7440b87fb150a38d472a8e4d1c9e193c1334a8580120f441e583d50786082441a82191d1e0b8417293f31bb92a0e43980371b8221cc01b803d1b5a00c46938d5f1b520f2c6e787c11b3e009c5cd8668950300c401b8d2694fb02346a54a79811a390252eca5d14a129c61058205040e2f2c59d809b150929a60598a54919321cc102820904ca2c045e588c9103129861058207157631dc04c8ba294bb081c1048ac901362c0252bc873006e01ec6ce4a55a5ba099a527c481259d234e439803d007e39a2466c037039a5032095c873040a0824095812f15b92326092878691330a4c4c9489184de098a445c03b0f0d116e102820708b5220604e8b6c90eb31c4137938688b716ac04781a087e318bc319850907e2116c6558b3290e7097c6f9486d8aa2106a17ac25f07a208141e5820905ea37cc7598e3b1bc20b9458c485d80fa234a418c5290a11209e03c8d5a8f6f367402a467980821e143c9425f9afe20c402283cb0786097c1a98205040e1eda12fcdb504be21b442e8dcd106201141a18e7b1c763504137826510321e8c41384851d55097e436825f10ba3bac310820b040a18cc1048147005203840a4806b099a14c49b98db51d3a19e442c486d90ba3a8a12fc6290c6621742488eeb106201141058205040e0f2c1e18e7b06a63a8c74c8e3b1b6a0684978848104de002412f8d40877321b41dc8e6c90db08dc11d8e4c90bb20c40228205040e0f2c1e18353103a068242aca791552027c55e484b8416081410386791192212c62d809916f9212e05680b118151c3e38792f69077009410c48318b16081410488310b563a8c2828db5029214c45cf8cbf1d3920c61e583c306a6384473d83d1040a081c1048d7f0b523bac41888111bc206ac0a485031c760bac1378b63159204045b648319d4635fc10282070c6618a474c8491104b1204622826f1c75208e1e583c30b5201141a9881d1be114160458df088a718bc105863304121414229481d87960f0c04783529023081c10485291661203e1068dd09013005c11b92b08fe310e499c47df8a6223523e5c485052633ea3e2cee51bce008c75d46798416081433c87c50f96027c54280b315391f2e1058205040e29a40598a628f8b0814103809d015e026c59d46798f86026c33c47c38416081c553809f14e91ede04581a08f5735240a98de68f3b188431984cd040a184c52e8cb9024e304a3b9cd451b7e39dc76a47678aaa0c32309c7671d92184c76a47678942129476f47399ab21c3e94c8dfa8d4f32fc23286131b9519e6102820716fe02b45a34615840a39145f84613893e128c6df460f9936098a305c2530cc9164e01792af1a11163e1498c948a5700ec998450785ca08f431a450580d609342284431894a104220bc03326fd0f661708668877308f411d8e30876f06841a943b385261e4a1d8c87b06a50de6310820b040a18cc06680cf054e132a189c58b06860112180c295093e472212fc20b04122f92121c52b0a5a0bca10ac5d7039107c619d822e838318fc333419983324cec1d282f0837315fc2844199845a0b3499d41778b0205da0cac2d901f105768369073093e41aa0a1c1fd024e0c746e1815c819315d42e782f2818f19ac96940bf8742052c0f940b5829607d202fc10d045d01762b7804d0c961edc072405b88be16cc41d88810b25015e05a833102860e8409f830b016a050c09f8331040607fc1db83b90c26016c10e83a1061e1b8402b81bf001e) (ReplayFast.packedGroup 6 0x321a12fc023188d096e0118c6a80c3008c030422d8046146a114c02308f9082e01183da8413008c1a8420780460f5a102c02307a507ee011938083b7008c17941d980460bc20abc023083a17cc752850916b62a7a0aac57f0dc61c94182814a82670c2411687050cae0cf42bf872481b7023406d412b8ed20e3ca044125804617142a88ea527461072039c33102f5014621d87b8804718a4011863302560fbc0478494808b1d64354402387e21f14011825b06f201146af8daf1022367c3c387f91b9e31c46d44045808a096c02881251b1235ec68d837907e204ac3e2802310e618841058205040e18cc104845b102213346c68d6509420f643c387890b16206443381a31c9e0d0c52a8265015a296c53a807302ae0d9427088a0824b01140288d891af6346c12d837907e204ac0be87c5004621cc310820b040a07ec10386330412116c4088eeb099a36346b284a118162f341ec8a91168e1dfc16083650b664c840da80b915be1f8c14b815507750146022825b0256116c028407387e21f1443981290f12214c2054051804621cc12f862f0c42082c0fd82070c660f541e18eeb099a01cc234884b03b6076430980af05521a04092812700a21574370881102662a945338aa109b2170437d86fd155e1e3c3b6857315621d5a099c6e100a201cc4398125024e082c0fd8207026629cc55b836504521bec37e8a9b157e2b0419382bf0eda4dc2099c6e107a2082c0fd82070796027c53682290df61bf45328a7f0f1e0bac19382bf0eda1d5c53588f106be3362028c87300e60494094820b040e2152022c46d080201142c58205040e04ac0d183430412008c10580e104b60de41f887c510e601446bd8d23102235940a992ff0efa29543e3879905160a4c6bc933b04560bdc1188c9d0265014620080450b160814103812b03460d0c1048023041603841f8881100a234ac69e8d5710ea34d2028c02310221004022858b1dd611b410282070256068c1a1825b06f20fc43e2887301b204940a98ddb00a22952092c20b04120c4c327846080a311b40928eeb0516212c06c825b0f8a295c0118205040e1004022858b02560684310863309a20034104820b01c20de43e2887307aa0abc33581531ba201445f683b888db0824011820b01c2096c6af8d27004621cc105820910223bac6cf81530d910de601188730416082401f837888d3081c53087c3013a026c5b543f19c5a04ac102820700ea06821ecc7c525aa0f621f7cdf102550f662328d8c808b04ac22d804486f300dc36780e11b7d01160958205040e0f6402282af804620446f0404590e6383409587c504be18bc31080451d9236fc741803718ca219c232940f0b5a184c157855c808b01146da42f58aa2503a022ce7b0412008c10580e10d9e383477582f50686011217ac7c50f12219c07d812b041608142d682f506f2119452a80b115290bd643987ab05e90de63c4886714d21192022c12b0b5a011217ac20b040e08245678a5f161202646c6425b8a0a04aa0c3c4a1271904ae095825f004620441e8862f030e18842ae83c3061e0bd2095c02307960f0c095800b06a6011412d84391bd2140c2d483ef1ba1096e1048023041603841e8812b07aa096c1e583c306a60114015825f030e0c3c1bc43ef804618cc31486371c4504ae1e583c302560f0c12f818707a20c3c1048023041603841ea881108da096c1bcc22d08d20fbc281837887df0fbc1f8446d804637a428187f087df0fbc43944698772353c69a82391a750fc6439820504122bc21f7c3ef026204b499743ef90e608141048af7024e2f02157c3cb0c521d2c5a14187830e18dc15783cb0c521d2c1e183531a310de61e883d504b60f2c17682070412350471d8ea71d66141c6f042af830e0f4401183cb05da0abc1bc80290412008c10583d107960bb4157806d1dd60fbc71d8eab1d6637846bf82e504ee319a1bcc0230c7e0f441ea825b0c664d8443982091a8238ec7538eab1d5e378411e86ad15f10abe011802b0cd10a16480821f11f9061e411825f07a20f0c142830b0046061c1bc83ff07fa11ec20f82af0aa20fc2157c3cb07860d4c022858b1bee1f14469878910a6219c1578531081e3a0c9678ec8855f097c1e883c30616188410582050c660f5498f82ab0996034c157437987960f0c1a9804504be0f44142830b0c42082c102863307aa140c98f82ab07e2132c069837887e3008c31783d10e0a37a4392418787960f0c1a98045050a008c310863307aa00240058029263a0aac63184d1030e142420e8378830f1b3c1e583c306a601142c58df7004620443e285310aa235fc3bf87d507e2061c70f43f18f8a1b3c3c488670d4e1dca1bcc25f07a20f0c1858503055f18546da4285841a18f41e583d507860d4c022837908d219b4236828514f20aba1bcc023041a4c743ce800906f215446f483f108350de631983cb07860d4c0228e891dd618841ea84cb06f20abe1578d7f109636d23cec023041a0f2c1e18353008a18f43198e890f3a1cbc71688110f8a18bc1e883fb07fe143c28186ff0e4a1c3421c822b051620743bf929d0fea35bc71387b51c151fd63e283d107960f541e187f51af638d474780df1bb92076439803f006235123fac7c50efe4a741318d7f1c7609dc755479d8c42008c106931d0c66082410580e10996)))) (q (q (ReplayFast.packedGroup 6 0x18ec4db84a1093e216e85886a910ab17ec9d3484b8a46142241fc331106b0e8c18648258aea151441f4823859a0aa240ec57d26b1204612d841b083217e4401c4b103b51fd6106800d0c7605240a787f1066203541868b4d21611fc610681492852053a3e2c5090be2142a3e1c54b26ba107233cc237002e19e20acc26f003a05623dcc20d0086012c02489c912f2197c12b44e589ca16fc07187470f634e743d847ab821a1422081c1030202245a293c52713291bee5228a2f0dba2762364c63909ea13dc3304173801605cc08d46af841a42f48608f27218610ac11d897e8c9f11542eb86af1e8e3d24212864e8d5f08342eb823b22f610ac327ca0b0c8e28222ebc98b131a19144bf452d801601b449989271236192c7a6804d11e5134e169935288ef28942018a0a817f02fc0fb425b8f1e17342e7828304b611dc50e89a9013e14b212dc78f0b9e173414185d104b624f4269919688ef096c8c385d708ee096c32786d5237d193e141863b001a1e3c55c85cd04b609cc4cd84852325175e12d8fdd0daa11da296c25b1f9d11de364859908ee142a283d0c504e63eb223bc50713b2141c2e889410b9a272c12d8283132a19dc04f8fd8876b2b0c0d9425b84b6141c005800d0c7614b432783b50ba617242e785d708ee048414191fb21be09c4293464f8c3e14b412d8507001a18ec32785c908ee0a0c8fd82711329193e28389cb04b6276433b86fa8a5b096c283852d0c9e187c4e584851fe1193e296825b0a0e09c437d452d84b6002c31c861f0b8a3fc41388e6f27ee0ffc296900b0bab0b947d845c584ee12147374527933e040c49e43b58c3e0ed4172800d0c7649342cb8476876b096c283800b0c72003431d8527076a04842ea85cb05060ffc23b85c527ee48bc24390028b8b2874509899b0dbe09c490143b58a4e096c86890e704e20ed436f8283133d149e2e2863b001a2ae4287825b0c9e09c429390df01121cec1a182651032211c32e852521b5197601292a68c9f149c868425b84b647fa2d8c09f1ff1096e12d85d10c9d096e14185070b62096c4e7800b02422654137861f06db002c31c83ff202240a428c8fb684b7096c36485070b6217342e287ab06da265426cc26f200d0db631d836d0e6a0e7426c45b18a0e189430c800d0c761ee43588ab90b9a090c803826f0cae39ba1dac283135109ee87082e524a9096e1da85070b62250412d827b12a61f0c321865b0cba25444a2856f0d5d1f0e1da825b05b618949b0427b8a0e250400585cf04f51abe19288870db64cb212dc50712821b244a98363129e0ed42d8820d0f7217344a3825b09c60ef41e483c704aa190c3578ab511691abe10686af10b61a04155893e8f73002c13dc1210d61096e28389410d92254c1b1894f076a16c4005827b0232048419d85c5128e138c4a9820d0c761cec39a8747073a096c46f427b8a0e1ac44a0425b84b6076449e82cd04de24fc13d8fea876b1b241da437b86f60b5c140477389c61ada364c5cf0b92142a358cc7921c50ed628386c90f1e17342e287b9076a27644a0897906d207fc119823504721dcc28389d90ed616c4106863b0e6a1d1c1ce88df11c64f0466c8291135a0aac34086970d6227523b9c50712820f041e484d986a605f43b943b58f721e3c2e285cd0c76003455c86c90b621f0c11982350472083c14189a9127a266c4d1876b06c607fc617839d076a0f241a9817d0e8e238447187e319b206d4148809b13260b3c47d43b586c61dac312839d076a1a043e289a50d2e1a544c9899d05260a442ee84d908be336443884a68f8b1a041b184e3262e0a444c9869f133a117c92443b5841a1b1415589a51326138c14a83b48f87401c13787bb850625d23dcc78f0b8a1eae31d873a8f3b136422f84a68f1f166428546cf841a0b2c15546c98d921b3c1728507050608344ca878184de3faa3b9c5071396276440d86fb85062652367c20d23b91b26283800b041a4324090820d0a4e4322353c98f0ce6262a334cac304b1195e9198481249118be31782711fe611fc7fb462f9fa211fc7ea45078a0e18bc327c5cb0a1518be13e862f0a0e002c31d811b066e0bb41b585990e7518ce0bf83bb0fc606ca317c50700160ddc2eb827d172e0bb2314c94b07be251a310c62104ee09bc8af46219f9609c47df4615933e027c50946138132026c4cd451b927623d44a7800b0c72083420f804d0c9201bc3328f5b0c2e087c4a1405b8bba136402d45078a4e09f2282c33905d91386270826f2436120490544e1a34a12048d944d392a619dc4a344c587364d9a02bc643041a015c69c8e2f047634ca25dc3290c8e1c420cdc2c901c9008e01585290045044610683090aaa2cdc0a5814f0a1a04440cd449790921fec422929d00ea09bc59a447d883a3a942f981da80e705240a7858100e5089e0f38148827b00f41138803027911b60b2814888d3175c1be81c488c33d1422dcf7705ca3caa219c66b19650fc6276844707f50fbe2fc83fb09da0f2a1edc78104c90f6633784ba8047008c28443d7a5e61e4a1eac4ef09f61f921e9ca030c79008e01193b287a3008c21943cb8046125a121c0230485032601180c88787008c9ed43b980462d4a1bcc02327890d460118b828627008c269419980460662179c02309890bc601187ba855f008c6c842978046) (ReplayFast.packedGroup 6 0xcfc005862b0c3a0ccc1e383bf0dee1c743b2938b0ab21574948814703ce4fca2c6c20d1ea618ac30e82ff077e0a2c10f85670dee1c742ac87648acf0ccc0e889f08ab318ec35c86a483a30bfc525846101f60bfc1068333079e0efc24182ab1eea07444db89e3043e3d4a0e8c76905fe096c199833f078e1a24341891f135e26fc1c784ff0cb223f44d9874b0ae2270c1b181d0890718ec35c86a085ff096c005820d067a0ce4199833f079e0efc4bc82ff0ab21c6438e85d31306159c30e848315260abc155876512ee26443448f748acf0cf42e989830ab21c6438e82ff067e246c100833912f20ccc4bd825b001a18ec18b83cf03b61764469865913161dbc26e8a670296261c4668567227a058437987c90f9a26443f388850bea180c23c898912ae44cc2c6838d03c1299e4c58983123625ec31d85fb0bfa2644350814712ae1a0c093913891a7176448d897b001601c44bf846111a615c407d85fb0bfa058c4c8895715221f241c7812701ea1f9c05381e48ba71c642ac833d0c720ccc19f85d3151d1c6617f833d00160ccc19f85790b0601c446945d38c5613bc27886650e39156617f833d067e002c19983c7079e1c642ac8a8f09e613c4276806b04fe2a1a2acc719067a096c005833f152a299c03884fd03b61d6c38c825b152a0cfc005833d14ce01c427e81db1306246c199897b001a18ec38385590bfa17c44ab84791312049c899845f1302174c39a4a67952a1c6438b82ff067a096c199833f11a6299c2a681da94cf3dc4005863909f213f45334a95867a1c6438b82ff04b6002c31c8333067e0f3c1df806b1ee2234c37b8a95152217f40ed84f709f6299e1fd841914ce25fa548c8f9001601ac4c1891b12f600340a38957019e049c534c0af1e25234e48d814b119a3cca17fc33d067e246c100833912f20ccc4bd8317078e0f3c1df8a91151a260c46986e10e2e29a427e84f509f623e44c0898b05921dbc54a86f7130e23342b38a9912fa0e0c1ab82fe95330d4c398817d00b6262254ac98b11f2260c106800d0c7626443508683055625dc06880b1211129a648d8a8d001618e420c897f009623e427c83fb14ad234e19e833f12362a4454688d3067225e41998639041a0f3c1df871d15260aac54a866512fe13fc5344a959306003431d84fd09ea10f406884751a0d2a4e24186430c3a246c100897b0c760f1c1df868127161ae4352855d13164d9494881470ede13f40f388f906a60b246c5897d27820eb2241c6431306187426b891b040225ec31d83bf0296261c46685e30ace44f437989910eca1a0435c86a513164d94948876f09fa13d405388f913020b246c588b3117a21ac6478869094e120c0714a9191a60cf419f891b066625ec12d81db15222a4c0a58987119a44f437993a713212a4e4698a910e3a0cf419f8333151e260c12d81db0bb2246c4bd863b079e0efc2fe85fb028e255c4c88127071a2a4c4bf865913161a8434191389527255c0218639041a003420f804b0cca23e422b80a701aa079415587ef0d0223bc0eb4a91867e0ccc19e88d3151e096c0ed85d90086246c4bd820d001a0f3c1df86e10e2e2a442ab86f70bfa11644c8895712fe0e3c093804b11f203dc05380d503ca0aac3f7868111de4c6a548c25b03b64e9c3834a8f84b6076c0fd937d151d234e021833d067e246c0058639066615e42c1857f0e36052c466897f08360ff4469842708524502547c91b12f6096c0ed81fb0c0217e44c881471142261c379913c951b13cc2778a8b91f22a26025897e950f26044c588f912ea027433a8f0c950b083c13f8996950308345404a83841a29fc540cf711e5e08e47984a7f841a29d253cc23d223529de50284fd121129d65f58237047a475a539c04d124d29c685e823b218529b6107809d0cee3f62535c2391e9529a602588f894cf3dac2128f6c94cb08e47aa84251ead298e11c8f2894c33d245f98f469497292c7a24a5f8092013c4824a5d8bf61cd2528ca5114ae292e1068a4a94b33dac7b684251ee1295e6628429085648b2528cf45232210a48ca4a4b9ea608e47b84a2f82fe43f24d1c977041e264a471c97b009e277a469c887119a013c7b648cd92f604b44c348c9933a100c4d048a19142279c093896a914304a4096895e910f44fc8a1842b1e6d22064a2894d0806252243ac10101fa252a439c91b043e247a2e9c3c70ba61d2a41ac20d065e20d2438c2db04b608342bd833b03b61ae412a485b841a4caa3cac1e10f2a1d4a39fc76f058e336a33dc5e70bda28ea085c10b05d5074e64b81d284cf09c48e441d383a6107405b9205011246749228267008205648064267801a18ec145829501aa31ec93041d3816e4814044820d001a18ec2f885fd0bf6033c06a82cf051646740e983430732099c155873510261a8439f889f0d564974138867a83a718ec39e40b7841a18ec05b85f10bf6216c0e982ac90b7423431d80b70bf61aa49028293136e128c93040b7a40a02dc20e90a1052600e48d8808902b2407205bc85b016e0834156863b0be217ec0e9c6a105a20aa41cc873c816f083442d82ad0d02423428684a1051601042ec9205011208342c585f50bee4bec2328a290fe2259c1c3886110ce1da498d83110f4e1ffc3c588f113c602dc3c981d31ab1216e902863b10e20a4c14a885a90e3)) (q (ReplayFast.packedGroup 6 0x1342539c5250a1529a623884730c6e00241ff433d8c7e4b9472c833d1bae37a2191c4e90ae2012c19180fd2809299e6c58caf03351c4e00f8d14864b0c9438949d38e2a076a45fc38703c522de37387528c4318847de914f04e64552439c0ad057603922dcc127063a0582237c1fd09be02bc2f5846e867f0cfc2c39326885f16e442b842e90ab0e6c0fc480d827e202e30181f48f9f39949c147b98b9a13d40ed47638b0e0cfc39046b38de61d4a271c4e30d6506f62f181bc8eaf1bdc6eb419b89d6066a38dc71b0e2e484c13b8ff48e3746bc7e9827323111c5e138826f20311ade2bd81da8c9b13b49ab45d988f619dc1ef83f92021159e2a6850c86c70e640ec4339803a09dc24286ad171d0cce31b8de485ff127c14a92fa832b13cc0ca42458032007c780412b8256325c12242858b0613bc0ed424582560bfc12d8639067a0cfc1b181db09e613bc27888cd0cca0746525813b94be29cc479412b85fe04ac09d8a4b0276074412d800b067a0ccc19f83cf00d601c42c193cf03b6091436387630a9a1c1a122c3cf01ea0f3c1df820d048a0aac006864d01aa180c38342458c761d8c350413b83a2002c19e833f079e0a1409d865900e203e209dc1d106660ce419e82ff02561c6c09d825b03b6190c31d8317078e0f3c1df824510aa1a8222cc2c7057e2692122c25b041a0aac2ab8459043e26fc16384dd0ace091440588b70d6e1d2c14093948acf087c4d6827f134511664e389eb135e0b1c1b988bf276a2a14122413b850a074412d871b03b604ac005833d067e0f3c1df845900e2196409d864d01e90ba64db8a230d0a28a209dc25b03b6083431d82e904b6076c53f800d0275147e005800d0a3d11661068f52850b04ac005820d067a0cfc0358f5303a2096c38d81db001a0a1453f80ce850b0bfc1999291050a0ccc17f92910aae0cfc19e812d001601ac0e8825b0e36076c321812b06720c5c1e383cf08b219642b389af01623c622b3c2c514ce087c23089b301f615c40b187cf101a09fc4d1824488b3155c31d86a508b226fc10f89ea8aaf278c10f89b688b311644d786871ee9116610f8f750d0627142fd860302962284534895a825b21cc491412b83a20bfc12d833d06660cfc021836303b604ac0968923125223cc026892708b219644988567252221cc2ab4567841a003431d83cf077e034406782ab0c061a822abc20d0c764a4435287190d0e02c4839412d83a2096c1b181db0256010c17f820d0c760ccc19f804914be240448484590e2e1964487812d0bf617f432686a1122a051c47b92910d06049c38c821f223904b6024890102962434096913d0de64e9c48a44598e3a11642ab841c86c715e40dc412b879e074402180f702561aac3268d710d561934106800d0c760f3c1df80d505d30aac9d386a084830d5c1b189fe82570bfc1068a750bb20f3c0e8804301ee029c2b382ff04b608340068333067e0c5c1e383bf0c860ba449189291262274c49b8769071e29fc06a8919055607f4340874b050224d448e8363041e0afc0958cdb101623943f382410eae0bf40f242e98e2e0f3c0e8804301ee159c17f833d06660cfc100804f0f72196447182e9025a049c50385fd12c50ba64e98a0f071e1da42ec800d05d2035453fc5fd1ae10ba6053825b0016003418b83c7079e0304174874b0502079450689990fce0d8c15f8cda93a7083400683cf077e180c06a88db8d2e0aaa3dcc9eb0c9a052c51a812d227a1bcc9d38a428acf010c0e882ff04b60ce4199833f079e24843dc804f11fe272407b858303b6159c32188db0cb2275246dc5d9139a24844e3820d0c760f3c1df86ab058e1374326814b13a204b446d89ad0d4a087c343911c91b7029c10682ab01821a044ae86b5071a4f8c0f2464d841a003431d83cf077e17ec2fe86a1055603522b3c5830e3a236c22c41d18ace0cfc19e88cd05fe002c31c800d0c760ce40e889cd0c9a10644e48a7f09fe13e44ea866508ea0fec4e586491efa3e147c583df272e117c4e7850313a529fe19f8339067a23340e8864d0666271c17f820d079e0efc53382ab11a6292a326c33f06720cf446681d112420ccc4e3862b09ae0bfc106863b079e0efc27e84fb11fe27541628a670556193435086430e3a1bdc0a589d1025a2a02533c8ff139a083400689ad01a2087c0588f168c9b08341e783bf25220aac05386810c992336005806b09fa01c22b3c2ff0ace2334533871714fe08dc547d19d0d96466a53fc20d1ded299e31583d50e3923362b3833f067a0bfc31588d3119a1c72469c6390d721992466c8d3119a297a469c927009a23cc466c4ff0fc9159e17f856714fd22160278a5f136613fc3438a088e33247c02488fc8b1b47b411e91828acf0cfc19e82ff079e0efc10682ab066616342b3800d0c761c6420f84fd09ea10f40688475110a341c53b4885841a012449485d3123d1c6631c820d001a18ec332841909fe13dc52f80d108ea24a448f88f30ba702c40ae458d9246238c02484fd1201159e439821f009e01244d984fd11f9074630e82ff041a0efc7a9858d14961c5c3b28567043e07422c6c3330b1a18ac2e9931f0e39174e315861d001a0ccc19f83bf0e2e1ae42ac9365252213f4067940f01691636230858d0ba6074617f820d079e0efc0e88a4b138a120c15545d38672) (q (ReplayFast.packedGroup 6 0x162c1a185a9041603c439242e985d229b676e86890d0e290a17fca2112ce2f4451440f1966e00340a4812302561b8431c8733004611b49a982ff09e6035407842ff9d4a135c0068681019a0acc5af8bc517922f7417f8a6d0d1228844b38bd18ac622ba536c991135629245368914978b259450f89b51532284217fc681001a0334159820d17ba2f5417f8bc5052a41da5e2cfe520d90bfe106909b214641c417f907a8d7718e431d86ff02561cdc39a8707072e0a0c0df81490b0e048c370820d0d762f142d485ad166e082c1a98ea507920dac3928733004611b49a98bcd05562f4400680cd17ba0acc5ea8bda979b1ae45e64bdd92ee26b44c988fd14da270a5eacbd5015a02c44b34bdba15a3eac243909297ab23dc48a8a9914ed2f4606b84f309fa29dc4b18a0f153226ca5e2c12b0c7218ec1e9899b143a0d9c3868b9d17892f3e4ac8971103624e235dc6bb083e106c005863907f618ec37f812b0e6e1cd43838397050606fc0a4858704b6142429785ad08da044c1a983c906aa4d4c5e28f75246a109c93c848720011aee20f86ff025618ec39b87350e0e0e5c0df81490b0e1c9435d8bcd0d72082a5e6c25b041a2a7c3f282a90be62f2e25a81da8d7718e435d8665059a2a7a5e4c5bf0b82254a5e2c965143e26044e5899b03fa19ec1ca8321057e2d4a578ca1d13362bc44a34bc3921e19144884bc18ede1db451f4bbb841a2d5c5dd823d046e478a5ddc20d14c23df25dcc3a707321cda530ca6514c12ec62fb839b033a07da5d5c5fb257912a620184a896ef0e5c1864a7182762a02531ca6316ee29c25d1c0ad21512e7e0e58531114204c44914a5b92aa24fc54c894894a717b49654a4d8b8e17c40ed4895912a296c52680b314a52bce2dd8af284eb09d42b993fb02bd168e59285a303b52e6e2138dee954f2a9c2844b99804e4e0a2e5c5cb18212e5e33785a908e12e567cd827320c105de19b8176972301045c84b938526356401c930682b70b341cf815a97234fd494c8ad2970f02047674b8582ca2d9a5c1c0cf176203425c0c2991dc24f5c9ad4b7f802e34a25bec79b108202941f381a91ce12dee1d28c7c96ef08dc11e90cc96e708f413d4b6f91d621f429f47c9a61a1f225b6c403015e4282443c403110d2dae99d825496cf00240364b63818233ba5b0c2e5227514161bb850496bf276c4e6895d153226b25aec9a3041e25644d5899d15330e4454c4a91841e2d5a07fc0fd01fe273a545c15115162a425acc2db04a91c7e095871e96af2d5c530842b084e46b25abcf47234608ec8bd4a639e5a298c7934b559e023c2c11c94531e052d4e3b4933e95eb15a42b88af496a3109479a4b4f846e08e47b44b4d852a0a6c81f4b4b968e16347af4b47846e08e47c84acd959a14ea5a2c20f08c23f5c11d8fcc967b3fdc562d01f04e23f52334c76907122b149f24163809e058a0dac3950ea502ae33481b4808f011c15d80ab01c92cee23a85a505091c0e10385a50e051c762a687e509ee076a384c21d0c861c2411c871d04ae310a59cc48b03b52cd67b283dd1e864ef41068f6904ae115411c842512fd2cc6321820d277a3d0c12b823912fd2cb631f80229657121c13b8c2707cd2ca61e78dd70c6e0ccc16d8666964f02341784b258a1a142c591c54b164314940ed40978582025a58fcd9703b12c6e27784fd019d2c6600f8e14962f00f4555440b884e006401a840b08ca14c42c592da96271f1c09a43e587ca103a588c165028d2c3e3e78cd506de0722401c14b0eea1c12261c4c31005031627980c4961b19ac3f286a905a21d02584c6cb1eed09160128244960f0bf409e481f81120214710424d8c56207a05ec24d01792c160418c84960717dca184b01839614c40a74aff8aa2055a57ec55116652be62138c1a95ef0d5c441882b06952bce9f0874495e30b042e1809686a30dac1a84aed8e521bfa575c5f309da076a573c5830e412b962fc83ca90db18fc0148a971cc22ddc14385750b9a17e41f881da887310e44364ae38afe4daa570c57f186d02f6115844d00521e3403784f9269602f4a1c4adf9f021b2c7bf4add877a0f241544adb890e09cc33f4ad9810238fa551c54303b5148e2918aa295af16ac245848d011e14a429081db034217f465341a1834e06841b78ce883bf3b842528c4f03bd2b562438ca4818b031457e4ad3852a5112568c4a309024e32111c32d061a0ef4176405580aa088a567c7590cd61f9468086bd27f92b3643e88ea959304ac182870488a31554648406b804e0594038806b09fa1142563c165004e142c284811f0236153c1ba85cb05da0cd41574ac39756047a560c37505d92afe0d0885503492ab64238aac957b162c96043e58a62504c1f24abb8b164f5255cc3c9079e0bb241dc239107504ce2aa8133166d2ade2a98156956b14a47154aaf8a5250b2556c86528392aa6a1b811a954f2e9c08d4aa58af6046a02ac0b100a9055e0ab850c9543107475281fa90170ea440548b78bca22da359c5e50d6506de16d832f03b1025e0db8099012d2a7e3ac866b0d452a760bf81b2953713a443941bd89b606f211fc647047e12ea54cc5ed01661a249654a958676094a26ec4dd280112a626e868706e64c2c25445df8bbe0e3c3748c9e836b170c1b481b495270e342f581e4950b10ec20c4a7f8be6) (ReplayFast.packedGroup 6 0x45c43ca81e1033e28043f4810b1056276c1ab834a8b4f106c2c2847c8ac328044d882950526294a142c285029d14fe105850c8953045c13e439387322b741a9418b80ae25cca098969072612a41a1896b041a0c444af838f0d6623bc37987690bca3adc89e9205114224642c084e7248a14cca078c910a1a082c8b8924f0b161cb426b818b168225c2273c20d23be096c752841d03b6074c25b924e895325ac4b98057041a0e4c188895f071e1acc47886f3282625a43b4800b001a18ec39b9443227a228448c817712ba0d5c18c8eb723be48148ce8cd9056a09ac119895912ae0dec54a806312da0b2447b447d84b611f21c9d41312d225cc4b585e500ae048c3f8814f0292256c198858107261c844b786e70aca2b3445b444d86f61a8a142cda101e308345bb405780ae1bfc095870704b603c41cf81bf0292161c28685f315d60a140ed84f10a1205242c3812b0c721c94399866508da0b349a943d1841a12b425782ac81e3015c37f80f102561c1c12d800d0c760f441de83c906e206fc39e81490be6161c371828503b6106c2798bcd019a324415943d1831a03c21e1c6650e4906a61ef8bba831b096c3a540578dfe03c409587070dc2003431d841d00ae1cf423c8371072e0d4c0df817d0246063435480d503521e546838a288353003406a863b0d5211e420e8d0712cd0636106800d07a20f0c06787e50559015e37f80f10a0a1c1c370800b041a003431d872d00ae0e041de83c1073e1aa406a818d288625ac4b9896712ba256c2f287530d1223b49e081a912ae0ae43348e791b920a4c73941a98256083412a86430cb60dcc4b6418d8c761aa4095820d0cf606349a982550086190c32f865b05d211340da88eb11da215c9e081a9136e281451184e7075d06a60d489bb1366158c26d8192889b19ec51d8a29138a283c52180b30951063633d81fd0c761aa4282818d140228a44ed8991138a0ae40598db727ca1f9c45f817d02fe3afc4aa418d83fa1da40da88e5031a06a44d689770a7e0b1c15f89bf06f6264a0d4c0b30d1242220c6c9f7139a260c4db82b927c9015e078872d0dfe141409587070dc208340df81230352015c0fe867b031a11343b48395036a23bc47287ef03ca029c58682ad14b62d7c1be81d9056a14fc54c89f727ca260a29fc9b127ca25da226c6e1001a280451489db12aa26441c3835706fa0c84226837b078626ac4e280d516ba02cc12e9058889b28a40fe820d0fca290c39f87e703ca029c05982ad1389063602b80f10dfe04ac383800d089a2804514895506fa07640db82d3059a1f9417489ab138a0354059818c889b19ec383812b037e048c370825b072a06d447787ef03ca029c9b98a5b05ff0df43a540578dfe03c4282812b0e0e1b84005800d288625ac4b9893912ce25741c485e506fa1d4c0ec88e500ae255c0db82d3059a0b643f2895901aa0ba44ad88f70162063612e907c80af0ad43b4838927ca080c02b818d11ee0b744b641a98e0e1bfc09581bf0292048c078872d0a0a1b84005800d035207fc17f844d0ed229242f285610c12510c1c4875311da23943c8853f0b4e0482304c6e1041a0e540da817f11de27dc3f78a9903ca26c40538b0d0559169e2c3812b0e4a044c386865912ba255c4b682c727c9158637081231492179417f8149083a1bfc383800b001a1e54a21835b07121d4c47488ed26321e4429f80fb08da06cc2e085bd12ca33944b4453f92ce083400687750d36010c032895711ee033c26f82c5161a0ab407280b112b5113637080f10e5a1c1c37f812b037e048c17f81490b0e096c51d89731402179c1c3835b02fe14fc30685610fb628c407d87250eea1134297453f8e5a28040bf83870e0e1bfc09581bf024628ec2f381e10fd621f4370853a85ff0bfc51d8973140228a450785e7070e05fc201856303c214fc43e87ea85ff0bfc52485a713e618244b14a4992d627e4304c17f0f29169e005800d0ac6169ca2189670712100c5b787528b4f158c3ca81b502fe23ac4fb887d080614fa078c6ff02561c1c370825b0c761cdc39a8397037e048c0a4858701e22bac2d387410e060bfc5248609141a28e44b88a270ac6100c5b781b4949324e44a682ff110225140da856316dd1d060cb941685ff181417f46098b4e096c31d87350dfe1c1c0958737072e06fc0a4858701e22bac37085c30e061d0417fc6090bca17a417f8a068e831bfc31d87370e6a1c1c1cb812b037e05242c380f104b62bac38185c306d207fc2d3876902461b841068a490f2a0e540da88e911de4e743f7874703ca029c3928b0d02fa0d4c9c783c9014e18e4106874125ce4e543328a99015a094c0318908949325ac4b38bcf12c5169e12d863b0e6a1bfc383812b0e6e0e5c0df81490b0e03c457581230dc228ec4b98a491452179c0fe876b0b4e0d4c1b789550b862f3c3818a0e979f158c20184db179d169e3b5825b15d628a42d38197040e076c4aa8a0f09ae170c2b18403179f4c1441c40f18e0e1bfc095863b0e6e0e5c0df81230e6a1b8414180f107920d4c0be819717a22f3c3ca89ab12aa206c5244bd192ca287c3cac67b072a1e525e2c6750cee2902548c6b1232d1aee5ee89b4878b08344c58a09134a2a444ea40f18e0e18ec39b83970d761a0410682ab06a21bfc09583c50e6a0a0c0df81490b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc16c8257121a033433080ad083e3c5c0878f1c851326ec752896b001618e4106800d130e0a1435f86c109e213dc5038a2101aa0fec53080b31e3d0a164c38a370c72083451a86630c8e3e4414a8f5a834f135c17b820d001a0a2c156815b05560b3c16880a71636033c4c382b5121a28d4503849b065201742b7804d18ba08fa0b4c169041a069a135c057041a019c0a783a302920cc4186875901e226ec085812f02d2069e0d3906882d30834149829923b504be14493bc8217003414740f1841a05a4155406792d6015c12d80f113f20a14085875b0eba1d640df89e70e0a04bc093892d0b0e0cfc0ed820d001a019c9de91db04d60aac4dd829920d20a3e07580cc84d708348ed93bd001a03bc0b480cd13760a64834406792d6049c496838703fa003417c806704d603bc0b480cd13760a269c9907684d7480473e820d1cfe0aac1aa89bb06920a3c6ea4067841a003413582ab1376087c1498295130e019c844426b801a03bc0b489bb019a0a4c0d3c295211105a6077800b041a003415682cd163601ba097c28500ae042c3ae81bf13ce1d644b580f113f20e1c1069121220a445489c829513760aac36782cd059e0b444d08987121a28d4138826d063608e40a6410b81e2042c51b805705121ca40d389f914720d743b58169041a0c444f3896b070e07f489e9121220a445489882fb062a05fc4a6844d025e1f9c66d82b504d604dc4d0444d841a029c14989bb074e17fc15482cf144202bc486412fa24202141069115008244f418889e712d6096c8208a93144230e409781b903f50c562c5838721fa0d2c2d7882f22661fbc65f81dc834f083418889e712d6049c3b1892c8217083418889e7050a03c402b8315034e1ca408541a7841a0c444f38a39089a274436d81a6889b28e44b5820d0622279c093892d13f200340bb8ac11456067c4a686d902fe45ba18ac28501e227e44b58057001a0a2439483151582067c517894c862b28e468789d085130834188810b13cd0a164b580f113f20e1c0fe8057077e0f3c1e38317025628dc142892d0512274419683351142261c1ab831506b20f8613f89a086af083415c82c71376236c51a43158ae61db41dd93f902be03ec13e4289850a24b40958a370eda0f3c1df896b01e227e41c38057041a0d5c18a8311065e1b843ac8987055626ec15c82890c86191c3258a3519c6281a18ac285125a04ac51b80f100ae279c450870502161ca46878a38850b04ac51b80f100ae0834198833713ce1c144e8810b0e5228e436d913b034f477417e9262821727e44b5820d001a28cc0d3818522e243f417e915881e3015c049c7310a19015e10680570216024c142814f02920cc418683bd04b618ec0788d2e850b083418881d30a1206d42bf818083a71b9c37589f0836b291c37989ec8127042c02b820d0c76024c0da87f1029e05244dd833101e21cdc39e89f90b4e47e48e9825d052a26842269240836b28ec106831113ce1ba40c58a37083604ac573418b841a44c417e91d282d3106c2c1847c8127324451d810b00ae024c0b49355029105a610681d281270f840498a3b0216062c33d8057137605a41ca820d20ee41a414a81d711de1fbc0f2812305fa0c520b4c0570316042c4dd825b0c7602cc0568a21121a13cc0ed85f30e7a0a1451d820d0369024e0b480a7031628ec1ca810b0cf6015c106863b1d6a36c43f487ed0fde20ac3c888ef0eaa1a0427387f10622279c3748a3701260aac1cc8bb913f214141a5835713a1024e16782cb05a224344d08a3501263152273c18b14760e5433d80a71b621fbc47787550d02003406a80cd13761a1451a82dd25a505a60b4805704b60834006863b07c20354066849b09e630e40ed8041007e17cc88a82850e790f8651d810b00ae08343f881d386221bbc4f341698216015c12d816903b6074c9ae8a20879b0cd45ce41d380ae042c51d820d001a126c06a87f1036b0c444f386e9146e0606095872082d328ec0058639001a18ec58d8a07025e126c06784f909fe0fec50a8bb3146a0f843419234825f003458d8a070002002c31c820d1442104427684f310a60fec50a80cd25ea0f8414587f1225e4a348e8410b831619ec02b825b001618e410691df240a4674085814f227a22840b4812f02620be44968a3b036a23ac9a183cd09ce49140c08085039a42342998561249e074c0ed8585144230e4276802507f648e22c2c00d0c76126c24f80cf24c2160627f86a08ac3096c006863b0ac230e424d847908ea033c2d284f903b515868ce801d201914ce10691df04b6003458d81db03a6493c2d28e5e8303015c0c043cd801618e42af85810b0a161c20d83fd140e28dc9229239084a1c420b4c05702d20606a07917082d3015c0c5810b029e44f40b489f113ce2e7c0be8381128606044f4872d0b4e27bc92285c30a6622bc26b935504150e0612d8c1082d3279c5cf863b0e6e2774a07850922e205fc4a1810d08d1042e02b9205041a477c0c5863b0622048c3f88149066203c418687370e7a0e04085817d010a15840bf81490b4e49143f88123233a481410691df0cf605a40da88ef0fde07941498679127e3de4236846882d305243f89205041a477c4e28955052a0a4c23492610fea42340b484b50799042e106831102920cc418683bd070203c4091867b001a) (ReplayFast.packedGroup 6 0x18ec4af895b043e062c27e84ef09ea23dc4b384750ba5062e4b693bd0c7208344b186650c920a3c8374129801613fc27d806e81df01cc0878ea500ce015c106844d088203bc3ae87590e0a0ab40df832f06620c5413588cd031604a44ab81b709e213fc27d8967027623dc4b1840301623c720c5c8cd062a002c31c820d123606dc27884f709fe13ec49483fb027614b4493840314ca3e12077c441089a01cc0c5810f1d4a18ac0338057041a0c440d380ef06764c9c021806900c60b3c09889df12020e442788b6d13c50e464ef89ed0c72083433089eb04aa191416691ef2156489414989ae859f081c31c895f12de258c18f82cf0cc225b43229256859f135c10684f116b2259c32184031dd903be1068311062a139c29b804301de257c4b7831f0aca0b3c4ad821f057208fc8f7896d0c9613ec4b142cf841a0ab434b896d041f191c92b40ef80860c54106813113da159410780ef135e0e9c15682a90bfe1a0434b82cf13c627ac4808647015e299a077c32900861874005828b05720e441aa80ef0eca0f046a989eb0c8e08fc8558293244903be005863b0ec2076435e80ef0d4a13bc037439185720e44194876d03fa135c3bc8cd90f22234443984bb120213fc4f5420f841a0f3c1e383372522083a29bc20d0622139c18a862b264e0f3c1e38337252214dc098820f935e271c13f8997041e46148328293231914de106895f12b6292c10f9185047a47ba220c44d00e6062c0878ea50c5618740338057001618e4106800d16360e8c1d38441186e12d41518697062248140678661034e03ac27c932704ae0fec1e3828109ce14e4098896312ce14dc4ac4539841a278c4ef89970a6f100c38b8b5689cf25ec0988956889b01cc0c5810f0c3a015c31c820d001a113458d83a3074e110461b84b50d2e033c33080eb229a2a0c12b85d6889b01cc0c5810f00ae083422683a7055a0aa461b869f059a0b3c888911f20960c548a6823912ae260c05788f8889b01cc0c5913d00e6043c02b875d0eb21c140df832f06620c544668a8312ee05a49de8b4d2255110610687650556184438243a3801a033427980d480e701cc28642fb813a0bbe0268b54840f15942b18a0a813716ec2df8a1280e7015c3988729029e08341d1814906620c3437c87590246062c0878067281e324459b807305f6026c49c895303fa179c4a8876d0c56187426b800b041a14ec98688c50fba20e44a085bf1a9a044c1778947040e13e436494548137052412d809a85f7096c2b28951013704340e1407382463a9426b82fb06b6026c2f3817f070e07843f5887d0a7618342b285630fb6282c07d807308922d2204dc1ff09ae25bc4b8876d0aca170c77d85e312ce13b427884ef09e60acc4b2896d12c623dc05386710c8a026c65142fb83fe25844fe89ff0bce1db42b285c31df5062e02b820d0dc2062c0a7883f0291062e370810f1d4a019c02b820d0622503c28685090e620bec0d385370882062c8b2895f13ba05fc4a14441821a3b441e393e685f71b84378820d062200344af89dd05f6278c2ff84f3135e24040668357815a410217dc95f070e08341ab904101660bea1abc95f0bce00340538b1b03ca277c3f58563080621f429c42fb815e26bc48083a703730b3c154410f821e4d5402b825b05f5043e02b825b06ae043c20d84411541043e02b810f06ae139c03381a7029e158422681b90c720d5c1f6866100ae043c03381a7029e44c423b8c910d2a50822b0c1b906ae190c033810f034e053c02b892313da1434394820b13de212c13e89c7220a1b6c5b088928a67083400685328373015c12d81b905f514ce15582ad059e033a273c25b0eb6274c3824357821e015c12d83570e3e1d6c0ed8ae30a1111f6005820d26491136375913c86af043c3828067034e053c1ab913c87db143440e820a86af043c03381a7029e0d26365913a85f74e9c0ed41a7973e228448c410f80ce015c12d800b0c7208341d1810f079e04ac197832d06620524188875b0eb2076c155881d00e2199c36381a7036f08340db8b4b05f62a0411b8a7885f708341358285069204a44b782fb12d90d26106893312620bee32391d6850b0a545a7426b92b604a448f41b7841a06dc142812912de256c135896c850b08344998931123e09ae323918b23760a548bf41b7841a2a04880823b2215069e1068957123625dc09481a72206443c14a9100834f25e44c6800b226a175c2be811f130a2d8436e90b6821f015c1d1825b041a0c2c18681490eb6069a033c05704b60834033814f02920e8c198830d0eb6043c0d3d35503b5043e02b8067029e08341d1814906620c3437c8a370eb21b8413581a7021e0a1418a81b726a50a169de820d04ae261c5a78f430476462a087c96b0746083418686e10df228dc0d389bb0722135c3b681fd001a043c0ec825306aa261c19483570ef233643c888d1062a0d2451a828507da0bec58d8a0686934fbc671890d140e013443943158c72199c27d8630821f26ec08781b7130e0be417d86bf0c610bee106828905260a642c64289841a0a2411d823d20ad0be600680ed01990a3e149829923d90a26106905f046e41ba0dbc3c9137625ac106800d036e0b641698257146a243406689a10d9202b450a8675013a3ea2087c3c913763a9417b896b0c72083400682890462)) (q (ReplayFast.packedGroup 6 0xf3c05481bd0502266a0dec8bd191e22cc435812b0d02135c31d84ed09ea1b243529291014e0ed41c881bd130d0e46005820d07210ed61e383cf058a0394026827f133102a645a939d117a323c19880570c3a4ca407783c71d4a135c31d82c1015213b427a86a52522029c071809907691106394850c837b260c0de897e876b015c12d863b0e961c6c44081c71d820dce0c7873a8153096c50c874b143a19cc1b3877b0e8e251c2da8ec1142d017619880570c3a4ca407783c7079e1a0412d805d146a362c0548645140e0a043a584f513422f1450a405d8662015c1d4861d265206e407783c7079e1a041b9805d04fe26944cd8d8b09ea19144cc405d878e1a0426b825b058201746c587770c8a1d2c50e84f51419017609584d70016083431d8a1909da13d436486a5144628249488403014e01744c5839186760e0e036825686e70cc407780570752187499483c7079e1a0426b825b041a0e0c160809d06e6237c3a58791178a038c0548ff91fd6029c14982a9137d0e0e1e383cf04b60e0c054867105021d2c4d44383878e0f3c14089a486e7096c04e874b178a02a47fc8fd9148209b42df874686af269433889a8866303bc02b83a90c3a4ca40dc83c7079e0cc413f88fa866304ac488890f078e1a0426b825b06621d2c48943318ce60d9c3bb88b5273a1d0c3bd86db0db223d447f84a9121506e627f81b8859f0274058862f1f510ac648688fb12122414135c4030e35087e323931681df187402b932900d203ba107c6b90c72198c33082cd09de1562034c6b90c5618e431d872126ca198c03484ef059a1a920dcc63b09e6043c06086a4834f00343958729034904c61c18af681df015c077812da81e3492087c20d0c7613cc0dc86a481df18ac39180ef041a015c1d4830d0c3a4ca43408ea5014e12d4039825503b20d540788d850182043c51b8987146a243432381a6821f2f04087812d13da28fc48886f10261069e53a8a6683271e4443793c101c6129c24280a88263083409891df04724672098c20d026104b60d3812d13c6064c51141a79202243c375820e825b135c09684f5034e277c50481938dd6064a0d3c2c5080601720c9c20d032504b6106812d13c2087c50c412d8406178c2b284d7025a09ac39482b10dd627ac0d389ee8563159477d853b0b7e4c3452088c5097509ae10689e9147a087e37581938c8e04c68f791bd046e299a087cbc109ae25ec4c68983131623e42b286eb0bc6080c08784f51302069c4c7812d0e522622096c79d0b6637aa087c97f0bae100c93b40f1896a003431d80d109fe1a92039c4b5001a01ca077c61d00ae0ea4091940f03e901ce15180ed01a101a635c8639041a198c330844f04a5019e12c85c30769015e087862b01de04ac39080ef025601cc0878ea500ce015c106875d0eb21be4034813101e204b40c981b7859a0aaa0c9c4f309de13b426b800d0c760e8c1598e910e521cc40c9896d12ca25c43389136832706dc10f826b136202b40c9426b8bce07f482080ad136626d44e1856306ba069a10fc357137d06de2f381fd120e241448989030ac60d7448781a78b7e1dbc3388ebd0e8d064e10681a6825b083429983a3025a259c4db8a230ede0af40c98909015a069e81f903d052a41220c9c9e3136e0e2c0fe80d705b229dc99e81d90ac6010c0318355125216e418e8dc2825b14cc1d184d7025a062c27e82d9267a2dac0ec804300c6190c1aa81a7016626bc4d9891f0ac6064c15885b8834f257c4ad896d12320e2c15e868704020c7498b418b8662256c05888f6825b0834006863b208640f48248403093e2d3482289b3021713d423a40f1821e3a9403980ef00ae1d743ac86f900d204c4033800b041a003431d812d01e2042c0db806f09de13d4227821f08ea062c0d3826b059e0cc481d8239208d0cc605980af11f90b3e88c84a1207909ae1068909136e155c056903c836f01cc077810f1d4a015c3ac86f900d21d74098812b0c5618e427e83c2834f083488b91090472450a096c00b0c720cfc09684fd09f213cc33283fb150625fc4438982825b0834006863b034e2c6c27784f5055a11d410f826b025a06dc024871912121a1c48741b7841a3cc479b81b71e7104b6106812d112a40f2135c20d223a443c11b8f3c843f0834156895711f2262c4c189770d0e02bc82441a7801618e43328a71123623e44bf81a7009613b479d8f3707f62d42098c20d001a18ec27884f709fe13ec299847502620cfc0ae81a702763cc479b8f391e7a06de24f8556834f2a2c48d415d825608340db413189fe04ac005820d0252145c5ac406980ae03bc37c87590eba04ac039810f1d4a019c10681a7067e010c078810b02ba01a40318131036f196c5ac41318262256c4b188f712da158c0db89670d0e100c058909c836f1dbc15d820309ae002c106800d0c7613b415989651d221ca43988971288616fc338835d0e8e237c4708791278221a407284e30a6a133a098c4d7001a18ec0fe85e7026226bc4f589df12021dbc2b180ad15361ebc3c8886b111206dc4f184ed0566278474885bf0e5227ba0dbc68703790576085804309ae002c2738129031604c44d789eb02ba01bc4ef84f30ac619244f1819327720dca0aec20d001a18ec27e84ef09ea24044f18475015a1a1c533815d0472418a0c5c20d001a) (q (ReplayFast.packedGroup 6 0x3bc0688207131a23e44c58a8d0592360a077c25b041a0aac06583c901de03ec0e24207814e3a9426b800b0c72083400680d109da13bc1fd8a5f040e2444487890517860b1c5ab828516151106076813706610a1605384d7041a003406884ef14be081c48288fd17860a147ad4207864e0b140728d830f6628dc3e6820702c108fe0058639041a24b449989311252159427784f30196198403688f3123e095c164891b0a5a04ec1948b4b050a08fa1bfc4ed151a2a1a198c631001618e406b84fd09f213cc53b83fb144a260c4ce804f066109d602788851416191c585426b925a249c135891c81df28944948a2313060ca4323827480b7263447c891b130226242b9805a8153017404986f905ee0e443ac8ea500ae18e4106800d0c760dfc05486c9062a1984227832f02b613bc22384d308ea034469281a70ab2124c1ab8539068614d47f5870f1ff102a614180a906fe024c1c8805d0eb2015c1d48ea50016083422084ed09ea03bc0df813f00da095c0e883048aaf23244cc44418eb20ea40058639041a00341fd84ef089203bc22082ab01a2349410481a50e52124a220c20d04ae096c1e4874b0881138e10682570a72401c2718a630aae161649e899501fa24722abc63b001a11d42c18b3d0cea117c51144e3931619d44ba44418c76003423a855906ae14e4271853711f102a61bf805d01261d6402b83a91d4a003422084ef08aa03bc0df813f119a056c05445398ac214e449e4535a14642442408fa8892718ec00684750ab2138c29a444186fe017404983910eb2015c1d4940f19221434692880d0e521cc4053820d001601b412b8ea50c562ccc08c8ab90556124c2ab890713020c0450143e18db602aa1bfc63900ba024c37c850d0e52015c370839107c213e439884fd00160fec1d4862b05060dfca078b33101a4fca1f0c4f909e618e4752800b09fa0fec3308bc10752135c106832d037e0f841418123027e129c23e81ff0b86095c1828a51140e282c50285651a39024e22080928b07285c51e8675200d15862c180990ac1160e47a809d128d141e283826f04e23eda02dc20300b5158e3218724889b3e247c386ad1f0906a6005863907fe241c48281a91215024e02b83a90c3a024c1b980b504b61eac0e143b584b6083400684ed01a20aac1e487ab03890dce31d819106e50bee93984271f1d024e141805d07221c14049844d046218e41da84ef09e6199417d82ef0c26158629c890685df08c4005806f0c72199431d853706ae21dc177890686af2f141ab4537841a3fac7ec82371e190bee118800b00de18e431d88f5127a251c17d8944876b015c02e875907221c14049844d001a3a9431d8475076a107c27e85590ac223d449e894912a61c6c04e8367167a128429b45618c76003423a85590a72158431d800d08ea156429c820d0ac61c6c59e881b0cee396c8138feb1fb2127c02082111099158e31d800d08ea156427188fa8a73184c04f88fa876b01741c88705012608c4095862b07691136118812b0c5618e427a83c28127024c22643e185060f8451344e58c2614e44d289a9059219c41b484e48a7308341608bc506ca409c7fc8feb09ca0a544e1444d80ba1c141c8875900ae0ea4752825b041a003431d873b089a13f427784f51676156427188f9036e14d2271c2830a7224f44a4871b178a027427145398506184c29c85619352289c38d8bc509c514e6141820d0a72029c1568d2502fa206c4ce80b11325156614189071432284450e89471cde19cc309871b09c72cf424f9026889b18ec39d839100ba1d647528057089a13b4279828309c6029c0658557120e286450e89f5128e26d473786730c2609747fc4557850614d42ab893d16ea254c04e85368aaf0a0c309853913522f1480345398506184c1b48537134a19c4803453785822f1427245358506243c47e8913120623d447d825d0ce216c228bcaf1120d139e47d804b1239138e69285af0565113602e870502560e443708057089a13e425d87270296048c031898b130e26044c1897f12761dbc2f18bc903fe2f3a031c20d05b2018c12944bb9d4a03b4075935305060c12226c057001a3a941d4805d0eb2113405440e781ce0b2415d89be894f24f4440871a889b083415586cf059a0c121f0ca39135209ac50643b58c720f0a1c8c05d0eb2015c1d4800d09e213fc09680a885af18e431d899907a6251440d8a0c859f003427f84f101a2002c27b863909f60fec31d84751d4a0b5c16d86bf056204a4182830113320f4c50282cf13650c0631c820d0c7601345dd8b5714ca2d5459a8b4b1f0a3e3c7ad8f8b04ee121c1804331841a192c5ab8f8f04e23da2182c98712ea260c135897e825b083416882aa81df0ea4106800d079e0c1415580d10e4d017602b83a90c3a003499481b900ba13c46c280a981a204b202ec05700ba029c096405d81de04ac02e83c7079e02a413f89a6815303bc095805d147e0cc402b83a90c3a4ca40dc8681037a286c05484f50d92362c505839119c2175a0dec09d0cea178202ec331040603bc0958bc100ae187499483c7079e135c12d805d117a4f0464781bd076a029c25a83e10aca503c28687290502071c5e488890bc62674511809d18a90f861e383cf146a315404e83e0876b04b402b41bd80ba0cc407780570752187499481b9078e) (ReplayFast.packedGroup 6 0xd541be826b060a04641bf84a7064e297c44b8b4908c2273a049c063059e13dc27f84f100ba187402b825b041a00341e1809306f61d2c1de837d06fe04fc35c80a8827f13ec2788ea5041a2d643718129060a1bfc0da8193204a3c3c11e8fde8127018c27f84f709e2017402b863b0e6e1cd4049839b0e820a0c606848306fe04fc371870703264032167c6bd05a20b3a1e1c05d00ae0ed612d81d3878e1d2c065c3c7077e18ec39b8735033a0d4a054c2ab0151024e31d87370736074a031c61d00ae18e410680930256032c27e83b50cca018c16c825301d6503c05f426b84d624a21dac093025634c2158cb4b047e460c11d91ba8197024c095862b0ac6032a0e9c20d001a18ec39b8735033a2ec4a0a80d102b70f2415540cb82b613d402b805d0126032c095862b0c72074c07783c283a7015c752805d0126032c0ad84ed09ea0ed414182b10c3a096c00680d1078a026425381d3038e0ef40fb43c585d226ac4d089a5133a26644c985e50592232405884dc876b0a0c1da80ef05d2406c1c88556876b0a0c0058639041a199403783051fae3c2c11b8fe882b70174049812b0c56056c383872087233f6c7fd8271204d0dfe2b0853913350b1e2838fae82b7024c095862b00ae002c31c83a1037e04fc0ad82c709de01b426983c2858f015c02e809301960e840ad86cf0c3a0034054c0d1015109d6250884c83a718ec0c8818f0e79056e049812b00ae0e840df805d0196096c106800d0c76074c13a80d103ce056c155427580ae0e8430e80a883a7015c1d0805d0126032c752861d03a60acc5db81f683a7002c02b809302560e840df813f09de01b431c863b041a017412d84af03ce04dc332825302b70f245974137801613bc036820d04ae042c09d813704e9032e0958ea50c5618740e5800b0c72083431d86810d461a8425a84ad05160e9424d84ed09de13cc15483e903f20b34332806f0e461c1c09f810b027609d406581379e9a3c2c2e28f8e819704ec31c800b07f608340658a611411042e277800b09e601bc1bf891a819718e431d813b0c9209d4598890507a62664044871b184a06f2049c05d0c3a015c31d80930d461a8425a940f2861024e02e80570dfe024c0da81931d4a0834006863b026e042c06582e9074a0aac36780ef079e18c40ad84f508ea074c22482c7237a409494085c5250d0b1e16386ad121e28644d2809d0c5d0b1e10691c123e640ac913927b04720b1a0e9cea50c5618e40bd802308a9056e02b805d0dfe024c0da8193026e042c06582e901de18c41d2820d05560f3c36782ad1d4a18ac005850100de4c9c62583b503a60e0c2eb815b148e1a0c51f4383841a49dc8f79225237a3e4c8128237058f09bc5c841d3929224245028a251446267404c86452049032e37f81b5032604dc0858ea5041a126c27684ef03a6032c15641d38c72198400583fb03261bfc10681d323de479c8f48425141e282434289b283a7002c31c83fb03261bfc16381d3235246c48c68425052a26ca163c6390cc2064c37f925683a718e4330800b07f608e42eb833b16d60b4c0e9871b012a49a490682732025074e4d589a50d0a264a085cea5001618e410691c324fa47d402081d30216126c27684ef07f619849359289004a109404a8239081a081e668821683a708348fa91c3074a0ab436780ef014e18c4944823911f2262c2eb897509ea06f44c0410b801a034408541b5841a0e84a13410b9d4a0834006863b216248a493e91f5052626ec4db8403094226cc08592848327064c0da8a36826f13cc0e982e9026e0cec031413789fa18e43308137050a494a09bc6390cc21bfc103409380ba1bfc7528057001618e431d809309fa13e4279866107f61a8409b88cd03a60ba40db8207932226344c385d70dce4a220e9c20d074a4a3a0dbc20d1696193c8dd41378c3a083409b82d904ae03bc0a58b6b01d62da2049c05d0dfe187402b800b0c76024c09b814b036e01b422784ef0d4203bc10381f9077e0f045b541b78c3a18e4106863b04ae198427786a101de081c0fc83bf0782094a0c9c1d314761ba44f341378742216a077c20d074a06da049c05d0dfe3a9426b800d0c76233404984ef09ea1a8423a813701de264447c898b130e260c4c085e505921b9c341874f24fa4a1447684a1032503be02e88cd012613bc09b86310dfe08340778a43146a243c49886e700920e447a882391ec103be02e88cd012613bc09b863b0d42107c31886ff0c8e0e0c1c8893701de0b1c494439180923dc21c1c915121a29dc37382c78d064a2209bc63b0d4218c45238a3f122224cc4c68a2500921a0c11f4093919a01740498137050b056c51f86491415056e323864b141104de02e88cd012604ec3188f7081df24b449b86e7126502a6a0781f6812718c437f8991131a23e44c3891b0bae25fc373804b1f25017602b825b041a00341d4805d0dc21d641c880930df202a4a07880b1a4a20340918ac902b603bc24d813701a20aac1e481c684eb08347c58a6b1eb108fe1068f4f168e3d7a09bc49b119a18c475284d704b6002c31c800d0c7613f427c80ed01820fec23a81c7026e0dd41e284bb04d60b1c13a844d1ede127c7ba415b8c7208340ad820709fa0b649e94207801618e4106800d01a213bc330838281df08fc0538ea509ae003431888cd0882)))) (q (q (ReplayFast.packedGroup 6 0x199c0e8414b8092002c03681038c7219840e8820d001601b431c866104ae0c12049c20d001601b431c866104ae0a0c049897f123625d447c85d71276012c04c8f0a812718e4330800b00da074202dc20d01250126024824303ce07a402b82cf0c76096c10285fd0aee076c27a84fb05060dfc02d86a504f2040c174405b859e015c2fe825b0aee076c27a828306fe012412181e703d205f4005814b028204640c884fb05462f04102820d0c760ab415486a1041e0b340d382af036a016c09f8b450b09090e167819100ae096c151814b0092050431d8243282a15b2121c00b023217f412d857703b613d427d8205041a0f241e3824326a60c54141837f036a16141958371027e2d140f5432b8c420a0c1bf800b0232138c2c18947030627d2167c1910296015c024814104b618ec19582cf038e50d496142cf84b60b2c167432b84b6002ca1b811f059607220c8c14b00ae01240a0825b0bfa15dc0ed84f500160cac0c88503286d0cae141863b001a096c1028475001618e41bf81190a060ffc07f82c71f6a3ecc7db847f13350c2e15e82c911f90a8e0958057009215546eb428182561d5c02b4279850608347d58ffb072222647f642438aee076c157844f04a907ce282812b00ae1d5c5c5414b8296015c02481410c76096c10285fd0aee076c27d81f30d420ea413e805704b6002c31d8aa90906140c9d0873a83e7015c006825b040a07cc0688ab9016d07ce02b85fd03ee0ef41df82ec8297015c2fe825b0aee076c27d82050c7601240f381e9041a2ae415486a527422e2c081c5550ec9012602483c9079e0bb402b85fd04b6012410283c103f2090c0fa83c90296063c3a58b8a81ff040c07f8940836b083453182c712e9063e37b87648297002c00680570bfa096c2bb81db09ea012410283c103f20a8c27d824301a203bc0fa83cf0792135c0a58043055e08bc07d942d00be1d2c0bac37f0a2e0d5c803414b80ae17f412d8049078207d41e4814b059e00342d681a48297015c2bb8049079e4c9c12d82050bfa0f040fc8243001a034407781db062a13ec5e0800b09ea0a8c0fa817d016a08340ce818f00b60dfc46c8a630a6e16141c8814b0e021cac5a2813e829718ec006825b040a17f42bb81db09ea11d427d855d265210d43178a1f14221a0c50c404980ae17f412d857703b613d427d84d7040a0834006863b0296157421f843d04ae05140688b83074a02dc0be85ad0d4205d4395834f031e0824095828106fe012409f819306ae40ac36590288327286c4a383e1143901261bf812b1782083412b833700b609f429b80fb04d60d5c28b8049120d016e02d8982815724d4055891682eb50b42d6820d04ae02d400681a515660b2c0ec816f82c212a41a04161821a05d20a2c0570bfa18ec0a2414b80ae17f412d857703b60814006863b07aa02dc068814583e61c9c42a940a816f08341d282aa816b015c0a2820d06221bf41d083b506150176259841880af0584a07805d04b602dc0ed816f00ae18ec28493550afe30dc0da814b016a202c6be83bd1a5d058602e825b016e076c2af816f00ae064c091844d0dc23244286850926aa207442585210afe35ac13e86ff15da132c398849302c228dc4eb8477048309e4921416184fa096c0b08a3913a227e43ee835d0db6231c9ce87450b7e123c50a4161865609f41208403139211549cb81610f9214f2201c6db141a289c201827984f24642120c7e1118a231c986939d0a7a14ec9cb86050bc609043a28a26892709f449689331242249c49a89290db6100c921448380160d4c1b7836b023111e631c820d26a6095c16d866088ab010c027804b12f223fc16c9352889b06d49aa814a8327324402b940f101602dc0fa83a10e0e017412d81db0a12212c290857f032645c48ce9263249e403491c87c121d10fb63ac830c8707245c48e809911e50b5636e90e68407080c10088f285970df41b942a3801a0b5416580d08487003431d82a327b907be14d8299277907ae4bc8627152103fe08180ff124106d610693be816f05bc02e8057041a003431d861b0c0217dc30181b508f21cd41cd837106a6063c9b181ef03d60c2c38380b70e42064a05bc20d0c7602dc35082ad05d2090a05bc25b05ba0dec05b849506fd02de1068fef016e40820b7d40f02dd090e10691f5016e4a120b7c243078e0efc02e805704b650540da81db02de07d2121c12b078e0f3c1df805d00ae096c005940f282a06d40ed80b5065a0cbc1c180710b120fb412180f9088f0f14220c13b11f22a2448d43ed825618e4a078057077e0f1ca0a81b5016a0cbc1c18667001601c420d832d00ba096c0ed884b07d30f0c1e243d3841a013c5ab8b7312410f1631c866708c2292c4bc43c3841a295c53a897e870701741f643278c72199c0058071060b246c4bf85d711f2012c7b842cf8e960dca135c931123a19cc49a41d382560c5c4c689791276263c2eb8627115906d631d85f70c061cf2081c10310ea24aa09fc995128225e44ea89d911fe0264339853681530e0c9444063a01617547e7405d80ae096c02e81d300c5024e78193471e01018e03182cf09fe002c27d809300da4d4c27b863907f618ec02e862b00ae096c05487370e6a0e6c5ce87410a12046429740a989fe002c27d806d09ee18e41fd84f11d4a096c1bd874b2742) (ReplayFast.packedGroup 6 0x722065c18b03de26da055c20d056102a61448f1e809718e4332800b00de08340258285169646ea025c6390cca0034066895711f225dc2eb8ba2809302ac0248057009602a42d6863b0016096c2fe8c3118ae2d8c0fb8d250a06050435283bd077e0ba4a1b8aa905d602d2055c00b04b6015c2fe8049009613cc05540c38aea142a055c1db0af602aa054c0a90096012402b85fd04b60034061837317162afc1d480cb03b606e40ae40cb809602a40618057001a17f41b98545157d030e05480c3034e0b2c0c640c38c761cf41b8818c815703d407982d9055d02a602580570bfa18ec0fb8d2507361cf2025c0570bfa012c05483a9104902a602480c300ae012c2bb85fd001618e42bd85790aea030412d863b0d5202a415780ab0cc20ba423e83c7066a032c0b88215016b03fc87240ab8152012c02480c30c760304354862b01d21b12054c0490186030402b804b0aee17f400586390c560f2c2bc80b50d9a1c0431d86a9083218e4106866105d202a2025c0490182030c05a80570bfa096c005863903b613f427c84ff01da03ac02e80f107f6012c17481810c72083433087010153095c0db899112f626342eb86e90151012e02480570bfa096c0ed84fd018203c402e80eb01da4ca42aa820d0092015c2fe825b03b613f431c84ff0752063c3308257016a202ca1685ad009605bc1e3821302fa083427e863909fe198412b800b09f20fec02b81a705ae02ac5d38a51131a15bc0e940ab8c7213fc27c820d09fa198412b800b07f6016c05580b71276260404f8974816f18e4330828505f62eea055c20d09fa18e427f866104ae13e4135862706ae4e54198804f047e1a1c50c405b841a18e43308257015609ac313804f00b502ae10686390cc2095c29b85d72045012e00681d904120b2c0d24049816a015c2fe825b041a0034024804b028215ec0ed84d7015606440a280a700ba157438087590752202ca16812d016e034427680ef067607c412b825500be03ec02182d3034e05d2077c17702fa015c2bd800b00de4c9c0b083cf078e069c13f86bb027e0dfc16b851b03260bbc27288f8816f002c05b80ef079e01bc993412d801a13c4096414580ae012c0a08144832302ac02b85fd04b6012c2bd81db0282012431c800d0cc20c5427886b901de03440a240ab80ae17f4025857b02820124005863b0d3a06440558505033a07d46be83bd0e7a140c9f68120833b015c0258141009215ec0c8800b067e01bc095863b0e4a093c104940a81572e2c05541918bfa0ea40c886f70ab902ae02b85fd0c76202c6be87368097012c05584a90156012c1ba825b285a071a0c8c5fd04b6076c408805d2652156c0fc40ab809602ac1be818c8217002c0368639041a1984280825702160a1409b415d8aaa4ca2055c04b00920dcc055805706e618ec0ae85030e6a1cec1d4848282bb096c0e140ab801601b402b825b041a18ec08f81c516ca0f241e3873704a61d5c223404b80ae096c005863b009602ac262827d15520574281873a82bb096c9d080aa825b04b406840ab809202d402b800b02320574055819101fe002c0368639041a0604330813b04ae0d020c0c639041a04ac2bc8180832302ac0ae800b009201b402b8639041a15d4049812b0303182c39240ab8016046402480570bfa096c31c80ab0aea076c27b83fb0a5d02ae055800b023203fc195415d8096015c2fe825b001a0f040fb815d05a20344278882503b5057602583c9282a015c2fe83c103ee012412d863b012615e40ed8073031e34ba09dc00b00da18e410684790cce298c19340ab850602ac0258049001601b405a80570bfa096c31c8997133223ec273831d0ae213a409d815d12ea0b1413e80fb155250142ba837f03b613dc04986650ee104ee00581190b0a3caa055c04b009202d402b85fd124602ac141891c815723cc48b800b00da02ac0ae891b027607a20aec20d066a2ae412940ab91e6245c04c82c104d2249c274800b00da080c49082cf0276246c0559353077e0f1c09581f7282a24cc05389250eda038c3c883ac81570f2416694150a3e3fc2025c049001601b405a820d015604ac0f9804b124623cc48b892106320d840c08269059e04ec48d815d04a6095c16689310792190c48f838b029a063413541818016012405581f30232015c2bc81808097002c02480ab03e6046402b8579009606061408b8b0256002c03686390e4a052c1bd84d30cc9052e005806d13322654273846081fb15e40c0404b8256002c036804b1392250447f845503d1012e005811900da052c167804b01fa23d20a5c0fd128902ae024800b00da052c0c8820f08f20b6c1e3833504fe046412180ab124e251407e89c8815701240a58191041e002c0368479066a0b6c1e3827f048602ac499891112a207444eb82c1064502ae05a8049001601b40be814b0322083c23c8317066a083412b864305b60f1c13f8243060a0464101876d0ade0b3c1c888f3070624841608131124a067449785df126e069c05586db12690e4602588f511fe03f607e832b9f6242fc13790d0860b248c4808943138e03f441b42cf9e8a3d8c151c26f1e09090e005811900da26642c284e71e55083e005806d12fe246c47c893b00961eec0f4c0991e090746488895101320a0c4d341b593da192c4ef41918092002c03686390462)) (q (ReplayFast.packedGroup 6 0xf1c09581c70cc22edc27884d080bf08341668253077e0aaa02ec04b04b6083431d80b5049e026402b804b0016096c03282050c7202dc02e84f300da0cec27880b50cc21d5c31593650086012400680cd01ea017c097840101e60572097c00d05e20aca07ac05704b6156c0b282b3176e070a056c959015a23ea079c4f3001a033409740b58096002c12d805700ca081431c80b700ba13cc036833b09e218ac26b80430bf20124106872504aa0f041e482cd038e07243a582f9176e043407782b30eca100437080b5025e038e4d989c10c8a26fa05ac20d210a03cc4d789b3137227042b4831f1dd901762fc820503b615d42bc857b00da0b64682805d16d60f1c19a81710391017636286608097015c03285f904b60814005804b00de0abc27986b68097015c03285f904b6081431c80e3009615e439281db09e21992025c00b04b6015c03280e301ea02dc1028283009218e4006866700ba027406680b506ea0df435d92d302d2012c0f79084816b02dc02b80650bf2096c10282830092071c5db80b4813b096c106863b01330264155405d84b6015c03282050c72199c00580e301ea02dc1fd85f90506012410683c10792071c0e48bb7016a0ab463081690e9603bc2ff816100ba04dc086818b05de06a41808a03013a26620c5c00b12fe25d44c288f91302263c04e85d882c317e40ed8547099503d62fc84f303b603e42ba857b079203a2071c0b700ae01942fc825b040a0a0c024820d077e0f3c1e3812b0556071c5db8d13016b18e4333825b001a033426884f1021605a402580b50e9642140f786ba816f015c12d8065040a13b4005863915ca00341788490816715d42bd800b023609f407f8543015749fc87340658092096c31d80650a6602661de874b177101961418049001a0354032817d015602cc05b899312b626dc4d788fd03fa0e342f584df0582078c3f687e70f22038c04c893f01ea02d44d6835f063236dc66d40f5935e256c0a3891f20b6049c137903e816f01240b040b586ea3552059c0651926003402480d500ae096c05980f7031e10640c540b3801a012406a8065015605f41a780b3062e04ac07a80b51aaa04bc05b4161801a035409740b7801a012406a814720b60a0c4c9895b136e26bc05b89c1123e17ac3b68127117609b481f40f5801a012406a80ab20b602cc09580ab00ca003402480d5050604bc4c9895b136e26bc05b89c113460d7c2f5876d067622ec48f40b5801a012406a8283135a27344ae89c7132a275c05a81fd071a17ac15b876d27fe1fb43f3882119b60d9c13689d9053a1cac34489da816702ac032800d009203541418b9d04120b6405940b5841a058483140b3a0b604bc4d189ac81570194649800d00920354141805704b603b40c8812f0316256c4db8419071a063c2fd80f7016e02d407a8b9d041202cc16e831914da02aa07ac00d0092035407683cf0fa102de1418993056a0afc161820912ee26fc22b825127dd02d64c9825b06ce0d7c4e193a1016502ae024895b0bd607f402b825b16a627142fd8bab0e561cc437b818f138626f44e089b30ed616d426d856f10790196006804901aa01940558c3101d9019603280ab801a012406a828320b604bc83b8993015309c4843406580ca03dc024805704b618e4076818f01ea02a409585790eae1c941d5866505b20762054c0f504b61d2c02480570506019412d80f701da063c07a80a905b218e4330820d04aa0efc00680d50c761cec39b880704b6063c20c8aa309f202d2054c6390cc2106412d8169015202cc6aa827d1b7602ac01193a1136625dc9ca80b681eb096c02b806501ee0124076818f0832003406a83c9016a13e407a40b5801a02d20c7c57709fa076a07bc0570c7617c49db40a9841a02a4079c1ef051e4882054c9a323290196006804901aa0a0c02b863900ca02a407b80f305d20e74395818f06a60f241e3836b06de032c3e8866116d605a484280b303de4e544d191b88197003406a80ca81e7003406a838101e503de054806500920a0c02b85fb01e20dc4174825b038e003406a80f39862032e076837f1f4102a612d80a9274a03c2054c0650196012402b825b001618e405481db0aee03ca054c4f909ea13dc174839d031e0d4c36480a907920f1c5b540cb801a0bc2032c00d05e2019420c800d009203540c540b3935a2734059895c816b18ec23a818a80cb0a0c024806507920dc41b780cb0325019602b8577001a012406a828304b618ec1a983bf07822e7403280b501ee0a5c3dc83b90f86062a07bc0490506096c0e38192816b096c0058c4080cb15dc00680d504b607140c984f50912422407680f700ca02d20c9c00d01aa1f44076837f1f5506464af89e3016626ba0c5cd07025e26da055c1ef0156260c059895682ef083486590ed052a434a0bad06b052a41e20b7d42d038905a614285d682c3416414a905681cf26fc47e89b506161dcc65780e6825f05a4097415d92b626fc47e89c5136626d44dc85ed0ede15a421741458112183a0a0c04107ad04fe85786cb216104b606784c9179503be31d87350e821cda065c0570aee03ba054c00b00de18c400680cd019602a44bb898b0d0e260a079c3cb092102a614280a881e3015c31d85f114b903be02b825b0c7613d414b8a5d03b503b60c58967121202b44db40e99586) (q (ReplayFast.packedGroup 6 0x25c44b089390e5a045c28540b5816a078c6d8838d13e102d63f587ef0f9a23bc0eb8a4713e224dc093857302bd02be12d93a101e1016e12d80b500ae016c2bb825b040a012c340828300920834006863b03b6063c26b84f5163613ec1ea84750d421a943b08add25221d2c1868dd7015e03144b2899b13c2286c50c8a1d130207f41c6835f0ce6229a062c63906ae2a4401180b38cae401a057c95d132a23fc4ea89cd139602bc0de409b890e1bb2032c6df0df5016e12d806507920f3c02d874b01e2076c02b825b001615d42bd80e90165016e03283cf0782016c02580490c72187431588d301d61af407788110e4a051c0bd802301d90196025805704b601942bd8811018a0ef41e380e703b6234c37180eb02f6026c06540ed82d203ca065c6390046043a04dc065018a0f1c02b857b00960ef412d80e703b603ac0bd805b11a61b8c077812305060124106800d0c7613fc27b84f1025a0aa435480ed0196140c39486bb01360a2478c409b92f625fc4ab898d1306263c47c838b0ade1db404d846e8197142c08680ca82071a54081410f82d203ac46980f387863dc2075c00b00de04a4075810e818b015c032857b0096096c31d80f303b21d8409781db0bf20312097c04b0ec218ec07a839902171a8c080c4f10d5103ce02d806501e6012c02b857b1022012412d800b0c72003431d83bf025605ac0b381010a5e063428183fb0e7606841a9410389fe13dc34b80ca8203002c31c83fd0cce0fa207ac25b0c7634ba079c04b00ae15ec40880f3077e04ac577855d01e2017476187c480bb012402b800d0be20172079c04b00ae18ec07781d90bf217ec062c0f7016f0e64354406580b6012c0248057001618ec0a380c500ca2b0c2ba80ef0bf217ec07b80e706c61aa2032c05b018a01240a3805700ca076407380ef0a82019402d80c503b2015c02480e7028e03bc059837d0c7215e4333800b00e218ac05b83fd050608341e2936103d6298c54183d302a6249a077c04b00ae096c40881db0aba234c3ac8cac81cf03c41b880f681c70df407740c582560d0205bc04b00ae096c00586390aea14bc40883fb0a06097c38e855d016b03c49d280f680cb012c02b825b0c760ef43b080b500ca140c3a58734816b002c038863b0d42060431881690d4603142208f7080cb012c3b083bf077a016c02b825b00ca1c0465685790d72076c04ec74b01e101960258761077e0ef4024868100ae096c6eb816f00c9016e02586810092015c12d800b0c761c2c02d83bd077e1d841cf83970e6e1a8c35480f70e7a13c404e83790e920194a168ed080b7015c00580b7016a1b9402d811e816b002c10680711b8e33ca02dc0570aea02dc385804b0506012412d800b041a003431d86170232038c178850301ce0c3418883c70a9e076c07980b50d4a016c94884f9019d02d614180570e16185c079804b016a18e4333804904b6083400684ff088204b456f929101da3c7c78a8f171e463c7479284250e11016e14180570e1618e4333825b02d21d2c07a897f12ea1a9c4c084e100b503d61068a751ee103ce27984ed09e2042a073c04b04b60bfc5a140e38c72008a05bc0570e16012c12d800b0c7208343a48071016e15d429783fb0a06097c38e83110a9e076c27c84f7020502de00580570e9201c402580b50c721c2c33382f70a6208341fe80b712f2263448d898508c2040436e86af219e43dc61f90ee816f015c3a4825b041a298c07f942d08d2071407783c707d902d610688110a8e15241884065801618e41fe80710cce083407f8a630d5e25e44bf895713224d144c2893b08b609ec2168af503fa17b40eb85bd156101761db80f6809701941e3825b0e96012403283bf00ae012c1e38d67001a18ec077805c80cb015c0258d67041a01941e087670c2102760ed80c90af62b0a032c06504b618ec02581d9072e34ba04bc5ed03c901960258057041a0ef43b381be80bf015c106863b15720cb4111835105da1bf41bb87368097017c0258ab90139012e02b828300ca02dc025805f012e002c12d8049041a003431d81210a0621ec05a873b0e7a1d2c1d3815a816b08341cc815b06a5025e682837f0016096c102863907f617e413e8097174a03fc2bd81db01320f444e7836d139618bc2934099a0160b947e7409786fe3ec202fc04b04b6015c0328205016e17e4141804900be010c04b81db0aea15e42bd817304fa03fc7d8800b0c720fec04c8177016a185407183df013e2662071c27d13960b5450d40b58c52251204cc993127e027c4da409789ae13cc27883a306fe09e404c8993127e26fc47e89b50b82025c33a80fb152209f44d64099841a07bc7ce82951f3d024e9ca80e301cd017e02580b700ae01942fc825b0506017c04980b303b613cc27882de812717e412d82050c72024c2788e8503b615e4333409384b6081431c85f90cca0604049816909e60dfc802409384b6076c07c857b0125017e02580b700ae01942fc825b040a0a0c024800b0c720834006819504ae0dfc066805f152a094c09583350cc20464278831301fe3ec202fc049001a0194025825b00ae081431d83c107920f3c23c87570e9601761d88736809702dc12d805700ca0814024820d001a012c02e819504ae017c066809908f24d4c3ab83c107921d2c077409980ae17e412d82050c72) (ReplayFast.packedGroup 6 0x12fc0ed4129886e150420d4127839a01fc0a98b1325fd048e36592448243114c115411f810a01ec7e2411d897a076a08dc7ad1919045e92d86cb24b9044e778908a821f01fc01b944a8217005c00e8f04820f0cec6a34103a67630045f683c1061d03fe1be8ed881fb09bc6bb40fb803a3e8a065c271019503de25180ca81eb0bdc3a640f3a5fe1efc08340f1954e0482077c59703b503b6214823b111a1a4a075c309029d039e11e80170431038e03d815881bf02046ff4057803e015a067c01d1655032e0408b80818b006457c40c38072163a05bc03517f1019e1b48066816b022476740af8102077a054c07d1121025e1ca8096808f13a402340a781023b8204fc0351aa102762e3864c813318fc1f8409381121192039c4c7083101a62e38aea80cb15f43dc405f8036037a02ec08925f9016e14984a10f264c8c727405780f631ba025c02504e21fe440c92cd04360994131832105720b8c1c28832809300cc6e2404381522e52006c26f04ee41ea005c28300ae096c00586390c76012c02d800d01f609f4021805d009217ec3ac806903b60f3c16c82db00be1a9410284ed095a0dfc1fd8099174a26544e789cb0c5e0db2024c05d0086016c025804900ae18ec06586a90bf202da02ec04300b6012c02482cd00ca01a4065805d016d01a6021805b0096012402b825b0bf61d843ac809280cb016c1668043001a03ec025804900ae096c03281c500d201cc2fd87610127029c0ed407380b6096c03280430096012403940698086016c025875901960824095832f15dd0196021805b0096015c1e380e700d21d6402f404380ae15ec00680fb04fa15d407f825b285a070a006c00d008601a402d804b0092096c03280738196027405b4069877a038a032c25b0e96015c2bd85750086003402d825b0c761cd439b8197171a0f3408e4043801a016c025804900ae096c00585fb0ec21d6402183cf078e0cec19a80a703b615d408f816e8087015c025875901fa016c41a87610bf600341418049001618e402f85750af615dc561847904fa024c021847d03b219841aa837d0d2e03ac03490e700ca1bec36c89d680d3267c4b489e5125626e41c682b70285017e12d820d0c76076c034805f0d7a095c1e482cd0d4a0814258847d0aba05940e4400d80ae02bc0068731018601ca006c05700920a0c025805b015e0f3405a80cf00ba02dc2bb800b0c7218ac1e580ed0af215d412d800d05e20b9c062809e81db15dc195814a816f096c006863b03b603a4085820d016d03a625a85810259033e05a80af00b6012c024805704b60834006863b0af60cec0398cc3025a017443886a3016f0e64411405d80ae18ec2fc80e7016e017205ac0af00ae002c05a80cf00e7016c02582830092015c12d85fb0ec21d6403981da819f096c02b80cf0c76140c9d540cf8016046c0908337173902d62ba8aa4815f015c00580af019615ec05a8575023502d602b80af019618ec39e82830a0602d2065c63b0e7a03dc02d804b0092015c12d820d03b603d41de83c9078e029c5e68254816b15e405a80c584fa0cac4d382d5132902d6195899e813f267c4a58a13013e0b1a057c05701ee096c02482830096016c3b0875900e6076c2ba857b0016046c05540ada0721b2c81b4093879e0b6416d813a80e7096c106863b09ae18ac05383c9079e1af403982cd05b21d5c03486a504ae081427684b1008611f41bf855d0e9605940498f97058e02b2053c62b10b6096c106800d0c76017c19d8147019620442ae405f841a01a412a405b80960a0c024805704b6002c31d805b04fa2ae402f80fb015e02d41768b9d077a0d541ba83770e761cdc3ab80c50af6044c0ed80cf0246029c4b4895712de257c4b8856b0b761b6418d810303aa191c4b640a789ae00340cf868101d2040c0538975131a25f449d898f0d4e26140bf86d922e9029e1c681fd01d60c6c07680a708b2087c4d240a783fa0afc3bc8cdb07764f043f388290fc6029c32386b4814f253c05389fa81db07f40758951134e28b44fe8a45057e16ec31940eb8ed61db452240a782fe08340f081dd069a1814053825d153a0aa449f40e983fa265c4f6897b13ba250c4f282bf0eda0ca41c385bd0c65033e02b800b0092016c13e805f016a18ec1768377173a1cec02580c50af60ef40578ab904b6083400680cb01dd03162818ac2816b016c057827d01f6017c55c804b0092015c12d800b041a003431d83bf062e04ac19b82af016a032c9cc80c5019e25ec0da892311c63dc2067c1fd05060e34067897f12ea263448d856f0eda049c0af93f901d20eec1b38359131e1cac4be40e985860adc4c5869712ed033e1068a75149503160628956819708142bb818f03b6033c27d8d60818b0cdc48c939912c6013c52540b58016016c057825b00ae0cdc157804900be051c025812b062e09f407d8681016a181c062895712de25cc4af89190dd217a41c7875112ce23ac10287cd02c6258a062c33704b617ac2f68a29132227c449b8205024e4e6454140b580b6096c02b804b077e2ae4106863b016a029c15486a30d520814278939926c102d6025868100b6017c13e80fb062e04ac19b80c5078e0efc31d80b502fa0d4ca0340c580b60cdc024805f00960c5c13e8681050625644ab897312be246415f838f04022d4c1b3835906ca))))) (q (q (q (ReplayFast.packedGroup 6 0x42c48248fab20fa00f417e801d04de4c020f4c1e924523fec895801d031907a6147902d027a3eea064c0db047208740be8b2705960b1c06490a1243207a480e40c98c5a324459385a90cde10cc5a185670eb20e4c06484ad0d510b1e365909f058e0b3611c9007037e3fd2165d09d20360a3c90a42c7851e1b2c90b42c587e6149408e428f803a09bc06140db851e49d42d4826901b642643168039202e484414992730f6a04ec40c882721e90a3e10e806507b242a42d48ab7229632440e680dd0a624884944828f160d0b0e010815a81cf340c07342c1893e056a15bc427056d0ad6014800e83c314a428493110a62162c9634069a2b6459c04482b5042a454416080ff03c2459487e916b007e09c4161806910a6219c162866b0eb245bc6248c03209e42e49f488c0858b45ac8b6849f10ba3f02034d16922d609c43fd878b1a2202d479f828b045608c410b802100d242e2161cb2d22de300c85c41e188720782160c215041a03fa15fc2e501e5031e59480c6856f32ec206850f109e142c40b8e0280bb127c61c936900b90ad68b1915122ce45ac8ad8e131c1e093c8b742b1a6d2024a157c655153d08362aa820c8233022460c40e7847a1fe444d811901cd0ab62cc9378853b00dc0a54253955a3062098ce131c1e04c2121c083005e052a107c1db087a07f20e1c017047a00bc95840ff81fe45620dec7ff253e1d64335804125c61e4c17b828b263e316435440ff842a0ab4107824322ce03fc8a8916922ca010411c8069037a42e43f98021000e01f47e040698a524c4428485a10b32150c0da8e8b00d22b3c8b6916b06723f0207fc243042a0ab4107825722ce4544157825322d208e48b280ff0a4a070c0fa829c8387459c28182b108664e945a140ff84721424285859905621d6407f827d17b2070c85c863505ca45ba07fc50b0056008c078863701fe172c39b42b184720a72157d151166e15540fa916904724594020829da2da3cfc14e916a855b0854121820f03c31544094841b1d4a10746ca820b14e60782155c5f51b290a76214829c8553022413880f8853b127c428429781120a12144c0331011083e12182150c7e459c107843900460a24129915b2172022401087870ff245ac13892a522dd0a2631f815f0aaa14342c5915b22ca45ac8b6849f04e20a540a2420f8c7e057c8a7915722aa10e48a9820f093e218442e8fbc850b1e1456540f984720a54970881510261ffc3f984d528b1002e00580f88503002c5cc427f80162c3a13cc00b0f9d09d600593ca84d7002c9d74269801629ea12fc00b195509760058dd084b7002c9c1400f8016003a025c65d108e012a107c295093e083a12ac4811c11094e01e804121fd094600f9440849f11fc025884710ca197464c8c29259e144428a84db0bba1642121d151048645ac8b39163049e01048ad8089029d093e0128e1b1c2e45cc8ae804b01122ab2121caff0429083e454868c80e3083c03841bda2d245bc5f490b8834301842948e81037a2d6c2a58a4d034101c658893d90bfa01c211fd2eb25c106ee0dd8228847708e47e4422388fe061a0fec1fd0835012e044804a842b08548b8421f8112052a10ac6cb22dd084e252829b0281083e5c28dc705b20cbc12a420d80160c24099850d0e0e1cbc31e4205884e32d2101c529158d080628793ac83ff00e496f41fd83e210620fdc55319ad07de0ed84c3087e10620dac44b036907d63ac8c370afe3652036c68b00d907ce7e390b283e3150417941ef84e213620a4c0bf029107ae9578ca8830712141398089196e00743fc83db0f462194052818308c507a61378b9283cb29fc28641e389f6076a08ec66d08e212b408e41e189de07ea095c4af025505d604684cf02e9077e2cb8a7281df149407781db034a14320eccb230a7d075e0d485090a42149420d843503b612dc20e41d58d9642920e9cf8d02a643e207cc0292705016616c84f900b203e20e5c575164106a60d4854109562c8c077850a83533bd42a5854103522c8c0778a6881a7072c069418b8c32187430d85f9031507462798a84838b00a421d81bd07f2187c0d841bf84e22e4a0ddc43503760fda0dec4351d1606ee2768ef483734ec45d59314836f4a649fa41b58892076a0d3c065034d04f617e813c8353123459c41a78aa22eaa0d2c5f10bf211c20d0ca7303b5067e292878e833b076c105854f0a19065e59b85550a1e2af4286414790ce051a0c9c017082d004e00d801d00263c9a0bfc01f090e05fa0c8c48717a60f8a077c59f01dd063617e92d88317076c24c85f108e1060600f8cdf07c505fea2787b480cb12e40328b9682f705ec00e80131e8d05ee7e880171e0d010e0408085209900360218f9f001a4162032c4b9271218b420c854b00c90126149804882ef09bc03d87fb0f16305a0b9c1ff0b8633b209ec1cd052604f20b8d00d0d96402a0b7c0e719a2027a0b5c6cb201904663688650817700ec041827480e305945c2807105b202ec12a83bf066a06ec08c4169839a2c1a0b3c08f05e1058e29881618b1632fa0afc00b263905760fe81ff0311056e3c4886708ca4da461c415990ce143c285858b2785053e012814b8efe1e2440b81479092507206ac08b01a9050e040829325a104ee2948640826f09cc773412f8c6e4ec2096c63f0c722efc31593ca8257) (ReplayFast.packedGroup 6 0xe43c387f9028a005416b831706360c640a582dd21e10c6618c925a8637154457e8ae10a110c6687d83131f290c5e18c831724710c6603f803902960c5c94581691f290c5e2a880dd15fa14243158a7f08290b5e03f80390f0e1fe40a2831705ae3dac1899236862f01fc01c814b05a10c56365923685a31b2c92d42c7828a0b4431f815f058e4902189c237198d0b4600a814505a2074e189822d00fe00e418a8317039a1e0c3e381570a6215440e98134862f08b485a8f3905120b948a4431580fe00e4899877d0ffe4acc11b8f6e862701fc8798f83046e2dfc3fc8cc724e10406335875902022a7a038c02700e105562aa8b3702aa30da188d205040f1b2c901418d8a524c440b18508812b08e42508425012a081c2954145802a06340a2817d04e9051618880250042434486d90df05260514250858b0a1a14c442c814108f608e43c690e0862301fc01c81b7061f01fc01c91fb0efe4a746049248861b107c3ef430181220ad2174c4a100fe00e40ad41b78942056a0c6c18d02fa005400881b683ef2d6c0fb428f89022cfa0c6c18d05d201fc01c828f0efa1e1c3ff87f9024a2adc1808239198e050c9014301a3fa44d49b6925685e74e4ca2c9252824b03742a88443024a1422147c07f007205f43be87ff051e02fc179829328b244d49b68aff24ad0bce03f80390efa1ffc8fe912104724acc57f9204851f00e414790d0817f4a6c2a9816505e6168405f42f38aa611b20fbc1570a9607da174c2cb031b0ba40c641238246490a174c86d059906162518184831b00540c642d180fe00e49168261829648fa0c6c03900fe1e2413082cd045a0a1c54b849b0a6215440c2818d028e0b420c2c03900fe06120c6d227031a44a216bd0db029e438a169d1f7029647fa0c2c293061a29540c292fc84eb024412f414d89460532130d23b045a2a5c298855122660634927414589420a4c0a2412d82be09d4126812c84771b2c90e4145828a024c10888610ffe0eca11ac7590cd610cc39b85c90e9506de048800e80e301c412f41a98cd609720c5d247249608e40de40b9808201fc3be87a7094a0a6c60f8e37036e30e405c914505ee2c020bac2930072201440c82f2826308dc0ba409985a6001a02fc16924950056593801505e2023c02f9150802b017c09882fb002a04c404c804100be0c042d4850d05ae142a098c05f231e017c098813d803e3f3a098c09900be0c04174918e81df1b2c8d44099813203bc2d4929b00be143406e853120b6441409e919c81df017c8c84015802a3f3a04cd18700bf2c9c0b3826100be08d42d4809920a23e64286850b05f61494176807b0aea40bc82a811d05ca062a04cc5a90cde0a4c0988fc30a1a142c17882ed0a6206a42ba80091f8a2e5c077849b013208ec0a04131810200e4137813122c60bec0eb90bb180645ca16bc53105da301c5cb426182ce017c11a8261008200941878f9900f60b5a187c041004a020416b42618b52459406e8214846b017c8ad4233a47e3db49208271006608dc77487fd27e9053614a803901023054186930f02861df471b81ff04da0e3445882350f4e3b140a68c8c82630074020807b0f0e2064402826f0526050c6fd8261046604c4667430d810200e414987a88617009400e8ffe8317062c8294305a0ba007c7cd430180f201fc7cd4015803642fa009c0131e0200547d642ff846e3b5c77442f3a8b22e1c92842dd9f0208dc663926c851f0a4ca2c90e0847f331c90140c9852a038a02fcb2701920104179805f1f4241dc167801d0f0e1fe4654908480bf0bcc16e80c900820a3c02f8293047e4014a2c8801253a0a4c5c3900680bf3fc400e8ae90ff2017c11c8e5723fd017e02085a92622435c91193d100bd0a3e8fb8fff051e48c217dc5a926210bce16e866f05e60be612e907e85e70bbc16e8fff01920bcc149804101c50bce16e91f705df19bc12e42ed891617342d48c9103960bae2fd8e5e85d3010416b42e797364ea41024055804a010411b8bd7084e0152169c2d325590b7e0208ea90efa227434942dd81920104167802505af324431685310a1e30e46d5849b08f62e5a16ac50f18d90b4e1708b7c82db15240b6814885a348340c69122859f01e4042807f1f3d030e13880c2859b48fc8fc827123f2305484042cba47a42048fc823904350b1e8408f6d00fe05a211fc01d2721086e01c8142836f01fc0ff4175836e4bba067c0cf031505a611b8b7f266d033e36b86d5019d0326337816901921a0410e825d164e0bc4316850f034e05d438d821b1fea485c9039213090e033c36a939a8437420401c80e32001069e3168c910b5219bc06e854b034d05a60b480c883d3005c11b886283170074137823f043505a62d48b2719220bc4298807503162adc06e81a903d20b1c83b829b1c6e05a2163c025003a3fca0b4d12702d248920f4c295058e09bc97080f9102a1ffc0f49047251a42aa163d00704e203e480241e98072038a0c5c2f100ea2c9c0c5907924223fd400e8e368317062c84c8fa504de03e20c5c18b059a405a0c5c28f2479036e1388c14819319bc06485a904ba324431680db00ca062c06e81a78372173c39d81a70e69036e59390810c5a143c06d92131fea481c00e92b681b71c6c800801d1829032606d80c907b2019411c85a9156e324406e853103d2)) (q (ReplayFast.packedGroup 6 0x211c32e92310a5209ea04ac2f50129027e91e8553226902568fb809523f1012e056866b013e0054024806901b603746d98db720ee421ca16825d0a1e422c025907e81bb1284041804102b5036e00a804900d2036c840908b0d960bd484640db802a012403482cd01ba036c09241498d9648e2092d2032542503a06ed25b1dfa503a056c09f002a012403480dd0802341c056908920ee421c14a827104ce0bfc23d847f1e321e3483f40ad8082190c9c9812501b64964a078531015a2302092d20123fe503c0ec8531046e21647b1847b08fe1e348fb40dd813e0374844908120ee421c044829504e202d440c88130fe63ba478c886d0fb241fa06ec09f002a0124034939301ba0bd491f8d0723f2099c119847b08fe1e3491640dda726020c06e81250376020c0a48c0904e2204c3c587f31dd205340a38f6a829b302440c8083050e126c3ec87cb1ffd05260a69258824b47fc90281bb045a47dc890814725ea4a3206ed23f1a0e47e43e59000817f4afc72740b9a5da02d204fc015009201a42d6940f0a6247ec8418039013e48ec9248c0904e2205439c929f05ee104424d8d3702be49343658653249d027e11680dd249244cc927809f26d902b64279321253a22ac2528ad9014e3b146468691071209b467393f10695027e94c8c088093005402480ad017204948418087029202fc00b804105821e2442981550a521424298809f2109055602080170efa08dc847909308520b7c0de9094824b02e4056804902d20494596907f0293021c020813f884e005c3c488d5109214c4a098204824b05a404380b9002e08dc05680410092421c0a5808705821e1c83f87f90c7e057c81a8cc7215d02e605680410802012400a8125027e02e40018011004a00740a48fa720fe14a498881e10a123eac0aa8543041605b61ea83f908ce2b3a0aad3110b4214a42848023055a4d242ae83eb0c5606c20a4c0b9004a04fc0248b2d20fd02e609f8125015a010402480150292420c04382c10efa02e483f85290a1214c40c59089187223540de849b083e2ebc5678e8a8173010404380b882932cb4841808702da41fa09fc049027e012409280ad008200540a49083010e0b043be818b211206f411c908482930124056804102d2021c160908702961a645d4907f0c7e057c83e4125809205f400a8125029200940aa8f19055a148c0ce821d00e2112483f4155965a074a0a4c125015a01240be801502aa05a404382ad0a46067430e8041043a3c640b28071061a05220aad083010e2cb40be815503a709d478d4155808209d40a58f20824b0124092813f804240c2092c049002a02b402081252106021c20082c1027e044c2aa8155025a42220aac155212504fe02480ad0082021c3c387f90d3220ec8424125815a01240be801502d2021c092802500423c441809032824b0104160816d027e2cdc2aa850d0b324224335825d024904fe09f866b05f105b602080b8824b30dc38a852e815b012400a80ad002e4204092816d156e420c04381d320fe2ad40c541d3810e005c0c585510a12143c00b80330f122124347908482db01240569081002e00cc0dd8169010e2aac83f8017028e421a0b4c0150092420a092d083010e02fe8188033002e1e1c3fc8237198e422a05cc14b210d02b602480b9003a3bfc0108025009202fc05681a120fd02fe00e8fa48173012478c804902fa02e4092908104be02fc03a8aff03150496156804902fa0054840825f017e11141438a9700ea07dc24d854b0a8215440ed84f121060ccc0dc858b08ca219c58b9040817301240b480b902da42040438051024a062a0b6c1bb210102e6024907f02d201240b680b8815b049405640b9810e05f484081250172062e8469085208208e401e8785256505b60b48049010e42041169087029600f482041698092005484b8049002a04940a2c1d5214d02e694d85530b321684284816d0a5d012602481450215017e01080171e5501567c1822d1e71012603f80390f12214c02f8145002a012420080550172230429585311062295c2008a5880ab01fc01c877d0ffe1e643c48853165a05a402a81b7245d05a603f8039024f06dc7b7404980fe00e43be87ff0f0e017c0a28015024e062c0b482cb046e2adc0e981f30092314c16b82f71c9507ce0ba91fc83a700e4179418b802a051402f812700fe00e43be87ff0315049e03f8039165a0c3c093823704360b4a0e1d13725664972093cb2d061e01fc01c8f6b01db052c7b9405f80fe00e407681b700fe00e43be87ff00be074c11b8219044a314c17b82c71c962adc03f80390efa1ffc62981c303e6055c298812716c10b5e90292b322410b1e03f8241038508963c387f921c2331c92a421980fe05a411b80390f0e1fe48728213998e497a0e9c07f00721df43ff805f028a062e7b68f7104722adc1128f3305fa2bfc7bc40ed802a05140e940b980fe00e43be80b91ede491c0c580ed249d074e03f80390f0e1fe47b782370432437c172924c80bf074c174805e83b3512410988050a622194286858b1609017e0e981450c8601fc01c80151d521df43c388530f321ffc3fc805f0cd6057c12e81d900aa3dba0eccf7b21d60c4c68f405f80fe005402f80151edd074e0a2801503a60b1c16b81bb84ba18fc21c866b0376148419e81d90d7e4b4c77742d780fe) (q (ReplayFast.packedGroup 6 0x34c07c8fff0a52402c59b816a81f3027c0598239008203b60428fb10042035e03192b081a7109411c9003019333dc80340b38066027e7f88049002a01c4059809f0a52480c59b9292813f027c8fb40b38472010486888270ff208fa04fc079008202642408cfe804f001401691fd200a012400a802700e301a4035c5ad285a015602a80c8804f09bc00a802d248e0124020806b21c2009c91882031ee2494411b8182804f100410e83dd090238cc7b8802717c601c2035c26f003a02140d580070efe056c071879b0faa126c14592a90142117c06b80d3031100ce02080b2800b01240198005156e44e466b8551015900160028033248247e48008089005a48f411c801d195209bc3fc87f707b6219494e834301520a2c04a8122806700140168015006601a42d6940f00d6022404f80f904de400417a929b015b0d2489e406ba3f24a6c8904033800a021c019806b01f209bc8008ab71f7101ae8908ab723f1014618a92388067001401691fd247a44d494d858b200a0a5405680e3246200cc0288f70800b012400a8005226648ec0fd924a800b01ac00a800500d2012e899804b2475001607691fb000a03e4137900281db03f407691fa81fb007480140ed810a0a12035c015005a491a013c165004e01ac6e386230aee15f41138aa881b73fc4067c07d1aee09dc8ff40bf80f603f2059c01d00f607aa02ac25b022a09e2016c01500920154a07942d0a1e15d40168281155e02cc15680ab0a6216b40be80bf01b603b411b82e7019e48dc91a815f025e1d640a440ed9ed6350c69f8f77049e3dca06dc0db23ed02fe8fc922d24863a6c74f824f247d02ce15680ab0a6248bc0768f6e8157152c107402d80aa50b42d68049011602cc016863f03760ad40af80c9002a015405f8089285a143ca078531015601040848021024a08dc067925f057e44e2092c2c11ee9042679590e5046e033e14a849f028102ae044942d0a1e042405540bfa1be48ec7b7924d24960104172829503d100b605980150092015406780bf005904267b69131048203ca055d0dd05ea02aa05fc089285a143ca0785ad02fa02fc12d80c90022042409281311ffe44bc5d087f918e248da098c0410112030c7469006824b436c6f18ddf21c6093c8734109a45a400412a913081db0b9c91d40cfa85a143c2d680c9245e44cc801803d00ae4922059c055281e14c4024808b002a02cc067863f056a057c8fd804121a23d8c9019201046e331c6689296819f012402a85ad285a00548fd90d123ee008406740db85ce3d8a067c50f1fe2032403e84811c124482064c2790ba209fa016c04900aa00b412d40bfa58a0a1c22280be8167015409291f8813300548fd405580aa008400e8099165a3ec204cc30b00ab015400a8069013202cc0648087008218fc0af802305821e1c00390e50ff21e6c0678f75046e084a067c78d08f6402413792a8819300540598087008218fc0af80c785824802059c63f02be47ec9258041052a038c801409980aa18fc0af8015037601a491d91f901324904043829526663db204cc01500d2021c02a863f004606ec3c68e6108f6143c12090dd200209bc08487bd2551015604c8055002a01a40208015245e021c3c388a310321fe416086432466056c24e91f704e202d41328e9727ee085c148828d068a4d3c33e409980aa005403480990082021c0a580c3200d026602a801500d2026473a8041027e3dba04cce7500821e1c45180992492400c9268ba90daa2b6a04cc0070f363fdc90d80b3090e09dc013809881673fdc90d92ab21a9015606381570aa215042a5822d016600540348055010e032456f8033046e1e1c40280cf27ea48d49c581db055a064c14482710d61033e04382d28193032411b8033010e1e1c0a5880503850326799803d010e03b2063c0b3002a01a402a922d1eda00cc043814f247d02ce02480b3258a0a1c2228a97017f12cc0fe8551045216642e780bf018e0cca05fc73517561cea059d22d00aa0054034804901920a1c24d84b3045a08a428780cf1d7202cc05f40cf810e0b4c01e9120819300540348055010e032438d91f9019e051c91f40cf8ff61e2c11040c9810e0982061c78910ce12049e1941b1b55015600a922f002a012403480c30192033c019803d00a9033e91d8ead1092033c9c58073083e32d42878228819f3dbc9258131249103267b3920f006608dc116921b224a055c2a8921f05fa4c0413b8ff681870054034804901b648bc06192c52475030e00a80692496021414a900304de0324569803d1032204c06187a3108e227c067848702fe332433f8c51255215a406ec1ad15e5036e904920f045a0a1c90d912509663fdc01e82d50451030e937822d228d02b613793c325922b4a02dc2e102a238a2025c553281d0126024801d1f420054024830b003a012c801801d00b6401411c81bf200d016e0858293003a1e34436847b2002016c25082112391012e00e8ff08093012483b8015009601248419087210a08e404482a904e2422410b83db0ff21fdc1a18865253a098c1458113012b19ac3ac88cb0865012600a804900d200e405682390186050c8ff80db0b5a50b490186cb240a02543ac815f0a4a04ba06dc0392726480425185da8187492406191fa815b012c00a804900d2491ca1691fd0a1e494414981750172) (ReplayFast.packedGroup 6 0x3b6c92e40318d96466c9268edb24b500b602882072456463490f90d90f823ff200cc17d00020ab40ab81f103fa15042a58061031e076c5c1843f001200640818b7105420a9458f93f2804f01dc0408fbe8033041c993400f80ee02047f04001801e075c00c8001004e2bfc8534027803200040ea4019801e006401381d700022bfc8db4027801e075c00c80012369006600781d70032000457f924e8033003c0eb80490dc2003c34080270d0200c43708001005a003ca0785410b5a2c9421a942d0a4a152c5578ab70832006427981b901c218dc5b8810307de07245bd800910f500c60188049801e0004054924a8063003c0008031001e2adc0348001025208ec02580491649012e03481290416012677a849b0fa644ca018c0170042007478481a11f69003e000800f00ca2bfc92780652571003e0078009006200041789082806300c4007800905e100c60188001019e44ca018c00f0012000401882f1249500c6007800905e200048c9800f002200048fd80712491003e0648001001e464c000802c801f000457f8145001e01d400084010122012ca16850f000200dc0188fd523422c648d94031806200dc3c3804900be499460c928280bf00dc0248299006e00c402480df01c62b12024d2091fee2c6490d40319a2e403c00e91a0805b01248ea4019820e08ba000caff005a00440008ab70032004c1568aaf0a524c4428480f11552150475f83c7264d006655b802d002211740d0843b038a148403681d10a42082c592401380be004a000c02d000230740008c210059000601680010032009409e4019a31e01248e84001805a036c00c825f00620ab4008845d02ae2adc29885410a96076c21f8419093613cc5b3806f0492054412380d701da01a400080f5004a466488280ef230d03d6897923523ee03be0e68299026a322408740eda85a16b4104810d0345035e0fc8c7f077a066200cc02d00320c5406b4019805a035c00c8b0881b70c1401280fa81af48e400c8f78819f154c06b402d805a000c82d8083005a00e4067800308ba036c2a882f5156e01a4076910f1d62128c14d81ff116203d2076c45d05ea01a40418039000607343bf93212332020c01c84a32545036e01680cf01b6000c22e91050aa6503c0349187030a466206dc02d0006467401680cf05fa020c00181ff2331033e016800320b600b406780db01d3000c54740db8aa200ca067c1bb005a000c57f80e9010600b401c8ab70006036c016845d010600e400180ef00d203b406740ef810631cc0a3919681db020c01c8bac81d303bc8d340db975a443206bcea503ca4e12069c6cb23cd00b657f802d02262adc06980a9015a035c365919d24c24974038920481af497c8cd925b00e2480a069cab701a602b406b86cb010600dc3c4886724724984568900c81af020c01b878910ce48dc92f8ad12015034e320815e81534f1c0ab80a90451033ea16850f26ea401a019c1f50a1100c615681f6805b00c420981bb045a033c8cb802d20763cbc1219106805b033c8cb8413037600cc0168089175a463a016c0cf232e06ec06b802d231d033e0dd822d019e034c06d8edb225d036e06780d3037608b406b802d225d034e1169136819f104c0dd80d3019e035c8fb802d805a052a06bc08320ed00b6209822d0059034e0dd923323fe421c0448037279a120480340cf81123b6c05a87871a0600dc78d40b584e21fe440c8217162a02d2022c083029500c61169115037608b4022808901ae11740dd822d008a033c07f81570aa2034c06d86cb23ca0224018814e81b71b2c8f840cfa85a143c01891d11d1a4762022c45d019e011407f40d7a30245ec14e9056808b021c8e591c7008a419a069c08723ce47cc0229074819f50b428791cb238e444c833847f006e020c6d540c980ca069a05fc36902e502ce29082c48157007c0c840a98a422c8a04fc24502f5027631580e880e71204389407181023802030c541015501166398146807b168c2cd8b24806700dc70c4031a0d200dc88a402d805a3c6401b8f32805b00bc0189040804f37a4777854b09a213c419e400589663bd2001c005007a00b40248015004e00cc0018025003a005c80290031ffe08e47f88071055a14a498881e10b4200740859009201606d474586cb013a2b3c806403380c201140198005002a400c04481ef1aed01c67ff8f0501da002c0344061806600b480240459fe200ce0028033017e00cc0138005007a00b400a924700f64954160815b01c61b2c929849b0516495c3358044806700540028033019e47ea019c02d23f9009e0388033004e0014024801500e6027c80180a9055a02cc78280c91ffe4c440308b5b0e0607f2064c23908560322059c09f000a009c0198073002a400c05482ad007a07dc14b90088153022411c803d01ad027e80080738066009c05f8004806700cc038c025003a00847ff90011f6206840854033804e001400a80db23f5009e002802d00920054923802721c20ab4802807d23fa09bc00e923d007a038c5de828b24a619ac0398cd7098e1a945ad854b03c5009e0168015248e48f4002803d009200848fe80890f12001c3c388a50fe62064802826f015231c45de828b24a619ac26386a524b61aac242867c800b00b40139135000a44840198fb8804f012400a8071000a009c059809f002a)))) (q (q (ReplayFast.packedGroup 6 0xec0428126805f00dc02e8085002e2ffc602886700c2013c03687f9015e00bc26c92a500ee4942057c8190ff209c46888b8704ca1b2c952828b068601dc92b9247012a494a03bc1a9165a4392030c03b1ede368c2c5931108b62ea47b9402f885200bc05d9002806f017400b80371e32018483f8035010a1e2403b4061806a016e8438ba905f61a6201bc05d002e016c057806117fe212401b9232815f005c02e8271180a02863fc8819042e2c545c340619ee63ddc138803b010a3014a0c88190d960d0c0538f791eea16a4219405b802e00ec02e80a100b5013613880a7015e0184409804d0271028617780b9180a206404284d90b26029c05040b9980a20643fc82711a22029c17780a18166494a02dc08505460bec05c4053800e1e6c3cb80d904de333c050805b00a50336042827117520994131821706420b8c1a382b911cd018601d84a50532046c053405da2b641dc02e807f002e47ec7b184a1019a47dc5ff8060819b017400b8f6323f6128403f93c9009e47f40d492008153018491a406d80fe493492f84a1279206a492a404f802e30143fc807f0076100434084a500da02a415993c90a6220c413e80cd02b6107c92390df05ca331c118804f03821dd458e40cd80fe00ec160924c80bb3d8c06691f71fe201748ff40cd80fe19bc7b18017019a02cc90040cd894a4f2440791fc805f10a401740c78686374a05cc45b255901de4248037840a143c316402f847a00bc03b80c6802f036c04580012102020400b922d004a00dc91d8253247d00de91f802505e218b42879001090e125c1f34017800242040458037019a48fc91d80bd1eda005c31f8b2d02be490414c8241017100de000923f0002033491d923d01164204040827101ee49040af92430d964914099812d226215342a1803718064374156813b00564c440b681da819b00040459081247e09c417d90dd24864a943fb929d014e02cc9204005890e020414c80048167057c2d480b30c59031e06c87b6811700048fc405d890e29ba018c013164e00c4045820d1fe2448401f91fb0086007403e80c68063033c04480130116010c018803f019a034480481e106160172068c0cd006200fc00980cf0112022c0218fb12012008416040cd806200fc06680128063004c10680cf0116010c7dc9139093e00c489b40cf964e400c0098b27041a44cc01f80cd8116010c03d801d01c61e1c078409f820e05dc0ac409381de038a045c2a719fa19ac3ac80f51869004e009806f8002048a009c3110026043c22e806f054e33f46458231011601a454781710306045a037c10f008605c408b801d00de024c36592608127127c037885d0d96219407d40138622043c04f866b019a004c5478093022e33f411882a7011203e405a80e11ed5024e066801319fa08c433582a7021e06a40f78bed186a085c16d875f0ff21a94432849b096a024c2c5850d0396142a04fc043021e022404f86cb24c2033c7bc409f8216402c92d806f811212140378865016901bea11925e8027057c153809f0c7e2fb400983c915720ab403740cf893e005c067408b99fa0a9c045825b01a203b465e410f964e4aea064c427006a0322086c787183104260a9828315f5039e04480e681f3009413880f908fe33745c74107804a05dc147410399ea3434a114031803a00c207fc49f10b903f6335875904ba30d207dd00d003a02d207ccc2910ca0462076c2a701d903d633582af28a503ae03c80ea81e31fe4077c28b024103b60f381ec81d7121c06240e1806a1e1a02cc0591ca50356243807b2605033615380d503ce033206ad33b16f20e84066c08b01aa03340ca822a81a333f4153808b17da040c16c8d2080b3023426082a714fa034402c822a81b700048c840d7884a0f92021c0432331018642988671092102a021d18700c2010c04480d701b645e47e7804101bf007c16040db81123f3c00f84812846217c43388410f162ed48ca8c8b05161ed48cb40d780c2010c0448245093e3d1401a82b6819f00d40ad4043a326018409e8b2702ce010c64885310152416a056c50d015a142a061c5550b6e030c58180ea8193503ca1680ad8a620802030c061231d01b601d806c815300ec607406180c24662048c111015101868c380610122207c8c980c922f2010405640c9a336033c01f80c92209033e8c9881f015903261068ef8812301848c980890122002c82d803b015b078405690be8187155428640ad9f9e006c02e4091812202247a2803503c2004c16040a986121554401409180c2464a02ec08900b9023e03d8cf080c301843378c910b5218b459382ed0a4a06940dc8e5f0dfa1d74a19933a80eb01ec0024071811e0ad2037c1c725ad01b62528bfc80a32b5c0284065a326018600a917880bf14a498881df0b3e11ac0da8e8a80a304ac239404b806a10a446a4031806202d2024c08300fa3e8201ec6250c6e2efc3ac859d0936308c39e403190ca2172002c6ad026d000655b8aff00020012016c01f018500668ee8fe3219231c48bc400581d23bda000c019000200b40948005007a0852016c311005a4674064924f009248e2016c051019200c200cc0c9015a00640dd8311010a00b4025925724ba3de45e3919c80970214365919b1eee496c5e39254805b000421d819f03f9006600c8051005a00c48ce924f0093) (ReplayFast.packedGroup 6 0x7c287850b0a12162c298801b02fe06041f180ab057a210c422929f0f3e223c207840901462b6c01d84df01ca1ec412c401b8d9603ac243827300f2007c2118421084a017445288c315b619f498985bb01321e843d187bf0fae20643da808f057a0d1c1a28af30e8a06ac00d88d711ba4e740c4815d007600fc3f393430f9a025c06586f5064a05e408240cb910616e4082409980f24ba406e80a480bb09cc03c87a50f16028c97480a50f6a0aec0d7851d17fe073c43c405785a20106018809900120174065802d0012007c02b821f0081032e00491d88133002404c91d5018218b422880870a1e47cc01d8c6c813301e400f8481032e477a016c099005a471204cd1ff01322c9c31680870a1e00ec58c409980f2007c04c820d0621026689091ff23f600fc0a540418a1e18b48ea402d8132010403c802c81934d5499340c38f22039205cc07b0172120401f8197016501260018042801b0a9c00640398002047c01c804881832c9c8ea407f80da01fa05fc0010126027c80040bb80024202041c4a10106214c43388c126d2119205cc07d01bd01de53180771eba08f48f540458076011205ad0c9165a475a04dc01f0135006600480188167002488a40af800244c2049c001012502a636591ce809f140c027409d815241a4250808300760272054d069031a4322050c08d180502761618036812b475c0d491da80973d048bf804b22f901c60388be723a5024e00491d2812316b4013408d986609c43c0408780a2001c834405f8b5211443168c9103be0bb4290811d00bd0216593800680ef021c6d2406d80763192013c02702bd01962d480010a1a18b42ba855d0c320baa02ec03f2229005603e827700ed002600080032322000c0048fcf0082005402e919280130024028c003006d0126044806c80130024074403983be02342d5850b0a420142004c003231e000c01c866b02be06a43ac802700ca00cc2d685030aaa150c027820b001212d4080804901822e0a040c42901cd01fe250885310ce0ac4460401b8036330203bc485020501c6020942480db01ec80a40658ace186c2f882aa80c7007c06a405b908e219402d40618a1e50b48ad405f8cde397c2fd81b880bb01f4016405b803e120455d8a4e80a71d6408086a9049a13342fc8d94809f150c10584b507aa2b3c1fc404d8ed602fa018c031000d004e00980068093189404e4037806e416a01ec7b526122b6a01bc001232200f402180370002001c547812d02be14c40328161004d00de01b9186807b11740038064806f000401b80398086464201bc0810002001c01b917d233e46bc01c801523564d040a54037800e2a3c01a9193151e45e48c78293232e11fc111885910c214c43ff9295263d00d60af85a9004d005e01d8430800f001c01a813d002e001c82d80372326020c01a803b0296465a01bc017000e010c0af85a92336009c77c4035802e001c82d80352326463c021840102be466c365919d025a058c0134035800e463c00b80b30085009e3ac80530a150086632884910a6035a003c007003a3e84003830b000e008400e80171f6214a498885090b1614c42d48cbf2005003633587591869001e006800720fe009c01a908320ee027c7d0403582ce16a4134904f20ee02146488b8918ea3e82013c113001b005c01d8007001a4cd401381b72491009e01d878910ce009c111810d23f5003601d800d23fe020444587f923fe024c803400d80760034013d1f7010209c444580a0801b059c316800d0a1e043458c8ff0801b020403f915a800f005c00380bd004e421c01a9083009a00dc7d0800d009241dc845848519d61b2c0af940f0b5a423401e86fd025d00de843904f006e021c820803f0f0e02d483b404da10e02f48428029002e100484486c31a0e0acc356800d0506320a01ac027002e001c014826b209e41dc01a80378186044a01ad041007e016a013c027000e005c01a8071266a00ec4458819036e017201ac027000e02f400b840100e2341c0279335006d009e00b802700d2013403f888b103200d402ed24923f64ae45c3924f051603f2026c017004e01a400380bd0802341c027807f00760132013c0b3002e001c01d8029004e222c3fc881900c230b402f805c80c3222c40c87f90076008c02ec05d03de4ab405386b100c6497c62690e4809f491c924924b019647ea01ac0351b450136758886708ca00d69b488b8804f0b3c01340078216005c0268f19000e00d4064907e806b001c01a804d1e3250b455790770a1e40c434c8089211603cc82086cb0122423201ac04d006a420a026c017009e0134003801702ce3dbc064922e809b005c0278007009a005a02ed20323fe33347f8404d82ce503c557924d1ede47ec29890df05ca05bc92381a92496013492440539686173c097404f8942020c01bc03b02b500d60b380078216001a017cad5119e2b6a003c05d000e3cfc8278081002e00ec3c4884922de00bc8b1842717be081485c850f00a63f02017d04f002e01a4059916d009a45aa003c05d002e00dc01790831e3200d410e80850efe4a7400387f3211636cc6db82c1019a421a017c03700ba005c017808517fe3014027806109422124433885300da102c919406d894220644338271009a2e1c1328c2901520a2c1a19237012a0522030c04f0076021409f922e809f)) (q (ReplayFast.packedGroup 5 0x464400080bf010a48ea007c20d015e000405e8b2d01923db413e824121ba1c6c08440058002003c8fc8001001e48fc000800f2482003c0498001001e001491e80012322001c009871b041a0c1c8008039003a33ac59383032476121419c807504620a2c62f4005801e00b405d8015000248fc91690012482001491e402d802a003c000923f245a4004920923d04e6121c67a88a300b62c9c91d40158116003e018800923b200b4004800f23aa010c8eb80151fc5003e007802d0012005c22e80c0802f010c8348299005e32440468531014e313c00b402fa0d24754041878b170e4762016c0310059003e02191fd003e00c4901803d005e01448e39069007600fc863800f014100fe17d818d23a900f600191cc805f00bc00191cb002a0302017c0031fc1007e00f803100123f8a016c00923b5007e018804923b2006e017827300f600b4243801b003e00fc10e803d07ce3814422879f253a223c05180a50f6a023c56d82bb09d60da41c2834b105e20b4647882127820104072829f0d0e02da020c4eb0076029c0588251075d00f6139807b090e007c36985150a3200f456d88a3114a1e8c3c580a5011e0d6c1c29351036500fe00d80410b5a00bc01f802d0012007c77980270172476a01fc01b007e01060049158807f00240b391d4805f006c017858b008e007c03e8061256900be017801b22b500be285801f090e143c017807d005a1b2c9028197007e4482017c16723f500b600d802d22c200bc0b3921c805f00b400f8487005e143c1f38845102e006c8b08041030e021c02a912d007f00fc03940478b5a16a48b340418b1616ac9e1921c805f00b400d942d22c100b6243801b003e01ec139802d005e02943d188a315b616ec40c87b5011e0e141ae8745008e235a017c02d00f6121c00d801f008200bc01e8adb114622943d188470f16028c1f1808f057610841ad8385111603943d7804790520d2a020c5bd04e601ec243801f00ce096428988df018a1e4402083e30156018c422803b0f3e066c051404184b2237c9e0879111ae21fc3f3807b090e0314139801f0842109402680410136028c3cf87a30f361dfc40c88a310be00ec01f8405080e023c33e885d070a0ebc2ca81dd0d0a17ba020c27300f6010440c88131116227c0cd867c808309cc03d87b50576011c0728787014e228c6c5867c805b09cc03d8487003e0f9c702884510921e7c44780a3014a2b6c16484eb04b2237c3c8806d018a039200dc01f00f200b4020805704e6121c07586cb00360f9c702884510921e7c44780a3014a2b6c16484eb04b22ffc06188de803700b402080570d9603ac243827300f2) (q (ReplayFast.packedGroup 4 0x2c007801d000a00047f3400f801e00140018011006a4752008c00d000a00448e3800720d2000403f91e08023000c0078005000e41a4000866b006a009c029803301224754034858b15ba155404e8235018e445a006c0050002474c0058025000a001c834803b001a472c01091ea801b006c002800720d200ec0058025008a47540068425005d00360028fe8801700dc003c009000a476400280c1000a001c8ee80a90026000c0d48005000e3f84242845d22ee0234141815f001a009c0488069005600a41fa858b00ee095c6154007800a004c8ee80030002001c7e6807b0d9606a48c2800d0066004401485310095001e00280c1000a004c8ee845d000e01a400186811fc6060c36580950352477c11e800d00523d4a003c013000a0004005806b00e2001a009c00523a200147f1801b0125003e0028ef6801b000c013804f0065001e00291dd0166024c7a99179238a4764040808904e2300c05a40058062000c0038cfd19a60cbc0098001000a48b40078013001a000a002c0012002000c00380592476022c04f9190800700540218003002a00b48e291db002e03040028015005a3f8c00f91d10c7e476c8e291d901fe217c01187f30031007e00f8014805f16a4056402d806200560378093000a022c00080150496003c91640158002) (ReplayFast.packedGroup 1 0x9000a476400980030352000400280070006002c01a815f23aa0274320400b800a4774006800501a600040028007013a475402f80648003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36770 : (runProg 6 (evenMask 217) (s36770,get4 s36770 0) p36770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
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
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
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
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h57 h67 h70 h73 h82 h85 h89 h105 h115 h118 h122 h125
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s36770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R (R (R Z6983 u25 25) u70 70) u89 89),(R u1 Z3 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4550,(R (R (R Z7639 u25 25) u85 85) u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z5264,Z1765,Z1765⟩,⟨(R u112 Z2436 112),(R Z6282 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3735,(R (R Z7119 u25 25) u89 89),(R u1 Z206 1)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4767,Z7806,(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1931,Z5480,Z1931,Z1931⟩,⟨Z2787,(R Z6456 u85 85),Z2787,Z2787⟩⟩,⟨⟨Z475,Z4002,(R Z7307 u82 82),Z475⟩,⟨Z1394,Z4957,Z1394,Z1394⟩,⟨Z2079,Z5849,Z2079,Z2079⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z6717 u70 70) u82 82),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z622,Z4278,(R (R Z7496 u82 82) u118 118),Z622⟩,⟨Z1572,Z5109,Z1572,Z1572⟩,⟨(R u112 Z2281 112),(R Z6061 u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3322,Z6846,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,(R Z7014 u70 70),(R u1 Z43 1)⟩,⟨Z942,Z4626,(R Z7674 u85 85),Z942⟩,⟨Z1819,Z5305,Z1819,Z1819⟩,⟨(R u112 Z2476 112),Z6326,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z268,Z3813,Z7143,Z268⟩,⟨Z1180,Z4801,Z1180,Z1180⟩,⟨Z1990,Z5581,Z1990,Z1990⟩,⟨(R Z2834 u115 115),(R (R Z6500 u25 25) u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z510 u73 73),Z4070,(R (R (R Z7332 u25 25) u85 85) u89 89),(R Z510 u73 73)⟩,⟨(R u32 Z1424 32),Z4993,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2164 105),Z5930,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z3101 u122 122),(R Z6743 u118 118),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z666 u73 73),Z4346,(R Z7523 u82 82),(R Z666 u73 73)⟩,⟨(R u96 Z1604 96),Z5152,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u125 (R u105 Z2333 105) 125),Z6104,(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,⟨Z3376,(R (R (R Z6890 u25 25) u70 70) u89 89),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R (R Z7057 u25 25) u89 89),(R u1 Z104 1)⟩,⟨Z1011,Z4714,(R (R Z7701 u25 25) u89 89),Z1011⟩,⟨Z1852,Z5377,Z1852,Z1852⟩,⟨(R (R (R Z2574 u82 82) u118 118) u122 122),(R Z6364 u82 82),(R (R (R Z2574 u82 82) u118 118) u122 122),(R (R (R Z2574 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z334,Z3854,(R Z7205 u82 82),Z334⟩,⟨(R u32 Z1215 32),Z4875,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2019,Z5712,Z2019,Z2019⟩,⟨(R Z2887 u118 118),Z6556,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z545,Z4138,Z7356,Z545⟩,⟨Z1463,Z5062,Z1463,Z1463⟩,⟨(R u105 Z2217 105),(R (R Z5986 u25 25) u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3176,(R Z6793 u82 82),Z3176,Z3176⟩⟩,⟨⟨(R Z718 u70 70),Z4410,(R (R Z7559 u82 82) u118 118),(R Z718 u70 70)⟩,⟨(R u96 Z1645 96),Z5202,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),Z6138,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3420,(R (R (R Z6935 u25 25) u70 70) u89 89),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z183,Z3663,(R (R Z7090 u82 82) u118 118),Z183⟩,⟨(R Z1063 u17 17),Z4749,(R (R Z7728 u25 25) u89 89),(R Z1063 u17 17)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5429,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R Z2675 u115 115),(R (R Z6408 u25 25) u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z360,Z3878,(R (R Z7242 u25 25) u89 89),Z360⟩,⟨Z1307,Z4930,Z1307,Z1307⟩,⟨(R u48 Z2041 48),Z5779,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2999,Z6616,Z2999,Z2999⟩⟩,⟨⟨Z590,Z4210,(R (R Z7431 u85 85) u122 122),Z590⟩,⟨(R u32 Z1531 32),Z5082,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2243 48),(R Z6032 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 Z3252 125),Z6816,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z747,Z4478,Z7588,Z747⟩,⟨Z1725,Z5228,Z1725,Z1725⟩,⟨(R u48 Z2405 48),(R (R Z6190 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3455,(R (R Z6959 u70 70) u85 85),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3509,(R (R (R Z6988 u25 25) u70 70) u89 89),(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4574,(R Z7644 u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5272,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R Z6294 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R (R Z7124 u25 25) u89 89),(R u1 Z213 1)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u118 118),Z4771,Z7838,(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨Z1950,Z5496,Z1950,Z1950⟩,⟨Z2807,(R Z6472 u85 85),Z2807,Z2807⟩⟩,⟨⟨(R Z484 u9 9),Z4018,(R Z7311 u82 82),(R Z484 u9 9)⟩,⟨Z1406,Z4961,Z1406,Z1406⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z5862,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3054,(R Z6723 u70 70),Z3054,Z3054⟩⟩,⟨⟨(R Z640 u9 9),Z4294,(R (R Z7503 u82 82) u85 85),(R Z640 u9 9)⟩,⟨(R u32 Z1576 32),Z5118,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2292,(R Z6066 u70 70),Z2292,Z2292⟩,⟨Z3327,Z6852,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R (R (R Z7028 u70 70) u118 118) u122 122),(R u65 Z65 65)⟩,⟨Z967,Z4646,(R Z7683 u85 85),Z967⟩,⟨Z1828,Z5312,Z1828,Z1828⟩,⟨(R u112 Z2480 112),Z6334,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z305,Z3820,Z7159,Z305⟩,⟨(R Z1195 u85 85),Z4807,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2002,Z5592,Z2002,Z2002⟩,⟨(R Z2839 u115 115),(R (R Z6512 u25 25) u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z519,Z4090,(R (R Z7338 u85 85) u118 118),Z519⟩,⟨(R u32 Z1431 32),Z5004,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2171 105),Z5960,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u125 Z3134 125),Z6751,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z671,Z4362,(R Z7529 u82 82),Z671⟩,⟨(R u96 Z1608 96),Z5163,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u125 (R u105 Z2338 105) 125),(R Z6114 u82 82),(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,⟨Z3385,(R (R Z6896 u70 70) u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z158,Z3641,Z7064,Z158⟩,⟨Z1023,Z4730,(R (R (R Z7707 u25 25) u89 89) u118 118),Z1023⟩,⟨Z1857,Z5393,Z1857,Z1857⟩,⟨Z2647,(R Z6370 u82 82),Z2647,Z2647⟩⟩,⟨⟨Z341,Z3860,(R (R Z7216 u25 25) u89 89),Z341⟩,⟨(R u32 Z1221 32),Z4906,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2023,Z5727,Z2023,Z2023⟩,⟨(R Z2892 u118 118),Z6570,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4158,(R Z7374 u122 122),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1488 u25 25) u61 61),Z5066,(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨Z3184,(R Z6797 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R Z723 u70 70),Z4430,(R Z7569 u85 85),(R Z723 u70 70)⟩,⟨(R u96 Z1649 96),Z5212,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),Z6153,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3432,(R Z6940 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z187,Z3677,(R (R Z7096 u25 25) u89 89),Z187⟩,⟨Z1095,Z4754,(R Z7761 u118 118),Z1095⟩,⟨Z1905,Z5439,Z1905,Z1905⟩,⟨(R Z2679 u115 115),Z6414,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z385,Z3882,(R (R Z7246 u25 25) u89 89),Z385⟩,⟨Z1333,Z4934,Z1333,Z1333⟩,⟨(R u48 Z2048 48),Z5792,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,Z6624,Z3006,Z3006⟩⟩,⟨⟨Z595,Z4226,(R (R Z7438 u25 25) u89 89),Z595⟩,⟨(R u32 Z1535 32),Z5093,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2253 48),(R Z6037 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6823 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z762,Z4494,Z7603,Z762⟩,⟨Z1749,Z5235,Z1749,Z1749⟩,⟨(R u48 Z2409 48),Z6212,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3462,(R Z6965 u70 70),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3515,(R (R Z6996 u70 70) u118 118),Z35⟩,⟨Z895,Z4590,(R Z7654 u85 85),Z895⟩,⟨(R (R Z1791 u33 33) u51 51),Z5283,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2466 48),(R (R Z6306 u25 25) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3762,(R Z7132 u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1159,Z4776,Z1159,Z1159⟩,⟨(R Z1972 u70 70),Z5506,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6484 u85 85) u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z500,Z4038,(R Z7318 u82 82),Z500⟩,⟨(R Z1410 u89 89),Z4969,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2150,Z5868,Z2150,Z2150⟩,⟨Z3077,Z6731,Z3077,Z3077⟩⟩,⟨⟨Z648,Z4310,(R (R (R Z7513 u25 25) u82 82) u89 89),Z648⟩,⟨(R u32 Z1580 32),Z5138,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z6080 u70 70),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3335,Z6870,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R (R Z7042 u25 25) u89 89),(R u1 Z90 1)⟩,⟨Z989,Z4670,(R (R Z7691 u25 25) u89 89),Z989⟩,⟨Z1843,Z5345,Z1843,Z1843⟩,⟨(R u112 Z2484 112),(R Z6350 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z310,Z3825,Z7168,Z310⟩,⟨Z1199,Z4812,Z1199,Z1199⟩,⟨Z2009,Z5652,Z2009,Z2009⟩,⟨Z2862,(R (R Z6520 u25 25) u89 89),Z2862,Z2862⟩⟩,⟨⟨Z531,Z4106,(R (R Z7344 u25 25) u89 89),Z531⟩,⟨(R u96 Z1445 96),Z5030,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R u125 Z3147 125),Z6766,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z690,Z4378,(R Z7537 u82 82),Z690⟩,⟨(R u32 Z1630 32),Z5185,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2348,(R Z6124 u85 85),Z2348,Z2348⟩,⟨Z3393,(R (R (R Z6906 u25 25) u70 70) u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z162,Z3649,Z7072,Z162⟩,⟨Z1035,Z4736,(R (R (R Z7718 u25 25) u89 89) u118 118),Z1035⟩,⟨Z1865,Z5408,Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6381 u82 82) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3864,(R (R (R Z7227 u25 25) u85 85) u89 89),(R Z349 u67 67)⟩,⟨(R u96 Z1236 96),Z4921,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2027,Z5746,Z2027,Z2027⟩,⟨(R u57 Z2950 57),(R Z6584 u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,Z4178,(R (R (R Z7400 u25 25) u82 82) u89 89),Z565⟩,⟨(R u125 Z1508 125),Z5070,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u105 Z2229 105),Z6008,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R Z3233 u61 61),(R Z6804 u82 82),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z737,Z4446,(R (R Z7578 u25 25) u89 89),Z737⟩,⟨(R u96 Z1653 96),Z5216,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),(R Z6160 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3437,(R (R Z6949 u70 70) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3688,(R Z7102 u118 118),(R Z191 u67 67)⟩,⟨Z1102,Z4758,(R Z7773 u122 122),Z1102⟩,⟨(R Z1918 u97 97),Z5459,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2748,(R Z6432 u118 118),Z2748,Z2748⟩⟩,⟨⟨(R Z400 u70 70),Z3886,Z7255,(R Z400 u70 70)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z4940,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2064 112),Z5813,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3015 57),Z6668,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z605,Z4246,(R (R Z7442 u25 25) u89 89),Z605⟩,⟨(R u96 Z1549 96),Z5097,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2260 48),(R Z6044 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6833 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z771,Z4510,(R (R Z7624 u118 118) u122 122),Z771⟩,⟨Z1753,Z5250,Z1753,Z1753⟩,⟨(R u112 Z2428 112),(R Z6248 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3467,(R (R (R (R Z6971 u25 25) u70 70) u85 85) u89 89),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3524,(R (R Z7004 u70 70) u118 118),(R u1 Z39 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z4606,(R Z7658 u85 85),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5290,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2472 112),Z6314,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z261,Z3794,Z7139,Z261⟩,⟨Z1164,Z4782,Z1164,Z1164⟩,⟨(R (R Z1976 u70 70) u118 118),Z5562,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨Z2823,(R (R Z6494 u25 25) u89 89),Z2823,Z2823⟩⟩,⟨⟨(R Z506 u73 73),Z4054,Z7324,(R Z506 u73 73)⟩,⟨(R u32 Z1414 32),Z4979,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2156,Z5872,Z2156,Z2156⟩,⟨Z3088,(R (R Z6737 u25 25) u89 89),Z3088,Z3088⟩⟩,⟨⟨Z658,Z4330,(R (R (R Z7518 u25 25) u82 82) u89 89),Z658⟩,⟨(R u96 Z1600 96),Z5144,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u125 (R u105 Z2327 105) 125),(R (R Z6090 u70 70) u122 122),(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,⟨Z3352,(R Z6886 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,Z7051,(R u1 Z100 1)⟩,⟨Z993,Z4686,(R (R Z7695 u25 25) u89 89),Z993⟩,⟨Z1847,Z5360,Z1847,Z1847⟩,⟨(R u113 Z2510 113),(R (R (R Z6357 u25 25) u82 82) u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z326,Z3829,(R (R Z7191 u25 25) u89 89),Z326⟩,⟨(R u32 Z1206 32),Z4854,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2015,Z5681,Z2015,Z2015⟩,⟨Z2872,(R (R Z6528 u25 25) u89 89),Z2872,Z2872⟩⟩,⟨⟨(R Z536 u9 9),Z4122,(R (R Z7349 u25 25) u89 89),(R Z536 u9 9)⟩,⟨(R u96 Z1452 96),Z5057,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2211 u41 41),Z5977,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨(R u125 (R Z3154 u121 121) 125),Z6771,(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z703,Z4394,(R (R Z7552 u82 82) u118 118),Z703⟩,⟨(R u32 Z1639 32),Z5193,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2359 48),Z6129,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3399,(R (R (R Z6921 u25 25) u70 70) u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z179,Z3656,(R (R Z7083 u82 82) u85 85),Z179⟩,⟨(R Z1039 u82 82),Z4742,(R (R (R Z7723 u25 25) u89 89) u118 118),(R Z1039 u82 82)⟩,⟨Z1869,Z5417,Z1869,Z1869⟩,⟨Z2671,(R (R Z6392 u82 82) u122 122),Z2671,Z2671⟩⟩,⟨⟨Z354,Z3874,(R Z7236 u85 85),Z354⟩,⟨(R u96 Z1244 96),Z4926,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z5764,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,(R Z6592 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z580,Z4194,(R (R Z7412 u25 25) u89 89),Z580⟩,⟨(R u32 Z1521 32),Z5075,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2234,(R Z6020 u122 122),Z2234,Z2234⟩,⟨(R u125 Z3248 125),Z6810,(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩,⟨⟨Z741,Z4462,(R (R (R Z7583 u25 25) u89 89) u118 118),Z741⟩,⟨(R u96 Z1657 96),Z5224,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,(R Z6178 u82 82),Z2401,Z2401⟩,⟨Z3449,(R (R (R Z6954 u70 70) u82 82) u118 118),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3715,(R Z7109 u85 85),(R u1 Z199 1)⟩,⟨Z1115,Z4762,(R Z7787 u118 118),Z1115⟩,⟨(R Z1923 u97 97),Z5476,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z6449 u25 25) u85 85) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z405 u70 70),Z3986,Z7270,(R Z405 u70 70)⟩,⟨Z1368,Z4948,Z1368,Z1368⟩,⟨(R u112 Z2071 112),Z5832,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3032,(R Z6692 u122 122),Z3032,Z3032⟩⟩,⟨⟨Z616,Z4262,(R (R (R Z7490 u25 25) u82 82) u89 89),Z616⟩,⟨(R u96 Z1559 96),Z5104,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2274 112),(R Z6050 u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3317,(R (R Z6837 u25 25) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z775,Z4530,(R (R (R Z7634 u25 25) u85 85) u89 89),Z775⟩,⟨(R Z1760 u97 97),Z5260,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2432 112),Z6261,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3495,(R (R (R Z6977 u70 70) u85 85) u118 118),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R (R (R Z6984 u25 25) u70 70) u89 89),(R u1 Z4 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4554,(R (R (R (R Z7640 u25 25) u85 85) u89 89) u122 122),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z5265,Z1770,Z1770⟩,⟨(R u112 Z2437 112),(R Z6284 u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3741,(R (R Z7120 u25 25) u89 89),(R u1 Z207 1)⟩,⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),Z4768,(R Z7808 u118 118),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118)⟩,⟨Z1933,Z5484,Z1933,Z1933⟩,⟨Z2795,(R Z6458 u85 85),Z2795,Z2795⟩⟩,⟨⟨Z478,Z4006,(R (R Z7308 u82 82) u85 85),Z478⟩,⟨Z1395,Z4958,Z1395,Z1395⟩,⟨(R u105 Z2110 105),Z5852,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z3048 u121 121),(R Z6718 u70 70),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z628,Z4282,(R Z7497 u82 82),Z628⟩,⟨(R u32 Z1573 32),Z5110,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),(R Z6062 u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3323,Z6848,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,(R (R Z7022 u70 70) u118 118),(R u1 Z44 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4634,(R (R Z7675 u85 85) u122 122),(R (R Z959 u17 17) u51 51)⟩,⟨Z1820,Z5306,Z1820,Z1820⟩,⟨(R u112 Z2477 112),Z6328,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z270,Z3816,(R Z7147 u118 118),Z270⟩,⟨Z1184,Z4802,Z1184,Z1184⟩,⟨Z1993,Z5582,Z1993,Z1993⟩,⟨(R Z2835 u115 115),(R (R Z6502 u25 25) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z512,Z4074,(R Z7333 u85 85),Z512⟩,⟨(R u32 Z1425 32),Z4994,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2166 105),(R Z5954 u70 70),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3103,(R Z6745 u122 122),Z3103,Z3103⟩⟩,⟨⟨(R Z667 u73 73),Z4350,(R Z7525 u82 82),(R Z667 u73 73)⟩,⟨(R u96 Z1605 96),Z5157,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u105 Z2334 105),Z6108,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3378,(R Z6891 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7059,Z141⟩,⟨Z1014,Z4718,(R (R (R Z7702 u25 25) u89 89) u122 122),Z1014⟩,⟨Z1853,Z5379,Z1853,Z1853⟩,⟨Z2628,(R Z6365 u82 82),Z2628,Z2628⟩⟩,⟨⟨Z335,Z3857,(R Z7209 u82 82),Z335⟩,⟨(R u32 Z1216 32),Z4900,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2020,Z5720,Z2020,Z2020⟩,⟨(R Z2888 u118 118),(R Z6560 u122 122),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z548,Z4142,Z7364,Z548⟩,⟨Z1466,Z5063,Z1466,Z1466⟩,⟨(R u105 Z2218 105),(R (R Z5987 u25 25) u89 89),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3180 u61 61),(R (R Z6794 u82 82) u85 85),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨(R Z719 u70 70),Z4414,(R Z7562 u82 82),(R Z719 u70 70)⟩,⟨(R u96 Z1646 96),Z5203,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),Z6148,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3424,(R Z6936 u70 70),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z184,Z3665,(R Z7091 u82 82),Z184⟩,⟨(R (R Z1065 u17 17) u53 53),Z4751,(R (R (R Z7730 u25 25) u89 89) u122 122),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5430,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R Z2676 u115 115),Z6409,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z377,Z3879,(R (R (R Z7243 u25 25) u89 89) u118 118),Z377⟩,⟨Z1325,Z4931,Z1325,Z1325⟩,⟨(R u48 Z2044 48),Z5785,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3000 57),(R Z6617 u122 122),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z591,Z4214,(R (R Z7434 u25 25) u89 89),Z591⟩,⟨(R u32 Z1532 32),Z5089,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2247 48),(R Z6033 u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3254,(R (R (R Z6818 u25 25) u85 85) u89 89),Z3254,Z3254⟩⟩,⟨⟨Z748,Z4482,Z7591,Z748⟩,⟨(R (R Z1735 u33 33) u50 50),Z5230,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R (R Z6191 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3456,(R (R (R Z6960 u25 25) u70 70) u89 89),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R (R (R (R Z6989 u25 25) u70 70) u89 89) u122 122),(R u65 Z22 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4578,(R (R Z7647 u85 85) u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1787 u33 33),Z5277,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2460 48),(R Z6302 u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u65 Z231 65),Z3759,(R (R (R Z7125 u25 25) u89 89) u122 122),(R u65 Z231 65)⟩,⟨Z1148,Z4773,(R Z7844 u118 118),Z1148⟩,⟨Z1951,Z5503,Z1951,Z1951⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z6476 u85 85) u118 118),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z497,Z4022,(R Z7314 u82 82),Z497⟩,⟨(R Z1407 u89 89),Z4962,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z5863,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3055,(R Z6725 u70 70),Z3055,Z3055⟩⟩,⟨⟨(R Z644 u9 9),Z4298,(R (R Z7506 u82 82) u85 85),(R Z644 u9 9)⟩,⟨(R u32 Z1577 32),Z5123,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2295,(R Z6068 u70 70),Z2295,Z2295⟩,⟨Z3328,Z6857,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R (R Z7029 u70 70) u118 118),(R u65 Z70 65)⟩,⟨(R (R Z985 u67 67) u115 115),Z4650,(R (R Z7685 u85 85) u122 122),(R (R Z985 u67 67) u115 115)⟩,⟨Z1834,Z5318,Z1834,Z1834⟩,⟨(R u112 Z2481 112),Z6336,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z306,Z3821,Z7161,Z306⟩,⟨(R Z1196 u85 85),Z4808,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2004,Z5597,Z2004,Z2004⟩,⟨Z2840,(R (R (R Z6514 u25 25) u89 89) u118 118),Z2840,Z2840⟩⟩,⟨⟨Z520,Z4094,(R Z7339 u85 85),Z520⟩,⟨(R u32 Z1432 32),Z5005,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2177,Z5962,Z2177,Z2177⟩,⟨(R u125 Z3135 125),(R (R Z6753 u25 25) u89 89),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z676,Z4366,(R Z7531 u82 82),Z676⟩,⟨Z1624,Z5173,Z1624,Z1624⟩,⟨(R u105 Z2339 105),(R Z6116 u82 82),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3386,(R Z6897 u70 70),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z159,Z3642,Z7066,Z159⟩,⟨Z1024,Z4733,(R (R Z7708 u25 25) u89 89),Z1024⟩,⟨Z1859,Z5394,Z1859,Z1859⟩,⟨Z2648,(R Z6372 u82 82),Z2648,Z2648⟩⟩,⟨⟨Z346,Z3861,Z7217,Z346⟩,⟨(R u96 Z1229 96),Z4910,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2024,Z5743,Z2024,Z2024⟩,⟨(R u57 (R u49 Z2895 49) 57),Z6572,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4162,Z7384,(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1489 u25 25) u61 61),Z5067,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u105 Z2226 105),Z6000,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R (R Z3210 u118 118) u122 122),(R Z6798 u82 82),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z724,Z4434,(R (R Z7573 u85 85) u118 118),Z724⟩,⟨(R u96 Z1650 96),Z5213,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),Z6154,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3433,(R (R Z6941 u70 70) u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3680,Z7098,(R Z188 u67 67)⟩,⟨Z1096,Z4755,Z7764,Z1096⟩,⟨Z1906,Z5450,Z1906,Z1906⟩,⟨(R u125 (R u113 Z2718 113) 125),Z6425,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z386,Z3883,Z7249,Z386⟩,⟨(R (R Z1354 u82 82) u89 89),Z4935,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2050 48),Z5794,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,(R Z6656 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z599,Z4230,(R (R (R Z7439 u25 25) u89 89) u118 118),Z599⟩,⟨(R u96 Z1546 96),Z5094,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2254 48),(R Z6040 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6829 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z763,Z4498,(R Z7618 u118 118),Z763⟩,⟨Z1750,Z5241,Z1750,Z1750⟩,⟨(R u48 Z2410 48),(R Z6224 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3463,(R (R Z6966 u70 70) u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3517,(R Z6999 u70 70),(R u1 Z36 1)⟩,⟨Z897,Z4594,(R (R Z7655 u85 85) u118 118),Z897⟩,⟨Z1796,Z5286,Z1796,Z1796⟩,⟨(R u48 Z2467 48),(R (R Z6307 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z250,Z3763,Z7133,Z250⟩,⟨Z1160,Z4777,Z1160,Z1160⟩,⟨(R (R Z1973 u70 70) u118 118),Z5508,(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨Z2817,(R Z6486 u85 85),Z2817,Z2817⟩⟩,⟨⟨Z501,Z4042,(R Z7320 u85 85),Z501⟩,⟨Z1411,Z4970,Z1411,Z1411⟩,⟨Z2151,Z5869,Z2151,Z2151⟩,⟨Z3078,Z6732,Z3078,Z3078⟩⟩,⟨⟨Z652,Z4314,(R (R (R Z7514 u25 25) u82 82) u89 89),Z652⟩,⟨(R u32 Z1581 32),Z5140,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2319 u61 61),(R (R Z6081 u70 70) u118 118),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3337,Z6872,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7043,(R u1 Z91 1)⟩,⟨Z990,Z4674,(R (R (R Z7692 u25 25) u89 89) u118 118),Z990⟩,⟨Z1844,Z5353,Z1844,Z1844⟩,⟨(R u112 Z2485 112),(R Z6352 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z320,Z3826,(R (R Z7177 u25 25) u89 89),Z320⟩,⟨(R Z1200 u85 85),Z4817,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2010,Z5658,Z2010,Z2010⟩,⟨Z2864,(R (R (R Z6522 u25 25) u89 89) u122 122),Z2864,Z2864⟩⟩,⟨⟨(R Z533 u9 9),Z4110,(R (R Z7345 u25 25) u89 89),(R Z533 u9 9)⟩,⟨(R u96 Z1446 96),Z5047,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2198,(R Z5973 u82 82),Z2198,Z2198⟩,⟨(R u125 Z3151 125),(R (R Z6768 u25 25) u89 89),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z694,Z4382,(R (R Z7541 u82 82) u118 118),Z694⟩,⟨(R u32 Z1634 32),Z5186,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2350 48),(R (R Z6125 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3394,(R Z6907 u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z163,Z3651,Z7078,Z163⟩,⟨(R Z1036 u82 82),Z4737,(R (R Z7719 u25 25) u89 89),(R Z1036 u82 82)⟩,⟨Z1866,Z5409,Z1866,Z1866⟩,⟨Z2665,(R (R Z6384 u82 82) u118 118),Z2665,Z2665⟩⟩,⟨⟨(R Z351 u67 67),Z3866,(R Z7228 u85 85),(R Z351 u67 67)⟩,⟨(R u96 Z1238 96),Z4922,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2028,Z5749,Z2028,Z2028⟩,⟨(R u57 Z2952 57),Z6585,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z567,Z4182,(R Z7402 u82 82),Z567⟩,⟨(R (R Z1513 u85 85) u89 89),Z5071,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u105 Z2230 105),(R Z6012 u118 118),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R Z3234 u61 61),(R (R Z6807 u25 25) u89 89),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z738,Z4450,(R (R Z7579 u25 25) u89 89),Z738⟩,⟨(R u96 Z1654 96),Z5217,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),Z6162,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3439,(R (R Z6950 u70 70) u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3708,Z7103,(R Z192 u67 67)⟩,⟨Z1105,Z4759,(R Z7782 u118 118),Z1105⟩,⟨(R Z1919 u97 97),Z5464,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2749,Z6433,Z2749,Z2749⟩⟩,⟨⟨(R Z401 u70 70),Z3974,Z7257,(R Z401 u70 70)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z4941,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2065 112),Z5814,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R Z6676 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z606,Z4250,(R Z7458 u122 122),Z606⟩,⟨(R u96 Z1556 96),Z5098,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2261 48),(R (R Z6045 u70 70) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z6834 u25 25) u89 89) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z772,Z4514,(R Z7625 u118 118),Z772⟩,⟨Z1755,Z5253,Z1755,Z1755⟩,⟨(R u112 Z2429 112),(R (R Z6250 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3488,(R (R Z6972 u70 70) u85 85),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3525,(R Z7005 u70 70),(R u1 Z40 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z4610,(R (R Z7662 u85 85) u118 118),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5298,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2473 112),Z6315,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z262,Z3799,(R Z7140 u118 118),Z262⟩,⟨Z1167,Z4790,Z1167,Z1167⟩,⟨Z1977,Z5563,Z1977,Z1977⟩,⟨Z2827,(R (R Z6497 u25 25) u89 89),Z2827,Z2827⟩⟩,⟨⟨(R Z507 u73 73),Z4058,Z7326,(R Z507 u73 73)⟩,⟨(R u32 Z1418 32),Z4980,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2158 u41 41),(R Z5879 u70 70),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3098,Z6738,Z3098,Z3098⟩⟩,⟨⟨Z659,Z4334,(R (R (R (R Z7519 u25 25) u82 82) u89 89) u122 122),Z659⟩,⟨(R u96 Z1601 96),Z5145,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2328 105),(R (R Z6092 u70 70) u122 122),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3372,(R (R Z6887 u70 70) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R Z7054 u82 82),(R u1 Z101 1)⟩,⟨Z999,Z4690,(R (R Z7697 u25 25) u89 89),Z999⟩,⟨Z1848,Z5368,Z1848,Z1848⟩,⟨(R u113 Z2517 113),(R (R (R Z6358 u25 25) u82 82) u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3830,Z7193,Z328⟩,⟨(R u32 Z1209 32),Z4868,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,Z5702,Z2016,Z2016⟩,⟨Z2873,Z6538,Z2873,Z2873⟩⟩,⟨⟨Z537,Z4126,(R (R (R Z7350 u25 25) u89 89) u122 122),Z537⟩,⟨(R u96 Z1456 96),Z5058,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2212 u41 41),Z5978,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R u125 (R Z3156 u121 121) 125),Z6773,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z704,Z4398,(R Z7553 u82 82),Z704⟩,⟨(R u32 Z1642 32),Z5195,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),Z6132,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3412,(R Z6928 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z180,Z3658,(R (R (R Z7084 u25 25) u82 82) u89 89),Z180⟩,⟨(R Z1041 u82 82),Z4743,(R (R (R (R Z7724 u25 25) u89 89) u118 118) u122 122),(R Z1041 u82 82)⟩,⟨Z1870,Z5422,Z1870,Z1870⟩,⟨Z2672,(R Z6396 u82 82),Z2672,Z2672⟩⟩,⟨⟨Z356,Z3875,(R (R Z7238 u25 25) u89 89),Z356⟩,⟨(R u96 Z1245 96),Z4927,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z5765,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,Z6596,Z2959,Z2959⟩⟩,⟨⟨Z581,Z4198,(R (R (R Z7423 u25 25) u85 85) u89 89),Z581⟩,⟨(R u32 Z1522 32),Z5077,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2235,Z6024,Z2235,Z2235⟩,⟨(R u125 Z3249 125),Z6812,(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨Z742,Z4466,(R (R Z7584 u25 25) u89 89),Z742⟩,⟨(R u96 Z1658 96),Z5225,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R Z6186 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3451,(R (R Z6955 u70 70) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3716,(R (R Z7113 u85 85) u118 118),(R u1 Z200 1)⟩,⟨Z1119,Z4763,(R Z7789 u118 118),Z1119⟩,⟨Z1924,Z5477,Z1924,Z1924⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R (R Z6450 u25 25) u85 85) u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z459,Z3990,(R Z7285 u118 118),Z459⟩,⟨Z1369,Z4953,Z1369,Z1369⟩,⟨(R u112 Z2073 112),Z5833,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3035,Z6696,Z3035,Z3035⟩⟩,⟨⟨Z617,Z4266,(R Z7491 u82 82),Z617⟩,⟨(R u96 Z1560 96),Z5105,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2275 112),(R (R Z6054 u70 70) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3318,Z6840,Z3318,Z3318⟩⟩,⟨⟨Z777,Z4538,(R (R (R Z7635 u25 25) u85 85) u89 89),Z777⟩,⟨(R Z1761 u97 97),Z5261,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2433 112),Z6272,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3496,(R (R Z6978 u70 70) u85 85),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R (R (R Z6986 u25 25) u70 70) u89 89),(R u1 Z8 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4558,(R (R (R Z7641 u25 25) u85 85) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1772,Z5266,Z1772,Z1772⟩,⟨(R u48 Z2456 48),Z6288,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u1 Z211 1),Z3750,(R (R Z7122 u25 25) u89 89),(R u1 Z211 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z4769,Z7813,(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z1934,Z5486,Z1934,Z1934⟩,⟨Z2796,(R Z6460 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R Z480 u9 9),Z4010,(R (R (R Z7309 u25 25) u82 82) u89 89),(R Z480 u9 9)⟩,⟨Z1396,Z4959,Z1396,Z1396⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5857,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R (R Z6720 u25 25) u70 70) u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z634,Z4286,(R Z7499 u82 82),Z634⟩,⟨(R u32 Z1574 32),Z5111,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2286 112),(R Z6064 u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3325,Z6850,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R Z7025 u70 70),(R u1 Z45 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4638,(R Z7676 u85 85),(R (R Z960 u17 17) u51 51)⟩,⟨Z1821,Z5308,Z1821,Z1821⟩,⟨(R u112 Z2478 112),(R Z6329 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z272,Z3817,(R Z7149 u122 122),Z272⟩,⟨Z1191,Z4804,Z1191,Z1191⟩,⟨Z1996,Z5585,Z1996,Z1996⟩,⟨(R Z2836 u115 115),(R (R Z6504 u25 25) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z517,Z4078,(R Z7335 u85 85),Z517⟩,⟨(R u32 Z1426 32),Z5002,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2167 105),(R Z5956 u70 70),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z3104 u122 122),Z6746,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z669 u73 73),Z4354,(R (R Z7526 u82 82) u118 118),(R Z669 u73 73)⟩,⟨(R u96 Z1606 96),Z5160,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u125 Z2335 125),Z6110,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3380,(R Z6892 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3635,Z7060,Z146⟩,⟨Z1015,Z4722,(R (R Z7703 u25 25) u89 89),Z1015⟩,⟨Z1854,Z5381,Z1854,Z1854⟩,⟨Z2645,(R Z6368 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z336,Z3858,(R (R Z7210 u82 82) u118 118),Z336⟩,⟨(R u32 Z1218 32),Z4903,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z5721,Z2021,Z2021⟩,⟨(R Z2890 u118 118),Z6564,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z557,Z4150,Z7371,Z557⟩,⟨Z1474,Z5064,Z1474,Z1474⟩,⟨(R u105 Z2219 105),Z5994,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R Z3181 u61 61),(R (R (R Z6795 u25 25) u82 82) u89 89),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z720,Z4418,(R (R (R Z7567 u25 25) u85 85) u89 89),Z720⟩,⟨(R u96 Z1647 96),Z5209,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R Z6150 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3425,(R Z6937 u70 70),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z185,Z3668,(R Z7093 u82 82),Z185⟩,⟨(R (R Z1067 u17 17) u53 53),Z4752,Z7744,(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5434,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z2677 u115 115),Z6412,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z378,Z3880,(R (R Z7244 u25 25) u89 89),Z378⟩,⟨Z1327,Z4932,Z1327,Z1327⟩,⟨(R u48 Z2045 48),Z5787,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z3003 57),(R Z6618 u122 122),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z593,Z4218,(R (R Z7435 u25 25) u89 89),Z593⟩,⟨(R u32 Z1533 32),Z5091,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2248 48),(R Z6034 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3262,(R Z6820 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z749,Z4486,(R Z7594 u122 122),Z749⟩,⟨(R (R Z1736 u33 33) u50 50),Z5231,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R (R Z6192 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3458,(R Z6961 u70 70),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3512,(R (R (R Z6990 u25 25) u70 70) u89 89),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4582,(R Z7650 u85 85),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5280,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R Z6304 u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R (R Z7126 u25 25) u89 89),(R u65 Z233 65)⟩,⟨Z1149,Z4774,Z1149,Z1149⟩,⟨Z1955,Z5504,Z1955,Z1955⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6480 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z498,Z4026,(R (R Z7315 u82 82) u118 118),Z498⟩,⟨(R Z1408 u89 89),Z4963,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z5864,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3056,(R (R Z6726 u70 70) u118 118),Z3056,Z3056⟩⟩,⟨⟨Z646,Z4302,(R (R Z7510 u82 82) u85 85),Z646⟩,⟨(R u32 Z1578 32),Z5127,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2304,(R Z6070 u70 70),Z2304,Z2304⟩,⟨Z3331,Z6861,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3594,(R Z7032 u70 70),(R (R Z87 u70 70) u82 82)⟩,⟨(R (R Z986 u67 67) u115 115),Z4662,(R (R Z7688 u25 25) u89 89),(R (R Z986 u67 67) u115 115)⟩,⟨Z1837,Z5323,Z1837,Z1837⟩,⟨(R u112 Z2482 112),Z6344,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z308,Z3823,(R Z7163 u118 118),Z308⟩,⟨(R Z1197 u85 85),Z4809,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2006,Z5621,Z2006,Z2006⟩,⟨Z2841,(R (R (R Z6516 u25 25) u89 89) u118 118),Z2841,Z2841⟩⟩,⟨⟨Z522,Z4098,(R (R Z7340 u85 85) u122 122),Z522⟩,⟨(R u96 Z1440 96),Z5006,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2180,Z5964,Z2180,Z2180⟩,⟨(R u125 Z3141 125),Z6758,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z679,Z4370,(R Z7533 u82 82),Z679⟩,⟨(R u32 Z1628 32),Z5183,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u125 (R u105 Z2340 105) 125),Z6118,(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,⟨Z3388,(R (R Z6903 u70 70) u82 82),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3644,(R Z7068 u82 82),Z160⟩,⟨Z1025,Z4734,(R (R (R Z7709 u25 25) u89 89) u122 122),Z1025⟩,⟨Z1860,Z5404,Z1860,Z1860⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6378 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z347 u67 67),Z3862,Z7221,(R Z347 u67 67)⟩,⟨(R u96 Z1232 96),Z4912,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,Z5744,Z2025,Z2025⟩,⟨(R u57 Z2947 57),Z6577,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4166,Z7386,(R Z563 u67 67)⟩,⟨(R Z1490 u61 61),Z5068,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u105 Z2227 105),Z6005,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3211,(R Z6800 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z735,Z4438,(R Z7574 u85 85),Z735⟩,⟨(R u96 Z1651 96),Z5214,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),Z6156,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3434,(R (R Z6946 u70 70) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3683,Z7099,(R Z189 u67 67)⟩,⟨Z1100,Z4756,(R Z7766 u122 122),Z1100⟩,⟨Z1911,Z5454,Z1911,Z1911⟩,⟨(R u113 Z2719 113),Z6426,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,Z3884,Z7253,Z389⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z4936,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2058 112),Z5811,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3011 57),Z6660,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z600,Z4238,(R (R Z7440 u25 25) u89 89),Z600⟩,⟨(R u96 Z1547 96),Z5095,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2255 48),(R Z6041 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6830 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z764,Z4502,Z7619,Z764⟩,⟨Z1751,Z5242,Z1751,Z1751⟩,⟨(R u48 Z2411 48),(R Z6237 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3464,(R Z6967 u70 70),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3519,(R Z7001 u70 70),(R u1 Z37 1)⟩,⟨Z900,Z4598,(R Z7656 u85 85),Z900⟩,⟨(R (R Z1812 u97 97) u115 115),Z5287,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2469 48),Z6310,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z257,Z3764,Z7135,Z257⟩,⟨Z1161,Z4779,Z1161,Z1161⟩,⟨(R (R Z1974 u70 70) u118 118),Z5537,(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨Z2821,(R Z6488 u85 85),Z2821,Z2821⟩⟩,⟨⟨Z503,Z4046,(R (R Z7321 u25 25) u89 89),Z503⟩,⟨(R Z1412 u89 89),Z4971,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2153,Z5870,Z2153,Z2153⟩,⟨Z3086,(R Z6734 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z653,Z4318,(R (R (R Z7516 u25 25) u82 82) u89 89),Z653⟩,⟨(R u32 Z1582 32),Z5142,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2320 u41 41) u61 61),(R (R Z6084 u70 70) u118 118),(R (R Z2320 u41 41) u61 61),(R (R Z2320 u41 41) u61 61)⟩,⟨Z3339,(R Z6876 u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7049,(R u1 Z92 1)⟩,⟨Z991,Z4678,(R (R Z7693 u25 25) u89 89),Z991⟩,⟨Z1845,Z5357,Z1845,Z1845⟩,⟨(R u112 Z2487 112),(R (R Z6354 u82 82) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z321,Z3827,Z7180,Z321⟩,⟨Z1201,Z4829,Z1201,Z1201⟩,⟨Z2013,Z5668,Z2013,Z2013⟩,⟨Z2865,(R (R (R Z6524 u25 25) u89 89) u122 122),Z2865,Z2865⟩⟩,⟨⟨(R Z534 u9 9),Z4114,(R (R Z7347 u25 25) u89 89),(R Z534 u9 9)⟩,⟨(R u96 Z1450 96),Z5053,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2207,(R Z5974 u82 82),Z2207,Z2207⟩,⟨(R u125 (R Z3152 u121 121) 125),Z6769,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z695,Z4386,(R (R Z7543 u82 82) u122 122),Z695⟩,⟨(R u32 Z1636 32),Z5189,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),(R (R Z6126 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,(R Z6909 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z164,Z3653,(R Z7079 u122 122),Z164⟩,⟨(R Z1037 u82 82),Z4738,(R (R (R Z7720 u25 25) u89 89) u122 122),(R Z1037 u82 82)⟩,⟨Z1867,Z5414,Z1867,Z1867⟩,⟨Z2667,(R Z6386 u82 82),Z2667,Z2667⟩⟩,⟨⟨(R Z352 u67 67),Z3868,(R Z7230 u85 85),(R Z352 u67 67)⟩,⟨(R u96 Z1241 96),Z4923,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2029,Z5757,Z2029,Z2029⟩,⟨(R u57 Z2953 57),Z6586,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z568,Z4186,(R (R Z7406 u82 82) u118 118),Z568⟩,⟨Z1519,Z5072,Z1519,Z1519⟩,⟨(R u105 Z2231 105),Z6016,(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨(R Z3235 u61 61),Z6808,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z739,Z4454,(R (R Z7580 u25 25) u89 89),Z739⟩,⟨(R u96 Z1655 96),Z5218,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),Z6164,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3445,(R (R Z6951 u70 70) u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z194,Z3710,Z7105,Z194⟩,⟨Z1113,Z4760,Z7783,Z1113⟩,⟨(R Z1920 u97 97),Z5468,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2750,(R Z6440 u122 122),Z2750,Z2750⟩⟩,⟨⟨(R Z403 u70 70),Z3978,Z7259,(R Z403 u70 70)⟩,⟨(R (R Z1359 u82 82) u122 122),Z4945,(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨(R u112 Z2067 112),Z5816,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3024 u51 51),(R (R Z6680 u118 118) u122 122),(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨Z613,Z4254,(R (R Z7480 u118 118) u122 122),Z613⟩,⟨(R u96 Z1557 96),Z5100,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2269 112),(R (R Z6046 u70 70) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6835 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z773,Z4518,Z7628,Z773⟩,⟨Z1757,Z5258,Z1757,Z1757⟩,⟨(R u112 Z2430 112),Z6253,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3489,(R (R Z6973 u70 70) u85 85),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3531,(R Z7007 u70 70),(R u1 Z41 1)⟩,⟨Z936,Z4614,(R (R Z7664 u85 85) u122 122),Z936⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5303,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2474 112),Z6317,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z263,Z3800,Z7141,Z263⟩,⟨Z1172,Z4799,Z1172,Z1172⟩,⟨Z1978,Z5564,Z1978,Z1978⟩,⟨Z2828,(R (R Z6498 u25 25) u89 89),Z2828,Z2828⟩⟩,⟨⟨(R Z508 u73 73),Z4062,Z7328,(R Z508 u73 73)⟩,⟨(R u32 Z1419 32),Z4983,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u41 41),Z5883,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R Z3099 u122 122),Z6739,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z660,Z4338,(R (R (R Z7520 u25 25) u82 82) u89 89),Z660⟩,⟨(R u96 Z1602 96),Z5146,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u125 Z2331 125),(R Z6096 u70 70),(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3373,(R Z6888 u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,Z7055,(R u1 Z102 1)⟩,⟨Z1005,Z4694,(R (R Z7699 u25 25) u89 89),Z1005⟩,⟨Z1850,Z5374,Z1850,Z1850⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R Z6361 u82 82),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121)⟩⟩,⟨⟨Z329,Z3831,(R Z7202 u82 82),Z329⟩,⟨(R u32 Z1210 32),Z4870,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2017,Z5706,Z2017,Z2017⟩,⟨Z2876,Z6540,Z2876,Z2876⟩⟩,⟨⟨(R Z538 u9 9),Z4130,(R (R Z7351 u25 25) u89 89),(R Z538 u9 9)⟩,⟨(R u96 Z1457 96),Z5059,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2213 u41 41),(R Z5982 u85 85),(R Z2213 u41 41),(R Z2213 u41 41)⟩,⟨(R u125 (R Z3157 u121 121) 125),Z6775,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z707,Z4402,(R Z7555 u82 82),Z707⟩,⟨(R u96 Z1643 96),Z5196,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),Z6133,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3415,(R (R Z6932 u70 70) u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z181,Z3660,(R Z7085 u82 82),Z181⟩,⟨Z1044,Z4745,(R (R (R Z7725 u25 25) u89 89) u118 118),Z1044⟩,⟨Z1871,Z5423,Z1871,Z1871⟩,⟨Z2673,(R Z6402 u85 85),Z2673,Z2673⟩⟩,⟨⟨Z357,Z3876,(R (R Z7239 u25 25) u89 89),Z357⟩,⟨(R u96 Z1247 96),Z4928,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z5775,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2962,Z6608,Z2962,Z2962⟩⟩,⟨⟨Z586,Z4202,(R Z7425 u85 85),Z586⟩,⟨(R u32 Z1523 32),Z5078,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2240,(R Z6029 u70 70),Z2240,Z2240⟩,⟨(R u125 Z3250 125),(R Z6813 u118 118),(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨Z745,Z4470,(R (R (R Z7585 u25 25) u89 89) u122 122),Z745⟩,⟨Z1712,Z5226,Z1712,Z1712⟩,⟨(R u48 Z2403 48),(R Z6188 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,(R (R (R Z6956 u70 70) u82 82) u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3719,(R Z7114 u85 85),(R u1 Z201 1)⟩,⟨Z1121,Z4764,Z7792,Z1121⟩,⟨Z1927,Z5478,Z1927,Z1927⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z6451 u25 25) u85 85) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z471,Z3994,(R (R Z7296 u25 25) u89 89),Z471⟩,⟨Z1380,Z4955,Z1380,Z1380⟩,⟨(R u112 Z2074 112),Z5836,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,(R Z6704 u122 122),Z3044,Z3044⟩⟩,⟨⟨Z618,Z4270,(R Z7492 u82 82),Z618⟩,⟨(R u96 Z1561 96),Z5106,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2279 112),(R (R Z6056 u70 70) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3319,Z6842,Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4542,(R (R (R Z7637 u25 25) u85 85) u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1762 u97 97),Z5262,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2434 112),(R Z6273 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3498,(R (R Z6980 u70 70) u85 85),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3506,(R (R (R (R Z6987 u25 25) u70 70) u89 89) u118 118),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4566,(R Z7643 u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1774,Z5267,Z1774,Z1774⟩,⟨(R u48 Z2457 48),(R Z6293 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u1 Z212 1),Z3756,(R (R (R Z7123 u25 25) u89 89) u118 118),(R u1 Z212 1)⟩,⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),Z4770,(R Z7835 u118 118),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118)⟩,⟨Z1943,Z5487,Z1943,Z1943⟩,⟨Z2797,(R Z6462 u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z483 u9 9),Z4014,(R Z7310 u82 82),(R Z483 u9 9)⟩,⟨Z1404,Z4960,Z1404,Z1404⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z5859,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z6721 u70 70),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z639 u9 9),Z4290,(R (R (R (R Z7501 u25 25) u82 82) u85 85) u89 89),(R Z639 u9 9)⟩,⟨(R u32 Z1575 32),Z5114,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),(R Z6065 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3326,(R Z6851 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R (R Z7027 u70 70) u118 118),(R u65 Z63 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z4642,(R (R Z7680 u85 85) u118 118),(R (R Z962 u17 17) u51 51)⟩,⟨Z1822,Z5309,Z1822,Z1822⟩,⟨(R u112 Z2479 112),(R Z6330 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z300,Z3818,Z7150,Z300⟩,⟨Z1193,Z4805,Z1193,Z1193⟩,⟨Z2001,Z5586,Z2001,Z2001⟩,⟨(R Z2838 u115 115),(R (R Z6510 u25 25) u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z518,Z4082,(R Z7337 u85 85),Z518⟩,⟨(R u32 Z1430 32),Z5003,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2169 105),Z5958,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u125 Z3133 125),(R Z6750 u82 82),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨(R Z670 u73 73),Z4358,(R (R Z7528 u82 82) u122 122),(R Z670 u73 73)⟩,⟨(R u96 Z1607 96),Z5161,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u125 Z2337 125),(R Z6113 u82 82),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3384,(R Z6893 u70 70),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z148,Z3639,Z7062,Z148⟩,⟨Z1021,Z4726,(R (R Z7706 u25 25) u89 89),Z1021⟩,⟨Z1856,Z5386,Z1856,Z1856⟩,⟨Z2646,(R Z6369 u82 82),Z2646,Z2646⟩⟩,⟨⟨Z340,Z3859,(R Z7215 u85 85),Z340⟩,⟨(R u32 Z1219 32),Z4904,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,Z5723,Z2022,Z2022⟩,⟨Z2891,Z6569,Z2891,Z2891⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4154,(R Z7372 u118 118),(R (R Z559 u67 67) u73 73)⟩,⟨Z1480,Z5065,Z1480,Z1480⟩,⟨Z2223,Z5996,Z2223,Z2223⟩,⟨(R Z3182 u61 61),(R Z6796 u82 82),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R Z721 u70 70),Z4422,(R Z7568 u85 85),(R Z721 u70 70)⟩,⟨(R u96 Z1648 96),Z5211,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),(R Z6152 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3427,(R Z6938 u70 70),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z186,Z3670,(R Z7095 u85 85),Z186⟩,⟨(R (R Z1068 u17 17) u53 53),Z4753,(R Z7745 u122 122),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1899,Z5436,Z1899,Z1899⟩,⟨(R Z2678 u115 115),Z6413,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z379,Z3881,(R (R (R Z7245 u25 25) u89 89) u122 122),Z379⟩,⟨(R Z1330 u25 25),Z4933,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2047 48),Z5788,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,(R Z6620 u122 122),Z3005,Z3005⟩⟩,⟨⟨Z594,Z4222,(R (R Z7436 u25 25) u89 89),Z594⟩,⟨(R u32 Z1534 32),Z5092,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2249 48),(R Z6036 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3264,(R Z6821 u85 85),Z3264,Z3264⟩⟩,⟨⟨Z761,Z4490,Z7595,Z761⟩,⟨(R (R Z1737 u33 33) u50 50),Z5233,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6202,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3460,(R Z6962 u70 70),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3514,(R Z6993 u70 70),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨Z894,Z4586,(R Z7652 u85 85),Z894⟩,⟨(R (R Z1789 u33 33) u51 51),Z5281,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2464 48),(R (R Z6305 u25 25) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R u65 Z238 65),Z3761,Z7131,(R u65 Z238 65)⟩,⟨Z1155,Z4775,Z1155,Z1155⟩,⟨(R Z1971 u118 118),Z5505,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2811 u53 53),(R (R Z6482 u85 85) u122 122),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z499,Z4034,(R Z7316 u82 82),Z499⟩,⟨(R Z1409 u89 89),Z4968,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2136,Z5865,Z2136,Z2136⟩,⟨Z3075,(R Z6729 u70 70),Z3075,Z3075⟩⟩,⟨⟨Z647,Z4306,(R (R (R Z7512 u25 25) u82 82) u89 89),Z647⟩,⟨(R u32 Z1579 32),Z5133,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2316 u41 41) u61 61),(R Z6078 u70 70),(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,⟨Z3333,(R Z6869 u118 118),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,Z7038,(R u1 Z89 1)⟩,⟨(R (R Z988 u67 67) u115 115),Z4666,(R (R Z7689 u25 25) u89 89),(R (R Z988 u67 67) u115 115)⟩,⟨Z1840,Z5325,Z1840,Z1840⟩,⟨(R u112 Z2483 112),(R Z6349 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z309,Z3824,(R Z7167 u122 122),Z309⟩,⟨(R Z1198 u85 85),Z4810,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2007,Z5649,Z2007,Z2007⟩,⟨Z2861,(R (R Z6518 u25 25) u89 89),Z2861,Z2861⟩⟩,⟨⟨Z529,Z4102,(R (R Z7343 u25 25) u89 89),Z529⟩,⟨(R u96 Z1444 96),Z5007,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2188 u122 122),Z5968,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u125 Z3145 125),(R Z6765 u82 82),(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z680,Z4374,(R (R Z7534 u82 82) u118 118),Z680⟩,⟨(R u32 Z1629 32),Z5184,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u125 Z2341 125),(R Z6122 u85 85),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3392,(R (R Z6905 u70 70) u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z161,Z3645,(R (R Z7071 u25 25) u89 89),Z161⟩,⟨Z1034,Z4735,(R (R Z7710 u25 25) u89 89),Z1034⟩,⟨Z1863,Z5405,Z1863,Z1863⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6380 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z348 u67 67),Z3863,(R Z7224 u122 122),(R Z348 u67 67)⟩,⟨(R u96 Z1235 96),Z4916,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2026,Z5745,Z2026,Z2026⟩,⟨(R u57 Z2949 57),Z6580,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4174,(R (R Z7399 u82 82) u85 85),(R (R Z564 u67 67) u73 73)⟩,⟨(R u125 Z1502 125),Z5069,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u105 Z2228 105),Z6006,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R Z3232 u61 61),(R Z6802 u82 82),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z736,Z4442,(R Z7576 u85 85),Z736⟩,⟨(R u96 Z1652 96),Z5215,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),(R Z6158 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3436,(R (R (R (R Z6948 u25 25) u70 70) u82 82) u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3684,Z7101,(R Z190 u67 67)⟩,⟨Z1101,Z4757,(R Z7771 u118 118),Z1101⟩,⟨Z1912,Z5455,Z1912,Z1912⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6428,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z398,Z3885,(R Z7254 u122 122),Z398⟩,⟨(R (R Z1356 u89 89) u122 122),Z4939,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2061 112),Z5812,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3012 57),(R Z6664 u122 122),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z601,Z4242,(R (R (R Z7441 u25 25) u89 89) u122 122),Z601⟩,⟨(R u96 Z1548 96),Z5096,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2259 48),(R Z6042 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6831 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z765,Z4506,Z7621,Z765⟩,⟨Z1752,Z5249,Z1752,Z1752⟩,⟨Z2427,(R Z6240 u82 82),Z2427,Z2427⟩,⟨Z3465,(R Z6969 u70 70),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3521,(R Z7003 u70 70),(R u1 Z38 1)⟩,⟨(R (R Z906 u17 17) u50 50),Z4602,(R (R Z7657 u85 85) u122 122),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5288,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2471 48),Z6313,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z258,Z3793,Z7137,Z258⟩,⟨Z1162,Z4780,Z1162,Z1162⟩,⟨(R (R Z1975 u70 70) u118 118),Z5555,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2822,(R (R Z6493 u25 25) u89 89),Z2822,Z2822⟩⟩,⟨⟨Z504,Z4050,Z7323,Z504⟩,⟨Z1413,Z4972,Z1413,Z1413⟩,⟨Z2155,Z5871,Z2155,Z2155⟩,⟨Z3087,Z6735,Z3087,Z3087⟩⟩,⟨⟨Z654,Z4322,(R (R (R (R Z7517 u25 25) u82 82) u89 89) u118 118),Z654⟩,⟨(R u96 Z1599 96),Z5143,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2326 105),(R Z6088 u70 70),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3351,(R Z6884 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R Z7050 u122 122),(R u1 Z99 1)⟩,⟨Z992,Z4682,(R (R (R Z7694 u25 25) u89 89) u122 122),Z992⟩,⟨Z1846,Z5359,Z1846,Z1846⟩,⟨(R u113 Z2507 113),(R (R Z6356 u82 82) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z323,Z3828,(R Z7185 u122 122),Z323⟩,⟨(R u32 Z1203 32),Z4840,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2014,Z5669,Z2014,Z2014⟩,⟨Z2866,(R (R Z6525 u25 25) u89 89),Z2866,Z2866⟩⟩,⟨⟨(R Z535 u9 9),Z4118,(R (R (R Z7348 u25 25) u89 89) u118 118),(R Z535 u9 9)⟩,⟨(R u96 Z1451 96),Z5056,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2209,(R Z5976 u82 82),Z2209,Z2209⟩,⟨(R u125 (R Z3153 u121 121) 125),Z6770,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z697,Z4390,(R Z7544 u82 82),Z697⟩,⟨(R u32 Z1637 32),Z5192,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2352 48),(R (R Z6127 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,(R (R Z6912 u70 70) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z178,Z3654,(R Z7082 u82 82),Z178⟩,⟨(R Z1038 u82 82),Z4740,(R (R Z7721 u25 25) u89 89),(R Z1038 u82 82)⟩,⟨Z1868,Z5416,Z1868,Z1868⟩,⟨Z2669,(R Z6388 u82 82),Z2669,Z2669⟩⟩,⟨⟨Z353,Z3873,(R Z7232 u85 85),Z353⟩,⟨(R u96 Z1242 96),Z4924,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,Z5759,Z2030,Z2030⟩,⟨(R u57 Z2956 57),Z6588,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z569,Z4190,(R Z7407 u82 82),Z569⟩,⟨(R u32 Z1520 32),Z5074,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2232,(R Z6018 u122 122),Z2232,Z2232⟩,⟨Z3236,Z6809,Z3236,Z3236⟩⟩,⟨⟨Z740,Z4458,(R (R Z7582 u25 25) u89 89),Z740⟩,⟨(R u96 Z1656 96),Z5220,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2390 112),Z6172,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3446,(R (R Z6953 u70 70) u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3712,(R (R (R Z7107 u25 25) u85 85) u89 89),(R u1 Z195 1)⟩,⟨Z1114,Z4761,Z7785,Z1114⟩,⟨(R Z1922 u97 97),Z5473,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2754,Z6444,Z2754,Z2754⟩⟩,⟨⟨Z404,Z3982,(R Z7262 u122 122),Z404⟩,⟨Z1360,Z4946,Z1360,Z1360⟩,⟨(R u112 Z2070 112),Z5828,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3031,(R Z6684 u118 118),Z3031,Z3031⟩⟩,⟨⟨Z614,Z4258,(R (R Z7489 u82 82) u85 85),Z614⟩,⟨(R u96 Z1558 96),Z5101,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2273 112),(R (R Z6048 u70 70) u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z6836 u25 25) u89 89) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z774,Z4522,(R (R (R Z7633 u25 25) u85 85) u89 89),Z774⟩,⟨(R Z1759 u97 97),Z5259,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2431 112),Z6256,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3491,(R (R Z6974 u70 70) u85 85),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3533,(R (R Z7011 u70 70) u118 118),(R u1 Z42 1)⟩,⟨Z941,Z4618,(R Z7665 u85 85),Z941⟩,⟨Z1818,Z5304,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z6318,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z267,Z3810,(R Z7142 u122 122),Z267⟩,⟨Z1173,Z4800,Z1173,Z1173⟩,⟨Z1989,Z5577,Z1989,Z1989⟩,⟨Z2833,(R (R Z6499 u25 25) u89 89),Z2833,Z2833⟩⟩,⟨⟨(R Z509 u73 73),Z4066,Z7330,(R Z509 u73 73)⟩,⟨(R u32 Z1420 32),Z4985,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2162,Z5895,Z2162,Z2162⟩,⟨(R Z3100 u122 122),Z6742,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R Z665 u73 73),Z4342,(R Z7522 u82 82),(R Z665 u73 73)⟩,⟨(R u96 Z1603 96),Z5147,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u105 Z2332 105),Z6102,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3375,(R (R Z6889 u70 70) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R Z7056 u85 85),(R u1 Z103 1)⟩,⟨Z1010,Z4710,(R (R (R Z7700 u25 25) u89 89) u118 118),Z1010⟩,⟨Z1851,Z5376,Z1851,Z1851⟩,⟨(R u113 Z2551 113),(R Z6362 u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z330,Z3832,(R (R (R Z7204 u25 25) u82 82) u89 89),Z330⟩,⟨(R u32 Z1212 32),Z4873,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2018,Z5707,Z2018,Z2018⟩,⟨Z2885,(R Z6552 u118 118),Z2885,Z2885⟩⟩,⟨⟨Z544,Z4134,Z7353,Z544⟩,⟨(R u96 Z1458 96),Z5060,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2214,(R (R Z5985 u25 25) u89 89),Z2214,Z2214⟩,⟨Z3158,(R (R Z6782 u25 25) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z716,Z4406,(R (R (R Z7558 u82 82) u118 118) u122 122),Z716⟩,⟨(R u96 Z1644 96),Z5197,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),Z6134,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3417,(R (R Z6934 u70 70) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z182,Z3661,(R Z7089 u82 82),Z182⟩,⟨Z1050,Z4746,(R (R (R Z7727 u25 25) u89 89) u122 122),Z1050⟩,⟨Z1873,Z5427,Z1873,Z1873⟩,⟨Z2674,(R Z6404 u85 85),Z2674,Z2674⟩⟩,⟨⟨Z359,Z3877,(R (R Z7240 u25 25) u89 89),Z359⟩,⟨Z1250,Z4929,Z1250,Z1250⟩,⟨(R u48 Z2039 48),Z5776,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2965,Z6614,Z2965,Z2965⟩⟩,⟨⟨Z588,Z4206,(R (R Z7429 u85 85) u118 118),Z588⟩,⟨(R u32 Z1530 32),Z5080,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2242,(R Z6030 u70 70),Z2242,Z2242⟩,⟨(R u125 Z3251 125),Z6814,(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z746,Z4474,(R (R Z7586 u25 25) u89 89),Z746⟩,⟨Z1723,Z5227,Z1723,Z1723⟩,⟨(R u48 Z2404 48),(R (R Z6189 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3454,(R (R Z6957 u70 70) u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3733,(R (R Z7118 u25 25) u89 89),(R u1 Z205 1)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4765,(R Z7805 u122 122),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1930,Z5479,Z1930,Z1930⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z6452 u25 25) u85 85) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z3998,Z7298,Z472⟩,⟨(R Z1383 u25 25),Z4956,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2076 112),Z5837,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z6713 u70 70),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z621,Z4274,(R Z7495 u82 82),Z621⟩,⟨Z1570,Z5107,Z1570,Z1570⟩,⟨(R u112 Z2280 112),(R (R (R Z6058 u25 25) u70 70) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3321,(R Z6845 u122 122),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4546,(R (R (R (R Z7638 u25 25) u85 85) u89 89) u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1763 u97 97),Z5263,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2435 112),(R Z6274 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3500,(R (R (R Z6982 u25 25) u70 70) u89 89),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36770 ok36770)
