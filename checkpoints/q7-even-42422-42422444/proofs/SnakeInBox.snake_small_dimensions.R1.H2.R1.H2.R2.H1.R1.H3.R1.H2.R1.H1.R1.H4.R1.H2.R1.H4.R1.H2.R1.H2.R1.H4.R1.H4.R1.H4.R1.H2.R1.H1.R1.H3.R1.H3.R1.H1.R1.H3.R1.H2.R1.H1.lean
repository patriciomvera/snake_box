import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s16150 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8781713137456840015942) (lf 2113540) (lf 2113540)) (lf 12416639129) (lf 1892581) (lf 107763145932836)) (node (lf 10182981059645553156100) (lf 8412670170696942895236) (lf 9372026984762365821102) (lf 7231871352502177021966)) (node (lf 1351717) (lf 114912858300615) (lf 3326229) (lf 7748515298953851863062)) (node (lf 15906250925) (lf 122609976631495) (lf 3457393) (lf 7453367404769078444074))) (node (node (node (lf 10134610055) (lf 1071967769774112842) (lf 10134610055) (lf 10134610055)) (lf 1532059) (lf 16040911047) (lf 127554758180906)) (node (lf 118209782145159) (lf 44535120453701) (lf 958547) (lf 945833994858676238)) (node (lf 161631833489447) (lf 8781587041621250719886) (lf 3211559) (lf 1062931983217033238)) (node (lf 131403384971431) (lf 50033349713947) (lf 14093918290) (lf 909820591136653354))) (node (node (node (lf 10537279621) (lf 129750291873900) (lf 10537279621) (lf 10537279621)) (lf 12819325111) (lf 9150666052579047833768) (lf 129755660517446)) (node (lf 1270064576834289691) (lf 181424653697099) (lf 16980484317) (lf 7453250299084138692628)) (node (lf 101716168335525) (lf 50033618231379) (lf 3408193) (lf 7305676355290286866468)) (node (lf 11879686313) (lf 6241755165) (lf 130851414065166) (lf 7748524331441874059332))) (node (node (lf 113811198697611) (lf 1614019) (lf 139104127590605) (lf 130857453863016)) (node (lf 17044242358287) (lf 130305886871749) (lf 3219847) (lf 1071938083094380564)) (node (lf 837765199746654346) (lf 119311307530389) (lf 3244363) (lf 7748515307749944885286)) (node (lf 12685058213) (lf 17114587355) (lf 90170020102166) (lf 1044942873474957380)))) (node (node (node (node (lf 1138823) (lf 108859570946118) (lf 1138823) (lf 1138823)) (lf 16711622837) (lf 1892547) (lf 11006820388)) (node (lf 810733705035423876) (lf 179225630408775) (lf 111225898279995991730552880) (lf 7748398200965493506062)) (node (lf 1315079681179164676) (lf 114912858267791) (lf 3408153) (lf 882787998121885718)) (node (lf 15906349229) (lf 999917878962077846) (lf 3187075) (lf 882798993238163498))) (node (node (node (lf 13355901063) (lf 8781695129655400267858) (lf 13355901063) (lf 13355901063)) (lf 12685107373) (lf 1908841) (lf 11409473578)) (node (lf 963870386017198214) (lf 114912455614661) (lf 8523800631) (lf 1062927585170522126)) (node (lf 127005875314855) (lf 7583965201) (lf 3326247) (lf 7748371185964799000602)) (node (lf 131403384938639) (lf 14832853195) (lf 2105462) (lf 945849388021465130))) (node (node (lf 13758734493) (lf 12819292335) (lf 15906726091) (lf 115462277578826)) (node (lf 981886983818403978) (lf 8634058124478226456770) (lf 17114718431) (lf 765693308432629780)) (node (lf 828759099802173604) (lf 1522266157846528083) (lf 3227973) (lf 765702104525652004)) (node (lf 16174686377) (lf 14832853149) (lf 90169885884436) (lf 7748542345840383574084))) (node (node (lf 7600842263877932630150) (lf 1613893) (lf 9298240007368015970476) (lf 15838642284)) (node (lf 7010483411371519295630) (lf 130306155323589) (lf 3318163) (lf 738672810179985430)) (node (lf 1053944579064422538) (lf 119311307415701) (lf 3342675) (lf 891803993603883046)) (node (lf 1499191) (lf 14967038111) (lf 111060741341206) (lf 1071964471373447236)))) (node (node (node (node (lf 4630683653) (lf 945866980207509578) (lf 4630683653) (lf 4630683653)) (lf 1414164371881811994) (lf 15638241445) (lf 129753513033766)) (node (lf 1237015) (lf 118210990497927) (lf 132507191877809) (lf 8781532962685419290638)) (node (lf 810742502202318980) (lf 131406606491851) (lf 3391773) (lf 8560199059796312801302)) (node (lf 61026049810471) (lf 16711885015) (lf 3383707) (lf 8781541985277836836906))) (node (node (node (lf 1400971) (lf 1062964968565866578) (lf 1400971) (lf 1400971)) (lf 12685058205) (lf 128108608430249) (lf 127556503011396)) (node (lf 972865490711134356) (lf 128107668906183) (lf 17114554555) (lf 78073245368334)) (node (lf 1035923583082487942) (lf 14027448465) (lf 3260715) (lf 765696606967513114)) (node (lf 8781505959233624260750) (lf 14967070923) (lf 84671925010446) (lf 1044928579958013994))) (node (node (lf 918828892453732490) (lf 17114325151) (lf 1925323) (lf 13556940874)) (node (lf 10478164998020239958036) (lf 1679437) (lf 1056893) (lf 8560181044298291658772)) (node (lf 1044936280432255140) (lf 119860996235458) (lf 3211591) (lf 909817292467552292)) (node (lf 1491124) (lf 16980353229) (lf 108861583835156) (lf 909834884653596740))) (node (node (lf 1187857) (lf 1459212463588810756) (lf 1648379043718479918) (lf 966772)) (node (lf 8191210140627843072142) (lf 15906480325) (lf 3482023) (lf 7231889371298733047830)) (node (lf 59927477723173) (lf 990910679573102740) (lf 3408225) (lf 945847189132427302)) (node (lf 12819292327) (lf 106390194915959185433296928) (lf 10067279894) (lf 8781560015069509140550)))) (node (node (node (node (lf 1613957) (lf 1044946172144058442) (lf 1613957) (lf 1613957)) (lf 12819325083) (lf 1062977070777794724) (lf 107763548586026)) (node (lf 100615582834823) (lf 8486430125394151096454) (lf 9445818464107209818288) (lf 8560199055398266290190)) (node (lf 1026919682631049348) (lf 122609439662223) (lf 3227941) (lf 945838393039405078)) (node (lf 97318524510375) (lf 14564368537) (lf 9150512888952648220702) (lf 8560199070791429079082))) (node (node (node (lf 13624270987) (lf 1062977063327989864) (lf 13624270987) (lf 13624270987)) (lf 4228341807) (lf 9150666052579048063176) (lf 13154304068)) (node (lf 50031738740763) (lf 1044953874766045382) (lf 139654889947322) (lf 675621315885056020)) (node (lf 26940786663461) (lf 16174948553) (lf 3359035) (lf 7231871364596804927524)) (node (lf 11879702701) (lf 14698504347) (lf 108861181181966) (lf 1071950177588068394))) (node (node (lf 1216014783430656015) (lf 1564849) (lf 62129722466349) (lf 130855977467986)) (node (lf 12684861589) (lf 114912724082885) (lf 2105593) (lf 8781596016378737475604)) (node (lf 163830319906859) (lf 64327403610181) (lf 3342663) (lf 90167873273892)) (node (lf 64325524299813) (lf 6376087631) (lf 129752305074196) (lf 8781596042767016542276))) (node (node (lf 14027202705) (lf 117111747289221) (lf 132507192058031) (lf 675618017215954958)) (node (lf 1319071) (lf 61028197556295) (lf 3293455) (lf 8781415873493153955862)) (node (lf 130303739125925) (lf 65426780905495) (lf 3244399) (lf 1062940779444273190)) (node (lf 3825655833) (lf 1810649) (lf 10335715354) (lf 945864781184254022))))) (node (node (node (node (node (lf 1106053) (lf 1062958371496099910) (lf 1106053) (lf 1106053)) (lf 16711622839) (lf 1925349) (lf 115459727441956)) (node (lf 99516339658901) (lf 8412670172895966150788) (lf 9372026984762097385646) (lf 747675611254013966)) (node (lf 24741763391493) (lf 131405666967755) (lf 3211543) (lf 8560172038198548529174)) (node (lf 12684992677) (lf 122609976631447) (lf 3482023) (lf 7748515309948968140842))) (node (node (node (lf 11208351879) (lf 1071967769908330570) (lf 11208351879) (lf 11208351879)) (lf 4094124077) (lf 16040911015) (lf 129753781469226)) (node (lf 819742003801809030) (lf 48933166964805) (lf 974931) (lf 945833994992893966)) (node (lf 161631833538599) (lf 8781650092016033906830) (lf 3227943) (lf 1062931983351250966)) (node (lf 105015105904783) (lf 12765570287955625000986) (lf 1319028) (lf 8560235099588448108586))) (node (node (lf 13758505093) (lf 12819325103) (lf 9150666052578913616040) (lf 130855172161606)) (node (lf 837756402579759242) (lf 181425459003467) (lf 16980484285) (lf 7748398204264028389396)) (node (lf 128104447402149) (lf 5839167571) (lf 3473729) (lf 7748398213060121411620)) (node (lf 11879686289) (lf 14832853205) (lf 9530408974) (lf 8560181070686570725444))) (node (node (lf 113810124955783) (lf 1630403) (lf 139104127590573) (lf 15570206824)) (node (lf 87421577519247) (lf 13758980293) (lf 3227907) (lf 693636813906198550)) (node (lf 1053944579064430763) (lf 121510330785989) (lf 3260747) (lf 8781532975879558823974)) (node (lf 12685058197) (lf 14967070879) (lf 93468555034646) (lf 8781713136357328388164)))) (node (node (node (node (lf 106661890015364) (lf 8560235117180634153034) (lf 106661890015364) (lf 106661890015364)) (lf 12416524441) (lf 128658297356482) (lf 107763280150566)) (node (lf 954848893111279748) (lf 179226167279687) (lf 111225898279994892218925104) (lf 765690009763528718)) (node (lf 1315079681447600132) (lf 122609439695047) (lf 3195163) (lf 882787998256103446)) (node (lf 8707709976289488486564) (lf 5973286937) (lf 3219847) (lf 882798993372381226))) (node (node (node (lf 13356032135) (lf 1044950570056351826) (lf 13356032135) (lf 13356032135)) (lf 12685107357) (lf 1621357445551554600) (lf 108864805060676)) (node (lf 963870386419851398) (lf 119310502125765) (lf 140754200232120) (lf 1062927585304739854)) (node (lf 127005875364007) (lf 14027448525) (lf 3162411) (lf 747682208457998362)) (node (lf 7010555477762724118670) (lf 14832853147) (lf 945849385739436065) (lf 945849388155682858))) (node (node (lf 774704907479498884) (lf 12819292319) (lf 15906726059) (lf 127556905664586)) (node (lf 981886983952621706) (lf 8634004080183119200394) (lf 17114718399) (lf 7748515297854340235284)) (node (lf 1044931881915957412) (lf 120410953392339) (lf 3293509) (lf 882795694703280164)) (node (lf 16174686353) (lf 14832804045) (lf 91269397528596) (lf 8560199085085080240196))) (node (node (lf 7600842271574581174410) (lf 46734412161093) (lf 9298226494919463764140) (lf 15838658668)) (node (lf 8191075032088930599054) (lf 14027432133) (lf 3326211) (lf 7305658333195195957270)) (node (lf 1417261) (lf 121510330671253) (lf 3359067) (lf 909818391979180070)) (node (lf 65424633159703) (lf 17114587343) (lf 115458787917846) (lf 107760059318340)))) (node (node (node (node (lf 4630814725) (lf 8707908148962381332554) (lf 4630814725) (lf 4630814725)) (lf 12685107355) (lf 15906676933) (lf 130853024677926)) (node (lf 1252047977422454807) (lf 127008023109831) (lf 132507057856721) (lf 882783600075374606)) (node (lf 1026919682631073957) (lf 122609439694991) (lf 3440925) (lf 8707773012386257649686)) (node (lf 61026049810447) (lf 14564384921) (lf 3539327) (lf 891806192492920874))) (node (node (node (lf 1663115) (lf 1062964968700084306) (lf 1663115) (lf 1663115)) (lf 16980091061) (lf 132506789388489) (lf 129755526299716)) (node (lf 972878685320454294) (lf 128107132035269) (lf 15772377275) (lf 6272568606372032331796)) (node (lf 1035927981128999046) (lf 14027432137) (lf 3309867) (lf 7748515301152875118618)) (node (lf 3288719401) (lf 14967070875) (lf 90169483231246) (lf 8781713122063677227050))) (node (node (lf 918828892453683332) (lf 96718788214909369626001440) (lf 1925291) (lf 13556957258)) (node (lf 10537361557) (lf 44535388921925) (lf 1056881) (lf 8560199058696801173524)) (node (lf 1400875) (lf 119861130453186) (lf 3227975) (lf 909817292601770020)) (node (lf 1523892) (lf 14832738461) (lf 111060607123476) (lf 909834884787814468))) (node (node (lf 1225023082331373585) (lf 1459212463857246212) (lf 1648386740299874350) (lf 7748299121773691174926)) (node (lf 270365) (lf 15906611405) (lf 3547567) (lf 7453250300183650320406)) (node (lf 11068532865974057410596) (lf 1761367) (lf 3514795) (lf 8781695105466144456742)) (node (lf 12819292311) (lf 1827037) (lf 10067296278) (lf 909835984165224518)))) (node (node (node (node (lf 11074183301) (lf 8781713139655863271498) (lf 11074183301) (lf 11074183301)) (lf 1564859) (lf 16040927463) (lf 108863060230186)) (node (lf 118207768879239) (lf 8486466154191170060422) (lf 9445818464106941382832) (lf 909805197839646734)) (node (lf 1368103) (lf 131405532684431) (lf 3309861) (lf 8781695096670051434518)) (node (lf 131403519221931) (lf 16711885001) (lf 9371873817837565493278) (lf 8707773023381373927466))) (node (node (node (lf 11476885643) (lf 1071984262448529512) (lf 11476885643) (lf 11476885643)) (lf 8523341883) (lf 9150666052579048063144) (lf 111063962566726)) (node (lf 1270046982769180699) (lf 1044953874766045380) (lf 138554170359994) (lf 6125057704176870785044)) (node (lf 31338833174565) (lf 14027399313) (lf 3473723) (lf 7748380198661611896868)) (node (lf 11879702697) (lf 8191345281055680184474) (lf 111060204470286) (lf 1071950177722286122))) (node (node (lf 1216014783430770703) (lf 1548465) (lf 1639378441600868428) (lf 14093811794)) (node (lf 14832345237) (lf 130306155323595) (lf 2105585) (lf 945837293393559572)) (node (lf 163831125213227) (lf 64327672045637) (lf 3424585) (lf 7231889380094826070054)) (node (lf 64324987297813) (lf 8523603999) (lf 130851816718356) (lf 945863681672626244))) (node (node (lf 936845490254913678) (lf 8412670172896167502018) (lf 9372026984762366017742) (lf 675618017350172686)) (node (lf 1319069) (lf 43435743043599) (lf 3490065) (lf 765694407810039830)) (node (lf 15906218155) (lf 119311441748167) (lf 3285391) (lf 1071947978699030566)) (node (lf 3825639465) (lf 1810641) (lf 10335731738) (lf 945864781318471750))))) (node (node (node (node (node (lf 1138821) (lf 1062958371630317638) (lf 1138821) (lf 1138821)) (lf 12416622761) (lf 1876163) (lf 130852890460196)) (node (lf 117110136316053) (lf 1630279) (lf 9372022478413690945710) (lf 747675611388231694)) (node (lf 1315079681447624741) (lf 114912858300559) (lf 3277079) (lf 8707745990788493377558)) (node (lf 130304812884133) (lf 118211661586583) (lf 3252619) (lf 8560172049193664806954))) (node (node (node (lf 13355835527) (lf 111058594201674) (lf 13355835527) (lf 13355835527)) (lf 4094009373) (lf 15503777959) (lf 130853293113386)) (node (lf 963857191877664902) (lf 57729259987013) (lf 8389566549) (lf 8781695092272004923406)) (node (lf 100617059377319) (lf 5436465225) (lf 3260711) (lf 1071939182471790614)) (node (lf 131404458746027) (lf 14832853203) (lf 2105460) (lf 8707809052178392956970))) (node (node (lf 11611119761) (lf 12819325087) (lf 16040960235) (lf 13288505414)) (node (lf 981871590655615114) (lf 181425459019851) (lf 1153060608667254972) (lf 8560054943508725055508)) (node (lf 128104984289447) (lf 6107603027) (lf 3178821) (lf 8781415881189735350308)) (node (lf 16174686381) (lf 14832853197) (lf 9530425358) (lf 891820486144081988))) (node (node (lf 6420178585566483398790) (lf 1663171) (lf 9298240007368016167084) (lf 15570223208)) (node (lf 122606218076311) (lf 14832738507) (lf 3260675) (lf 6272631657866327261206)) (node (lf 1053937981860438154) (lf 121510330785941) (lf 3293515) (lf 882796794349125670)) (node (lf 12148056213) (lf 14967038159) (lf 107762206408726) (lf 1062957271984472132)))) (node (node (node (node (lf 1089541) (lf 8707809069770579001418) (lf 1089541) (lf 1089541)) (lf 16711622825) (lf 15906709733) (lf 111061815083046)) (node (lf 954862087250813060) (lf 179226167328839) (lf 132507192107241) (lf 765690009897746446)) (node (lf 99517413531813) (lf 131405532717255) (lf 3244315) (lf 891795197376643094)) (node (lf 1433647) (lf 14564384981) (lf 3391869) (lf 8560181056392919564330))) (node (node (node (lf 1171595) (lf 1044950570190569554) (lf 1171595) (lf 1171595)) (lf 16980091067) (lf 132506789404873) (lf 111063828348996)) (node (lf 10330573028833030774804) (lf 128106595147973) (lf 17114833115) (lf 1071934784425279502)) (node (lf 819750800968704134) (lf 14027448521) (lf 3195179) (lf 7748398207562563272730)) (node (lf 8781505959783715651750) (lf 14967070931) (lf 945849388893880362) (lf 8781695107665167712298))) (node (node (lf 918820095555354756) (lf 17114325175) (lf 1958123) (lf 129755928952906)) (node (lf 1286173) (lf 8634058123378647646346) (lf 1153061708313116862) (lf 8560172037099036901396)) (node (lf 1044936279962468516) (lf 981902380739748034) (lf 3342661) (lf 891802893958037540)) (node (lf 12550856885) (lf 16980353237) (lf 93468420816916) (lf 8707773037675025088580))) (node (node (lf 7600842271574581174406) (lf 1459212463857270853) (lf 9298240007367613317292) (lf 15972860014)) (node (lf 8191210140627843104918) (lf 15906513101) (lf 3350935) (lf 747680009300525078)) (node (lf 33538124898341) (lf 990910679573217476) (lf 3318163) (lf 909818392113397798)) (node (lf 12416639143) (lf 14966972575) (lf 127553416003606) (lf 7748542346939895201862)))) (node (node (node (node (lf 1220741) (lf 8781695125257353756746) (lf 1220741) (lf 1220741)) (lf 1548475) (lf 15906676901) (lf 11141021734)) (node (lf 1252047979033116695) (lf 8486466157489772093634) (lf 132507057660081) (lf 882783600209592334)) (node (lf 1026915284316102788) (lf 131405532717199) (lf 3178789) (lf 909809595886157846)) (node (lf 34637770711055) (lf 14564368585) (lf 6420223629252828135454) (lf 891806192627138602))) (node (node (node (lf 10403045515) (lf 1071972167820623954) (lf 10403045515) (lf 10403045515)) (lf 12684992669) (lf 132506789388457) (lf 130855037943876)) (node (lf 972878685320454292) (lf 128107668906181) (lf 139654890078426) (lf 7453160227091591118868)) (node (lf 1035927981531652230) (lf 16174948557) (lf 3326251) (lf 945840591928442906)) (node (lf 3288702993) (lf 14698569931) (lf 93468018163726) (lf 1062942978333311018))) (node (node (lf 918828892453732484) (lf 1564861) (lf 15772246187) (lf 127557442535506)) (node (lf 121506572230805) (lf 51132458688581) (lf 2105599) (lf 8707773011286746021908)) (node (lf 32438747504683) (lf 1744981) (lf 3260743) (lf 945846089486581796)) (node (lf 1523894) (lf 16980353181) (lf 115458653700116) (lf 8560235113882099269700))) (node (node (lf 11879456911) (lf 117111747322053) (lf 140203907735783) (lf 666610817961197582)) (node (lf 270361) (lf 8707854109071898132676) (lf 3211535) (lf 7748398205363540017174)) (node (lf 130304007577771) (lf 65426781003847) (lf 3178857) (lf 1044926380934758438)) (node (lf 12282290327) (lf 1827033) (lf 91269800181786) (lf 8560235114981610897478)))) (node (node (node (node (lf 13221666949) (lf 1062960570519355466) (lf 13221666949) (lf 13221666949)) (lf 12550758555) (lf 15638257863) (lf 111062083518506)) (node (lf 100615985488007) (lf 8486466157489704943750) (lf 9445818463007429755056) (lf 8707809036785230168078)) (node (lf 1324087980348211239) (lf 8781650092566125297862) (lf 3326245) (lf 1044917584707518486)) (node (lf 97318524477583) (lf 14564270233) (lf 7600842277067709333544) (lf 8781559999676346351658))) (node (node (node (lf 13624369291) (lf 1071984262582747240) (lf 13624369291) (lf 13624369291)) (lf 4228309023) (lf 8855486620552901755048) (lf 115462009143366)) (node (lf 1270064574955225115) (lf 1663051) (lf 139653681987770) (lf 7231871355800711905300)) (node (lf 57727112241189) (lf 16174948497) (lf 3350935) (lf 747687705881919524)) (node (lf 11879702673) (lf 6241869853) (lf 115458251046926) (lf 93466408157226))) (node (node (lf 87420906365063) (lf 1515697) (lf 139104396091621) (lf 14093828178)) (node (lf 8117414157133615939732) (lf 14027432139) (lf 3162371) (lf 945837293527777300)) (node (lf 163831125229611) (lf 64327135043605) (lf 3162443) (lf 765703203903062054)) (node (lf 12416622757) (lf 14967070935) (lf 9933062164) (lf 945863681806843972))) (node (node (lf 1220629) (lf 7822338331541218279556) (lf 9372026984762366017710) (lf 738668411999256590)) (node (lf 1319065) (lf 61028197556239) (lf 3522833) (lf 765694407944257558)) (node (lf 11879686309) (lf 119311441748119) (lf 3309935) (lf 91267384901670)) (node (lf 12416639157) (lf 1777873) (lf 91270471270436) (lf 1044943972986585158))))) (node (node (node (node (node (lf 1597573) (lf 1071965570885075014) (lf 1597573) (lf 1597573)) (lf 12416622745) (lf 1925351) (lf 11006804004)) (node (lf 117110136348821) (lf 47834058006599) (lf 62129856946281) (lf 7231889366900686536718)) (node (lf 1315075283132653572) (lf 131405666967751) (lf 3326231) (lf 8781532967083465801750)) (node (lf 15906218149) (lf 999917878962176150) (lf 3449251) (lf 8781532978078582079530))) (node (node (node (lf 11208417415) (lf 8707908153360427843666) (lf 11208417415) (lf 11208417415)) (lf 12685107381) (lf 1071984270166769830) (lf 11409457194)) (node (lf 963870386419859607) (lf 12101532535098593321030) (lf 69827109511223) (lf 1044913186795225102)) (node (lf 100616656707719) (lf 5436448785) (lf 3309863) (lf 1071939182606008342)) (node (lf 131404458746023) (lf 121510733439131) (lf 1319030) (lf 8781596028473365381162))) (node (node (lf 13758603397) (lf 17114325179) (lf 1941739) (lf 13288521798)) (node (lf 981886983952629915) (lf 120410416455883) (lf 14093889002893308837950) (lf 765693308298412052)) (node (lf 128104984289445) (lf 6107619411) (lf 3195205) (lf 765702104391434276)) (node (lf 11879653521) (lf 16980353243) (lf 82473304375316) (lf 891820486278299716))) (node (node (lf 7600770206283894702214) (lf 1728707) (lf 8855504637150434525356) (lf 130857722298476)) (node (lf 122606218076303) (lf 15906480331) (lf 3293443) (lf 738672810045767702)) (node (lf 1053944578930204810) (lf 117112149942421) (lf 3342667) (lf 891803993469665318)) (node (lf 846777897163456660) (lf 17114587351) (lf 108861718052886) (lf 1071964471239229508)))) (node (node (node (node (lf 2483200005) (lf 8781596046065551425610) (lf 2483200005) (lf 2483200005)) (lf 1531963) (lf 15638241477) (lf 115459861659686)) (node (lf 954862087519248516) (lf 118211393167559) (lf 132507192107217) (lf 7748515294555805351950)) (node (lf 125906229502117) (lf 113813078204559) (lf 3277083) (lf 891795197510860822)) (node (lf 25841409253391) (lf 14564384969) (lf 3416479) (lf 8707755008982864412714))) (node (node (node (lf 1269899) (lf 8781713144053909782610) (lf 1269899) (lf 1269899)) (lf 12685058221) (lf 132506789404841) (lf 115461874925636)) (node (lf 101715094462613) (lf 128107132035271) (lf 16980336827) (lf 1071934784559497230)) (node (lf 1035927981531660455) (lf 16174948559) (lf 3244331) (lf 765696606833295386)) (node (lf 8781442908838841073806) (lf 122610245066907) (lf 93466273333281) (lf 1044928579823796266))) (node (node (lf 918828891648376964) (lf 12819226783) (lf 16040943819) (lf 130855440597066)) (node (lf 10478164998020239958042) (lf 8634058124478159274122) (lf 1056895) (lf 882786898610257940)) (node (lf 1044936280432255142) (lf 117661972979906) (lf 3162439) (lf 891802894092255268)) (node (lf 12483739828) (lf 14832803997) (lf 107762072190996) (lf 8781560013969997512772))) (node (node (lf 7600842271574514024582) (lf 1459208065542299652) (lf 1957999) (lf 15972876398)) (node (lf 8191210140627843104910) (lf 14832738501) (lf 3416479) (lf 747680009434742806)) (node (lf 59926403964965) (lf 990910679573217428) (lf 3375457) (lf 945847188998209574)) (node (lf 12416639127) (lf 17114587295) (lf 129752439291926) (lf 8560199086184591867974)))) (node (node (node (node (lf 1351813) (lf 1044946172009840714) (lf 1351813) (lf 1351813)) (lf 12819325099) (lf 15369543845) (lf 11141038118)) (node (lf 100615985504407) (lf 7896134315035445444742) (lf 132506789224625) (lf 7748542316153569624078)) (node (lf 1026919682362613892) (lf 131406606491847) (lf 3195173) (lf 909809596020375574)) (node (lf 61026049777679) (lf 16711885013) (lf 7896134291938117009438) (lf 7748542331546732412970))) (node (node (node (lf 11476787339) (lf 1062977063193772136) (lf 11476787339) (lf 11476787339)) (lf 16980091037) (lf 132506789159081) (lf 13154287684)) (node (lf 1269787) (lf 972891882211819716) (lf 139654890078394) (lf 675621315750838292)) (node (lf 1384489) (lf 14027432081) (lf 3506477) (lf 945840592062660634)) (node (lf 7583703057) (lf 14698569883) (lf 107761669537806) (lf 1062942978467528746))) (node (node (lf 1215997190170869775) (lf 1564857) (lf 1941613) (lf 129756465823826)) (node (lf 14832345243) (lf 59928551710789) (lf 2105597) (lf 8560235087493820203028)) (node (lf 1342104577880981547) (lf 46734814781461) (lf 3293511) (lf 945846089620799524)) (node (lf 1482805) (lf 6376087639) (lf 127553281785876) (lf 8707809066472044118084))) (node (node (lf 14026940559) (lf 125908377247941) (lf 132507192058063) (lf 7231799294908138962958)) (node (lf 270353) (lf 1695823) (lf 3244303) (lf 8560054944608236683286)) (node (lf 11611234469) (lf 47834326425623) (lf 3178861) (lf 8781713119864653971494)) (node (lf 855785096552431766) (lf 1827025) (lf 115459056353306) (lf 8707809067571555745862)))) (node (node (node (node (lf 13221798021) (lf 1062960570653573194) (lf 13221798021) (lf 13221798021)) (lf 1532075) (lf 15638257831) (lf 115460130095146)) (node (lf 118209782210711) (lf 1646665) (lf 974965) (lf 8781596013080202592270)) (node (lf 161631296618535) (lf 8191291231262545068174) (lf 3162407) (lf 1044917584841736214)) (node (lf 131403519221927) (lf 1794139) (lf 14093533217) (lf 909820591002435626))) (node (node (node (lf 13624500363) (lf 127551268618344) (lf 13624500363) (lf 13624500363)) (lf 8523341855) (lf 9150634525732254580904) (lf 127556637229126)) (node (lf 1270064576834273307) (lf 50033081294923) (lf 14020102025498824769596) (lf 747678909923115028)) (node (lf 97318121824421) (lf 1728595) (lf 3375425) (lf 747687706016137252)) (node (lf 16174686383) (lf 8389369941) (lf 127552879132686) (lf 7453376426261984362564))) (node (node (lf 113809185431687) (lf 9445588753034933305504) (lf 139104396091597) (lf 129757942218856)) (node (lf 1302559) (lf 121509793849541) (lf 3195139) (lf 8781695095570539806740)) (node (lf 102816082649227) (lf 119311307530437) (lf 3195211) (lf 765703204037279782)) (node (lf 12416622741) (lf 14967070927) (lf 9933078548) (lf 8781695121958818873412))) (node (node (lf 10182981059645284720644) (lf 8412634141899923931268) (lf 8855513644349823500462) (lf 738668412133474318)) (node (lf 1319057) (lf 61028197523471) (lf 3277077) (lf 7453367393773962166294)) (node (lf 130304007577765) (lf 119311441649815) (lf 3342703) (lf 7305793452179133595690)) (node (lf 12416639145) (lf 9445732885817342951584) (lf 93469494558756) (lf 1044943973120802886))))))
set_option maxRecDepth 524288 in
private def p16150 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a3a49ec075009515d6110857492770cbc1a9442b890e10aa49cc41f033e05160a28130926f13e4299493583d6048a499c2a9053124c620e82ad053124be0c9815892531074494492d873e0b12495c18f0245212e425815892530ab414d4927872212aa492c52b02b1248e130840f08152486009860a923f1514000491d831e05621e8c23307a121a617d88690581246e10a81d292330cdc03d4917899211ea480c423033e04fc09842ef85de0a0a47fc24b01e12316462829890c70b5c1ab886291f7138c000852f0a2a23e60ad810b0a7b083c29e48eb835204c246fc18d02b123760fa81d491a300bc00c82610015231617b82c08b1308840e9458785820a7c168827e8af7137c428828a8aeb00bc06980c88a7b075c0e94097812e031a268c2fb0519133e10288c4819f03cc06744c7899e131a039c0f700e512fe26884be89d714f427545078a7a141a280c53d0a01156e2c3855a8a1f15ec28744ff8af613fa26ec5890ae9000626e800089d713ac00044df89be000243fc26110fd22961ef88dc89ab1354480454b84c223ea29fc26111f113ce269854a89b7098427944d9805223aa26bc26111bd126e00b88a481f70984468407b81fe01ea06ec0fb01b909fe130827e8597099416540f181f203c2076c0f901d9126626d849a86a7136c24c427d84c209f2141c26105050d3e133834e869b099c1a6427b84c209ea14dc26305350a5e13182968533098c14c435184ce0d42167c26706a50b2613282c881fb099416740b581fa02d2058c0fd01610b3613282cc898b135c26244cd89aa1332255c4d9095503ae07c80ea81df03e4077417b806205ea29cc0ff11fd094e12982110a7214fa478c0e300cd0c8e210831b004a0a72190c0e311e106c619183f7064106be0d782590361245600e800a909f009c427417b889605ec0b344e589ca0002489c13d020916362c682889223004c138490f83d207422b6c8ad024513e62b684f8921b0de4146490b851a21442964909843e059a2c2c5530af316142bc44e78002139c293458b851a154600085510b16137a483c2f70589225e44b8122920b005c08a49038812100400c827e90e721cc0ad487981c213de02d800110f213da480c3e1099923fe19e81cb00f5237619588dc91fb0ccc1e283fe91f7104c13f48f988260a0a44dc001113602ea47bc0210b0123d60fa81d089fb0ab427e489d802a1602427c1f5015515ce019800a89f715cc27d454384c6213a245c5430915163e210847a81eb0d2c1c340ad81ea02b22c0c02f001513f6207843887e30fc4067446d807211b2279c01d050513c627984fc88db008c005446989e21602221c46d080611a2220c443080211022c6c2710a8a153a03ec07d06e1152e0db8329091514462c7858c8a13004c139854d0a3a042a277c89d024103462b6854a815b02b428484ef0a220342241c1e703a112062418407090123ce11081d491e300d406548ef8442030a476c421053923ae1c2829c91d300d4005429d84c60a72473c0fb0456090412f43bb869e0eea472c20704020742471c417022d23860c7811f109216a2163c261065a0f7c46f88d707fe0b1c1ca8282893b136c24e48df87860f1414148dd858e0c7a2a0c54104a5225624384708a6b14d444a828891b7063c08f48d7865a235c1ff428184c20a0246cc24b048a075246bc2ab063d15c6017804a87e30fc4288858f0ae1235610281ff03a1234e1fa831e8a17142c281c58b0a0514362c2850c91a3103c14048cf843623360f881d49197111c23348c988a6102a463c40d0815231611781c104bd230e20a841705e92306223840a917f113445743d189ae0f4426248bd843e075245dc2d105851d463a9849f0ea122e61cc88b6816703f41ce80b2916f03f405940e981f2091407444f589ea162c2af48b580b622ce45585529163211c2af48af8842102a456c05b0a4622ae2c284f6915307f40fb459188a622a229cc5910a7115be133856e9153087c0b448a1889a102a14ac2630529160e0f488a08913134c244854384a616042c18542914f061c08c456f86ce0d422b5c3f10ad616442b748a5806205dc02545778b1215da439c8730585228e0c7885f0a5a0562450c20f03a9149629285058af614122abc56d0aad21ee43d82c4913f22640ae44e389c600022d4c18f02b916962d285a8913b145428f489b90f2143243fc02d10fd13b62768534913314cc274c00109cf13a4273486790ce0a22294c4ed0a51225e294828d112b13b42ac48938b1613d2448c385005202aa2b0c5850ac1223e009810a8a3b13b428e488d84ca00641718282911705bc444c10b0a57145429548578002215c0854887855a10e2442c19102b1220e0cb812291030a94144487f8032002a28ac5890a2921f6161887b8002158443cc58509c521de0168068820f004c0834521805a148243ac565058921ce29985658ada1592290c025001513862708521023921c6270852110df21840ea486d85f221ae1628869851a219e428855e90cb0b0c139855d0a8b16242a24863802209ca430c1e90245217e2708521023d169624f85a490bb0084005485b8212216600088578a2a162426e4855805a002a429c2d704e521462c585508a5f1614297484f870a0d4a426c8431097048c424c52d108f162c290484585f20a32421c19102b9) (q (ReplayFast.packedGroup 6 0xe22172c053066e012a16ec2dd05c9287e2008a1e94b308ac06e4a1f86f6281c1a749d781fa287c4eb4a5787e60fd41b84a5587f60ff41b8445d8806100423d845d096929461f180ea86cb0d3c52882ce81b700541b280db011d294e183848f140129461e18370949f063409741898312060412f4a4d94920db2511c30d01fa288c165417b843e05ea525c02905620dfc14d4a4987860f2c1664a47854a0a2a522c03306060b7416549d5843e074a4e4c3b513aa272407e4a2987860ffa43ec3a110f9087610e81d285cb0b941ff49f793ca03f2059c8b7016622e61c98294909b022445c808e8917064442640f781ee122a1e0c02513ed03ce1e080f292bf10744af4a25806628a2500c4211401271600a89c4929700744a54a13883629124dbc32b136d112e1708a1282f3112c0bc414d889228920a5c14d04ba052a50ac2b5142926c600a89b0939711144e540f587ba03d24eac45113a927be20889ee93bf10444ef49538842254a51cc415147103e601c80f893d710944f5406d882a01b2482c425120911561c8895482d311540b44989882e2622522c48d0875290e15289b2936f0fec1fe832d136d290617f8197112d28fe0cb888308e628f62bc8522947706e40d54a39802e061c08a4a378376092409281aa8a6f101c20082d904fe0cb416544fb89f614da245c1b70652122a51ac18d02c505e60bc8162946700cc1664a318836248a517c445091a106c23e4975888a25d2516c44900660b9c16644fb89f601ca515c451081528a6171801913520b3450182c704fd0f261e480dc846b0f2411a42138426074a513c19308e127a622a89e8944b0b841664a2391da27944b744f585fa065c27a4a2185360cb414e48899112056a4d5c9ab02b9287e166832b01f9287617e887a85df00641774a1b83a628660fe81d4942f114411649d985560a024e4c32b13920b3c4ec8350942b0d7c07d4a1393160f7c16640ff883a0ab4207843c81f303fc07c8025061e019a508c215096d229e10281fd026501b600b88a680d701ac004806c941f074411381d492eb10344ba4a0d85f6162a440c2ff1101282e1318265065a0c7a074ca0d03aa03a412280ef0706282a506c24b013e03bc505c3e3059d28261718902940f0e541c6829a830b06140bf825e830705f40c1825e940b09341f384cc940700e418782ca9403113423f48eb8046108c47549ed889e0c541654203883e050c2088209040627b408b49ff88aa0924120816893fb11ec24281bf093927961ee89e493f7108423f49f98232081408a49f7804227d61678351071a0e224eec02b13b9126619c849893e7008c21181a9026927c61e583fe93df050c20f811513db000c09949eb80560a724f4c03f0595279e1da82ce93cb0e3c47e49e385fa0b1204fc24b013e0fa407849e185fa13d616284f500b5059e22a816684530704114825e86bb0d7413849df8286107c21f428f851e0c7a4eec425053111ae203840108d6119419a849893b70fa40754507812a0a34283855893b30e344ebc3e507fd27561da82cc93a70b5c1604235846a037207ac38d01e9262e170898a93a30e3c1ce80a8939f005404449cd876a0d424e5c41b091a11fa4e4c3c507960d424e3c053009a070c03d49c587f2036c1b2808f0116081c45b4971891a119a463c447118d16962d28970929716944a5495f8b4a257a4aec5a512b9250e2d2894291fb169447e42c78b4a0b1a267c5a5099d239e2d288e691af169446b43ff8b4a0ffa12fc5a504bd270e16882f70595270617b8288937f007c08a486785f2219a478c03511e126f60b788fa93770374028448383ee120a4dcc1f703a926de1b7827c83b7003c0ed49b5804a21fa4d9c01304dd26c601780d300a526be16880508a17142c04a49ad8a2a223a4d5c93700b5059e01f816682d300fc0b449a980660b8c16549a785f6219e43382c0920b00ac14d43f182ee2412112c01d04fd03ce079822507e1269609e811e933b0bc44ce41db83b604224d1c267131926860f481d703a1267e222840a933b00642a5499b81c2016a4ccc13d0241265e0cb811e932b1054460487590ea14ca4c9c02310fd2646297815c931f112401982e70595263620a840a931711241654989803e09fa4c3c395071a0a524c2c3b706a115462a88288909b074c0e8820f03d221324c1c2f9058126061c980b492ff0b5c139897d85860d541cf835092f722640ad497983ca074a4bbc355069d25d620d840a92e70edc167458184ce160205ec4e50a1e02f24b8c22f0372097a4b7c4210531255e25e84b7078e255a4b6c353087525ae19a849c92d3078448d456b838a0d4a1d1c56b0745259e2b082c292cb08140a74963802e215222cc2c108b211c24b0c4010531257e1c284d905360cb44af4435886a11fa4afc29b059e0ac44a140558c0200442e4405180aa0014028495d86a20d3c1bd894292b70c1c4994959897612dc12684d4845b12f425a822d0989255e11984c492ab080c2554953860e0abc14c494586a20d3c13e83ad1289161e17d8587051122ee1cf88ba92a302e402d494f881e0ab413f491f923e09ca4a6c36506a1252e1b3834f06a209f41bd82a91285231614f88c492930e7c1b982ce928f08342554945871e0e224a1c3a5075a0ffa35ec00f0d79250625d84c504aa133249fc761031e) (ReplayFast.packedGroup 6 0x2a605480ee859b0ea41664b118026214a584c01d06ce0a0a04fc3b711e6027c2c449eb884a27ac51083df07fd22b649a80e111590e6605280ab07322c22536c02914d90fa61f183e9059d1496091852501292c3e1958b0d856609fa563c267118d28a634484a30d19168e22880f885070a0c1a74007800e102a141c5a30505288e2d18a228337168c0cd475b8b461d6a1b5c5a306d503ae2d180ea93af168c4eb45918b4616424f8c5a313e1238e2d188e291fb168c47e43198b460c62185c5a3061527262d189c885bb168c16e4a258b462b1a3d5c5a30f5506262d1818893cb168c51241838b46060a0c2c5a30309257e2d189e48453168c11445a58b4616924a5c5a3129525762d1895e9287168c4ae48d78b46250a163c5a3058d133e2d184ce8e93168c46b43ff8b460ffa12fc5a304bd1d1e3a3849f0e9125862d18401053a0f7c510834f143e28a22d7c2d90b5e001416542798b4609e42d782cb01fa09d44f882948b5f0aa416c82cb04fe00244b04279800a09e4165417f82fe07242d74b0b814a2c2610080b4960f0bec16249bf882e26fa4cfc413133d241e2718561120d0b0617d82c0960b10744914b0385fa0b02552c2d1123d21c6552819109be083c4384b01800a022a57fc20f113d06ae4ee81aa95fb107c46349ed807227b257dc16b12f522be22288ae817b038405e4af983d2083c5734af78abe159c4238af589da160e49585830b512bce00884ea95cf2b9c2d44af1802604220afc45302be06844ac4aef85c2152a576c2ad01f52bae0a1841f025d2ba620d88a0923b2474573c849125522fe13188be90e7083c439498d888a2632572c41d118d21d643a81588b4f14bc568815a8b47168c24f85a695c70bfc1464ae186ae247a1b5c36906d60ffa56fc1c1029d2b760ee81d0825304a40e848e3803e238c114811895b70e6c4aa4389859e0d441c683e50711131626283a5079a0d4256cc38906c9049e001812702212b5e1cb834e826704cc0dd813495ab111c4ac4a018056067c09881c91401135626684d507ce0b3a1c9c39307320d3a075c38d079a0ffa054c24b015203aa0dec1bd09012b4e12e81f694bb09040fb45af882e04521eac3d509890586018817702c116ae2d584a10b5d027e0e682cf06a2021c06380c9006a027a04cc0990015047e0c8811e8b2307f44848a5d0b212b4610781d2959f1074205419b834a066a566c02701452b2e530835091c7007c47149d79492275a29dc1ed004e2b2c0e8446988d214ea454c1d51152074a565c1ef040e028a548c0c304960752032c065152201a2096c02302590f3e1e780dc951b009c0fa812c9457020c06e491781da01aa198c421062e245a04bc8f30442025a02fc04d0662017c4e3448d881a12324ebc38d13ad27c61e1838d07ba0ffa141c281050627941a8475b850209fc1c689f089a71e1c0cb875a80c7018c06540f789a603da4afc02912bd284e1328a2a85cb009417249c988a22722464c2671191242622989088897103450944498892112a534c03d14d1292e01e8a8c948b107452548b9889e29121cec39d117123f615888fc9593034c061452184c61482563c0330f552b160d084230261066e0cd825e95370a7c54d4ac3861a23b244ac3390ad503e601c830f004a03e2236c26508d9123624684388b0b22542c2828894d311445344a8d88a22a3252fc1d714bd2b060f5892a957f12843d74abd887e07241a94abb83d22aa242fc85f09bd2ae61d082c4956f0cec15d4ab5891a10f2128c25109992ace27388829563139c4954aaf899a12d2556c4a10f3d2aae0c8855a9553038455484e481f30a6407c829c8183038406084e48eb3128c25087589553141404a49f788a203f207cc0f9061e27dc5014aa7855e0d4a511c8a70b49091e12384cc8617114418547ab889e288a3d4c771093e1dba36ec7ab093e1ea236dc6dd093e1b6a552c89910852a8e1d082d710c92a8609e899680b7065c02d4a9f893e19722adc16f02b1144e2ad8512953b064c43c48c585ae231254dc2d113652a660c9815c932f139c4cb431986320c241ff48c581a2159446289b294d30ee41664675894219d2185c30b07620ea453440c18a1e0302185c0fd06160b32367c4a10d9d20ce24f8832952f0bec43d4a3d848a03b2435c2fb10d5121e2438a3c952b0dcc26847e589421f92540ca81081e104c41b4817902e103440e4a938ace260a547c0e1151d20c63aa841510612a461f680ec916b22d41444a8f86f2025235dc01300221aea546c3b901f922260b7888895170a942ac854d0512270c5214a8982de2a1e274853312392a1617f858a950705bc48e4a818fca10343f04a7f880610044fe4435880610040d4843511d50546098813503fe05424e0c851138129f628d810a94f7128432247f389421fca53cc4a10bb929de25085f094eb12842fc4a738942194251ec471147a2692538c00f0b9d093e12780ec92cf259c2a44a6f8d26128434743d38096013c1e980dc94db0e1414d4a6b81a6022a534c03305ba0ffc18082ca85cb000c172430b86160b7248cc04b1232014a533c16f10ad22de1038393116d299606680be8b7f0a942df4a63833e04ba172c231045e0b9412d8231045e01ec0254a61871a0dc252fc137021128660f3821f1431297612485a494b71564145433787fa))) (q (q (ReplayFast.packedGroup 6 0xc34046839d0615169e15883fe8a1304fc0a0825e88bf0a944e1427384e614242a481d70b4d0f4622f83d096fb100c4ab4b7b8806086c0ea81d3049a255a5bcc9d711911f6e24f84a30fb52dde384849f0e1528f61f48a3c838b071423e4b7595522524060482190420442082c16f020924960b78925021505f600d817c92df00ac4b74b7383a6075445481fd04aa079a508c4c314212dc62018a69096926464c8851895df0a7c1f74571827a004c2b88aef148f15645234b6f82de2664424815a96db075425d84b9089a28125b5c25504b6085451584b9089a1352534c4c50466246a023c005044229a41dc80470191084e0f1821292170bfc4858a9896d3038459b4b6786e60e7c4354b6589d6159c16289490b152d8e0098b618002137c28a8847134326840844b5f831e13a42938aff824607a457f81d48ae314a428e8570934326840904b5d8cc610343344b5b804e07d40ff4133804604ca5acc4e309d61584590c54d12fd25c600c82eb04f907fe20085ae824b07fc092493784b224da222c445081a25c2564c2e713d92af60178ac890bf063c42f4aaf82c6133c0e94a91880608b2524c91b03a207b412f4a2b83aa12ec0e9823303fa097a503ca49072a280618983fe93d70aac1bd829a8bf70b8c4f6431186220ffa2fcc5f9093e17ea49bc1c700c90f562ad8937133508de11b83d48d8f1b1c24f86c88fd712843f548b789421f423f0c4a109461faa343c4a10fc11a0655e843889a7134c343868089a7134c0c781930ec50a3e45b808e82930f941474125837604940a4496f8786281c4b742298452074a410c1ff1041017e004805e92df00ac4f5495b84322a42471c41711c524a62118a008397105c0e542ad802a0ab248ac40f125105fe00f817e8ae710844ad4331889a0cc2246c41b09190b9600482e487df0c6c4b74253872a2c82128c3ef04a1072e4ce82f1030e28e40e588ca828f097c0c18147137d08e6130891483f7074404280a283b3126455741b384ca15ca0acc01302de146c29981070216056c0ac81fb0366076411c8252849f107412740dd84b60372343c6870d2108c61188a2a8d0f064434345c58b86127c2e24b1780262a1a3b9c18f03261dca4c5c8d7059d25de1d983fe848f0f9c12343e189760f8425b4243848616924a8c70f0e2e0bec33d46018c0218c409e860a91f30ebc1ff44ed8ace13b42ae851502de23e22c8c8bd0b22275245bc8b7069d22b6275857b0a9a25da39cc19711591bbe22883b505911bb617e895113c5112620982e11316112426d46bd807200943d544db89b60894196836a83371bb424f86ee82cb066c0b246bb8d761af439c496f804a25ba577c54d0a3a151c42385718242268457843978056109409842ad81a615c2106c41d055a103c21c83970419093e1568aee80cf019c12780688b93175c58b85c8899b11d42664b57827a18825aac61312bf04f4330475b92be0f7400c82eb0eb52d0e01381f50b5d2c7e2a4856113050c26184802505520a5a16cc2d907fd2c765a1897893e304f427743e3800600141ef83e300dd0a7616489f1053916be58f81d0826b0c042d74133826604d44538b1c96a7103c5844b5183c6246a4e7c0d3139d2d3e01c89c8969b0e14014839987320d3a5a5c2cf06a22d261c08b4786c60ffa5a2c01d082e2d0e0f282298452074211ac04d046a013a5a0c4d509692cfe196833b00cd2cf630f8b0f8942189a523c2a512ee291a577c40f05360a64587840f15dd2cee1c7834e9673008443f4b15862e2c5257cc2311235239e0e98af903a1036606c884c8457004459c800d02fb2b740f289db03a6074442682410456239c410817d02212ce600986078c12127c30349db83ca23d2125c9db059d030e120824b018518a6313849f0c51161617f8584802300442ef8011093e177249ec02d12792cde0f58524966b097c0c1814702292cce24f85de9663099c574482183ee04fc12f469b8942208234bc69b09421a5a54ec2ff15391cd624f8734965f12843c94add83da2b72469c3fd11a5161e2ab856509d200342c34b2d859e2cae1a7829d14420f7c1e18a0707fd0c2e019830a87370e6c2554aa7883a10fc553843a95df0f943ad4acf84c62b3a4ffc033139108a61208119022e07fc114496b8c72127c31b435d80220d7223dc40308020b2c07e896b096211ea0b3c21f03a6059c0ea4929925224c415683e5165514d649782ff0a6905a6516898f07be0b9c00c8aef082626dc29f839509ae0ffa0b3c1fd02d2059c4ff85a492b307344ac4b2b803a09fc140832b06d513be2778108807f00fc4e440f1818a03c4064497786e625dc13849a785ae269a594c13d15e1270e2ab80d10512270c1374b2780ee01324ebc38513ad25864b082ce916f22dc04549d7859e00a44b0421d859e275c1a8403b807623cc2c8821c964b07240ff825e859b11441664aed867601ea443c09d11fd126610d84bd049a075221bc0090006014a15ac36306a108362078aed110e03fc001820d124e24a20e5c1c9086e12620dec1cb037903ee15a80fa96470084122c01510a903c612280f096430f2c19983fe963f04d409988a703aa2c76113824304bd05364c58413029a0b1c5774b1b86be0ffa55ac41b081a2ad258cc32d07fd2c5e09e85ca962b0c1c1ff4b138026003c3c583670d91) (ReplayFast.packedGroup 6 0x94187852100861adc033818d06fe0a5c14f89d103d20474293851f01a213744d9842b0fad0c06550868906b21a72170c41d105a127c415421d876a0b3c1a8838d08a2087400282e107520b6201fc45104ca102c4ff8301007e113c206840f08c2075c24544618c5e195c0098a66820f27344f383b508a20e040834301807e27fc31e8301089f059c30f43018b4616f418081d711cd0c060c8811b0caa113c4d2832b0a3e195c28a814d165218ba16fca1313ce0e041da89cd08a2076453480eb08c20c04377403f807e27fc1eb80490cba01242d1869f1426103c20687d9105e05bc58b4107845a0f3425d82df096900fe01f858b0092168c4ff81070cbb059c3d341078d3e04f40c789a50a4e147c291803309f21454297855b105e0b9c4c7814d106a0bdc3ec81db00b2041c36c807102d60054027458b93fe0f5e3fd849f0ff10b2613b8363059100fe01f89ff0fe900fe08d80490b4620a4352828b0e36279c070803f06e61eb441e8773166d0e8e0eb890f133103ce00982f90aa221ec1d188570b16139415182a107ae09ac079865c861b0c344ea4845801e1cba3a1c34f0e860d42420c4ab12aa08240e847ab86ea28323b0c367069e15bc3a1c3730e830e7c43647378ae62d244a146db8db61cc20a2c023033a051239ac16b11bd1cce58f8a428e5f0be45b244cf908a252416240d9802a078c06c4199874a25320afc4470b22087c4ea88bd119e0024453815f0262133c0b1415f8332057c261825e8e5b01dc0334151926e0542395c45314d227544ac88bc855f0ffc15782988e330a942c6c2890b1a154c1aa8561125a0d4227ecaf705890d660b7835887b30bac13f434792921342127c025049d0a36009835709d6247c1a3855905190eee107886e874713ac549435b841e2dba1acc191110a14b442389a486870d0c2bd4325802a14820acc2d702b203442b28b111366274c161835906b60c941ec83a2841b252c13083850776136207fc0ff09fa08344a3470184c2267a29ec0310b2109ee13d894289cf098420988c0823f139c08f44ed82d6118e55a8a9b08890afe0b5888e834b232410f845316f206944548ad50492118c0b1427382de0b5c0098272853714f40ae41a58b22002410f88c908a60a2c50f88a9034a126452988d6851b0afc146427389da25f41394299804a0a6414d46f59192087c5bd88a88db7127c397444b956a2b6c225454f968a25e21a2c01b1639090e575824313dd00de01b859085331b3c14c428b870a00a4595854284db0d141458343068e259c13643458a9e154c2a2856104da0d1416146cf86f60c62125ca51049502a605480a48d871b0c00787428d7b1f84317460f83fe102a301c7430dca150c3a043df830e1112100c38500520f7a058c0b5016208044484317862e23b2227c60f0623195409e8602846b006411a4303806608d2164c44f05920c0c188460d8032014a182c3051401169e1ca8b3a829b0064019814c87e32d244c543df961602aa1e2c5bb0c1a063c30e434d882e0fc2199c6bd066609d415588f906990eee2d38367078a0f7c1dd46cb804223c235ec3c507960d321d7c2cf069e0ebc58d439187fe0e4456b46b991b203b235bc02510ed197627f80808b4f0d9c1a6458f871a2d1a294c2a91311136e17589888923096c0e089ba85df0d8c177432b82de228a183c03112110a061838b7b035607540e988a9125207f4015825f0ae6254c4b4841883570c1c210844d0962087c2c78485067212441f781aa84f70aa4140827b00060caa23fc209124d0cae1958932845b08b41238940811f299404742d985b20d8c3778b1904fd0b7e024824685b30b7c16c444381d612ea1eec41d158d05a61708413131e136c0b443a987ba0f94164439d853e26721c7c363074a0d421c1c3ff11ae0e0c167430d943222f4172c23312b10a762b38b2084f310941a7896f059d094e20e8a210b4e0a6a09ac52915e90126186844f144a002416589c9026a0124129865d05a20b8c31c801115c1094e2518a250012272424f865a826b289400489c9009204d20d9c6cf0d95059635b849f0d7104d653c86da816707ac554408b89462102024c30d0842113c35e8265026a01244f482cb059200241d883a905322b0c1c783ff06720aa4157847f0b1e132c256840b0116110c0f284188117288c51d4049861a263c09a81df061a108409a827901661eac0d98253011601241728033089e0e740b287ab03660dcc1868a4b026a108413c80b304a6022c06686bd006627dc01589ff05c60a7430c87e10e021a3c3ee87330ec224fc5b4429d93fe0e7c37a872b053a1cb43518737017a1c62396c72d0d43127c350472d8bd602f439a429d83ca0a72395c72b0026128c0f286088e571cac25181d70e46079453386e88e57128c26f84e9108e14cc25086b1017a160c39546f594520e7c0f2874700262c3c37a80bd0e590e76186842104f21eac0d9803313ee0c2c1fa802b1172113c14a88fd13fa132c25889b8853b004c30140b3840e02ca13cc0291449094e210830d130e113c12941358f560c34210844f073a261c09a82538012272413c8a4c826b10843d5839d061a113c14c8253026a09d414e425388421eac1ce830d130e2b0c22782530dde0b241e1836c84a7108414c898704a60f2c1c0836c8f57001400187aa873b)) (q (ReplayFast.packedGroup 6 0x193c4ba864c816700cc22480b3053a0f142fb85fb0236113c31f8421051617b433e81a5917a069437a467d89be211c3108ac10cc90a765a9867d02360a741ee841d12ba1bd4274811f0d0f186433fcb590c4519f6271852f023618ec1ee841d12ba193454186f50c39125e2e8837f0b8d02ce24b844909ee02ca33bc57f089e1882059c0b3089202dc074844f0c7e2d342f6811b0cca07ac5ba820f16e517ee22786608bef0bf4559899705c207a445e8b56892f00cc05983c5889e192a1bfc0e9169902ce059844909ee00cc19ac653061b127c328427b95061e72059c449006602cc1e2830d06fe03fe20e83dd160a103c226827b06be03fc1f88497066a24ec4a7800312610dfe22483dd06fe17063358b590c710dfe271852f09be211c20e844907ba046c2e08b310bee1bd41bf8ac10c310dfe1bf86f08bef10a45ac85ee8b8310741ee811b0dea17022f7c49f16b91706271852f029a17bc5ac8a830de1053626f884703d60532186c30d08910f16224895d061b0f142078b3109d20c3408f861a878b00cc22480b3053b14f414e40b38c7610744ae8653023617a405984df06e6211c5968935001216441e2458392ba17a22bfc8bd03d227540eb821f08a6137c42b884702d628d4091453786ce15bc5b3834e858b0b1408f839f0aae2a5416744f785f62d921dcc3b90f4113b63f3849f0fd1123644188b113c50c36229830c854f2df40e9429d89d6138c297829d09d20a9c246429d853a2a0c3bf448d823e1e3a153c4eb0afe13a4133840d054e047c0cb82fd08e62acc25487948173227c05c887a890f0bf439c43a385f20e8c180445f8aca0c02224c30b07d72a7c32d42c585f6063c16243b9893e1e7a162c875058a040c2af884711b50cae007811b0bb2172419543b18c9a14dc32543a38aca2ae2189c7d3093e1f42188ca310c590c1604e864285c7027431d42e1831e21ec17080b9113d0b7e4ba8a2f139613244698a0b1082123216dc13709d90b3645f881485972d7c59742a795d2047c3c842938d421a8a11ec4a309421ac2083c49f0f1502761318ae48093128440e4047827a2d8a01fcb29054d00ce4ff8032807b0ed4167838106a2012422882df03b20a4c07586ef05b6041a019c03d0066027416680470e5100f6019809d059a00f439440338066011c0198b4f007e02742fb40338066272401f809d007a17da07bc0470079027604e8047007a02761658a7480c72a1c17f816f03222a1c17084eb10be137c5508ab302da08f42bf813b1126289c07b8058808f0ee4525803904ca011c110806311d100f601e83b91496114404e822105c60fac25e42e391e6088447f80ca85c3063c27b409d807a0ee4132804711e60884005809d01950b760c88afe859b00fc165816982d21d52165c03f0eb105a624f875681fb19fc24f867c807f00fc5a78167007e03f41fa830b08a20b2c00680130c3e0b343178655135217ec0b482f70cb2195c0c88486859b114431782e112450b2e30f88710cb22b24163c9bd0cad03f60198451058e0b2c07e83b105b90b1e0198313060a0b74166403f82ce0b8c163830b007e27fc01983a3062218bc224865702de228c2de43a393fe187a01fc30b058e00fc00989ff00661144188865508be146c29383a315e10b8e18589ff05c60c0e00785d485c727fc01f830b058e160c0198451016e0c0c2e082e30d1d1706188885e860700cc22880b70f060b8e00c82e3135226dc51982cd00f60c0a2c1c45113fe00cc32a85d515e62a2a163c30b08a20b1c2c189ff0b471f6c3ee45838616004c2c189ff0b7a187c54486568b0709942068a2d076a0d0630f84e915d203be180865881bb095c077408f86aa0d04047407b938e037403d44e1802629c2215c0130bc9102e10d81d48777004c3f0437f8e0a2a0c33b435980261862187c3010cdd0c2e25184a10ce10c06299852703220eec42142ab88260ed45bd8b7113ce273426a838d059103e622883b5043a03e213ec693093e1a52137c3e7142d0536559892b0c49047e29985270b0503e65348499168100fe0b3803f08560c2c07c800d0026003c3f082e3055609f41b48a7881f310ac1858049007e046c22880b706fe102c0a680f906b209bc300811f0c6909be1878a030066168c137414d88160dfc2158049007e11443438301029a17040c884e90a4e14cc50984a1134a2aac540414d831e13a42938533134a156c318814d0cbd0c06024830109c21a74348468780921a1c34e895f16c51a760c884e90a4e128c4d286a68d0f217c2d1c13d0d39138642f813d0d0d102e1bf842b007e10742d184e90942102c2e1437f961e00fa137c2d1004a0fd429080430d6e019c0c6837f052e0a7c4e8826f03d213842a34247896a091c25d440b84ca11442148533031e156c5ae840a8d3f128c337469d89461992344c4a10f791976251883e8b1704f419586408a6f04f419542c780320b8c4d48a33081e0b1c13f44dd89422022230c41b100d113e09e8b60885729ec01f42e185c20c021acc01905c10c062008a0900320b8c4d482c714650b860198401141222344d48537140d00fe01f89ff0b1600cc200845113ca0b84173c0130c5d0b86200816705c204f422889e5061610841738a0306021e9c42f869e860311445018aa10b790b9e32c82e705a204f41fa80b70602) (ReplayFast.packedGroup 6 0x9448a4073809e00dc587406389d621ec2b4854d06920a1c488404f812e003c00980630bf223cc110823b009e29bc0b886750ce5013e01980630bf2162447981e903ae08ec1108097001e004c027813d0242147c28a891302d6034408281230272234403985d882730034017899d05e214fc02989b1072a035c1b7412391e607a409085270aca18b40d98575117626c2068c22111e600ec007819511a21734039c1390ae9013e03185f911e607a411d8097001e004c006807301a2048c027891d02de209c2508836809f23cc0f48413123a05ac01782f1009e14e44654123802618c2068c22111e600ec3c281710d8901ce01980630bf2025c09188f303d200340688073031e06bc130840f15d20a4c207811f0aca161c3338b0305a2253c32041af831e23cc0f48013052618ca039c0630bf223cc0f4823b044200ec0ca80d505fa065c039856d0d86040e06f8abc81ab103c1308ae900761892039c2fd032e220c51f856d0a4e148c11f83db09f215942bc8059160611c42518327036e131c03984f10b25034601980630bf2025c11d81230b1223cc0fe81e90076046c223809d081a03540c780d109ce28c409a81af0362256408f884b0ace130c2c3810303ce0c1417e8b030b3a0b44218822481a323cc01d8237031e027422b81e9002624ac08f82110a4613e43ec80d10f8108460c780131256047c29184f90a5e15e425087e704221f1206ac44700c617e411d803b032a28c436e803b013a0354597419580760d62091c8f303d200ec0078013032a048c30e818f047a0a4e0b7884a847b088447986d502e21f320cac22111e61f2c36981718aea234409ccabd0766221a091c03b0c3a063c223845711e607a417181230a4e148c27c852f0af20844188864e81672af41d988fe812f025c05980630bf208ec09c813b847a0a4a09cc0630bf223cc0f4858903ae08ec01d89f10276209c09c87a28277018c2fc88f303d22ac403185f9007616240eb88f303d227c455f413991162a0a059c0b3012e018c2fc823b02720a4c04b80b3047a04e603185f90b1223cc0f481d7047600ec4f8813915621e8a09cc0630bf223cc0f4858903ae27c401d813915621eac3d8413980c604e42fc88f303d216240eb89f108ae128c25087ff16ba22fa09cc5f911e607a42c481d713e200ec5588ab30f5902ce04b803300c617e401d858911e6075c0f489f10d322ac43cc40978166025c03185f904760a4c11e809780c617e447981e90b12075c11d803b0852025c55885ab05be0dd4237844d14622c3c3d285ad0f060b5c4d384ef05820a8409d81390abe157442385150a8a15dc091888f10a606540b885410912144422d84a5077e12fa1bac8f303d216240eb803b09e600ec47981e908d10b7e01980630bf223cc01d823700c617e447981e9012e2ac411d803b0dba17e447981e915620352165c1070f11035647981e9007603541ba868881ab128452087b8812f018c2fc858903ae08ec01d842905960b7c04b86dd031e24943fb88bf10662d7204bc0630bf200ec479823b05960b7c0f48ab1089a018c2fc82210b12255c26584c9089a162447981fd044200ec08d81f708b22cbc0148a4512a60ffc1d580d50976025c06483cd160111662c488f303fa046c0fb844d044200ec0f3825b14560eac5978029148a254c1ff42df8bf223cc0f4858903ae00ec5af82df08b21892279c7a70f4a116617e81971106149c28f85230aca14542bc8459021511a62518ab30f750b7e55987b2846f027411b82de8597027416583d68167018c2fc80b3047725cc1db858911e6088404f8b6d03fa079c2618a68816700cc0598696846f28dc22540d18a5e15e410840b3816610a401980630bf200ec2c488f303ae07a411b8797031e24ac293851f0a4613e406885150a5e15e4541880d088e08444078a310f922bc416d888e84230bfc54c892f144e0164239823b02da13cc2348210846f00cc03185f911e607a401d8ab1155902ce01986970066018c2fc858d081e103405987c9101a00ec2c4879703ae2a0c0b7852b111d02ce03185f90b1610342018033023600ec2c488f3044207f44ab824d016613240fb87f3005229144a983ff075628ac25d825b046e0f340f38097160203222c6c03300c617e42c687ed007623cc04e88bf0f2e07a4406880f11062124541458d8066162c2c640b38fe2027444c80b28b1b1a6c45f87f28b17018c2fc88f30b0707a455945378fea22fc41443b19166266a195c2f90b190b16007844e80c7018c2e2414b8cf6127c33c40638892018c0a5832b002600cc1d882c50a6e125a1d8c62d0a7a2c245a9861d08260ec2195c14b00c6003c22480330ba6003c162853d0b99052e031844902960cac2ca853d1612104c1b385c90b06162c31f45c986ce160c30d4595802625aa24bc53d0c310cae009811b16a618ac1ee841d12ba179419586f50c310cae1ee8633150614b44238ac10c71052e22480630026003c53885d101fe003c2e88267016e03a424b80e10a7a046c00785c90296004c53885cd031e165419581af082622ba2fbc5d30c7618b42f6c3670b07252c17589428aff104c58443c583a207540eb820f1322042213dc5830c7502ce13d881a80c7112401980b300c60f1417d82e10ced018e27b84e30a5e099c031857f0c39018e0318a83053b)))) (q (q (q (ReplayFast.packedGroup 6 0xc94181844e816f0c2c1eb4021804204f405b80cf009e0324006800f01de0c941338b230bcd03be29085d0819f008402780cf064a0b140774103806e18a207fc6fb093e1bf2077c0370d8d033e01b8104816f008409e830b016e0f5c02780cf019102de027830b006e1b72010c03f0616001c027803700420354003804f016e03ba079c665093e198a077c3250bad03563ff849f0ff900863d186f70f1a00841c28543073e0354007834f06aa000443d854505ee0a5c14f85a71222262c184878481ab1e3419286c4807f035401f40e7893e1c5206ac03301aa113c071c013001e17da06ac30b009e00cc3f680d1889e033e0068520819306441e281e9023a147c29185150a5e0a6c084403f861600cc003804f0e221fbc405803704c6275c3cc803f16461b4c05bc00f10e102763e188bf0fbd025e00c85210c7d025643889bd007e104c409408f801a004c29087c28103257c45f863e80ff004c316405d893e1eba024c817007f0b343f74007800e00ec003823b007d010620e8381055d00fe0278007007e0104024861f11e607a4207826115d2088401a82390cb20644425816b157a017415640498082013c003803f0066020401a8261003a217404b840f15d2012447981e9081e09845748035003a217404b8a7b14ee0ddc03f869e810300d4130801d10ba025c30e861b0bc615d406a83770e81012647981e9044218ec2f4864f06ee064408185248083013c003803f081e09840198041001a003c12788f70ba617342ea85d10b8e23cc574837703d201fc2ed4041807e2cf4003840f04c216244798ae90082023a01fc03f00261af201fc6bd007e001c0278033010200d405b861f0c9216842cf858916a2077c32d80d3002a05644ad80490cad02060038b0f0b1223cc0eb81e909de04dc275885710e226f4250854d02d619b4231866880c7256c024c189127a097a01fc03f0c5e00cc0278007009202dc30f86490baa16240eb85a1058e03cc0c786588093187c324863d004a107404e85890cae075c0b788c514f900fe01f80070c3223cc27489bd10e207a42938633032a18d201fc007007e034458780630b1223cc0eb81e909de04dc27589bd11f621c42a685d902d6118c2ed4041888e07f44ba804912b100fe0688041000e29ec0408357016e16240eb803e810302744de85d88083034402780070c3600d41318025001601042e6835711e607a42c481d7013a088401280350c46178c43185470a9a140c2808081019a23bc03980c901be0eac04a837304a50106110803501c6291419088ef0756010418c86ca80ff0be40c8889680e700d41d980e70189018e1ab828d00c500fe27584e510ae247c274854d09fe05b416a82d30a36244403f80810716033c289803e800f013c01b8073001e00340038033009e03bc07f840f049e2d4c59885cd0ba617440d985da81ff165403940ef801e0034173824f0c7a103c1308ae90c3e1754324865905f20c040d7855705a20a2414f822480e7013c01b803301fe03bc0398237047e06cc2078b3109d2084211fc237081e2cc43978624846f103c598861d10e2193a07fc073081e03bc59880ff0c3621c432141af88be260a077c00700e6103c130834080e7013c01b81af01de01cc019862d046e186411ec9bd0c6508de397826712ea13b20d7c04f006e06ba0d9c2f90602155c2b284ce835f06bc077826700e610a43978b59036608dc3338b3116ba127c2e0423789d225d4108c30f036f127c33641b38c4a25d431141af81de099c01984e90c3a26f4180829c81df013c01b80070b46001c07782c70db903be2748527035e13a407786dc835f063c0eb81d103d2065609081370895063e275854d10ae0b6c42d4073809e00dc09c818f00e625ac1ee84290b822d643438871093e199c5ae8b30831f001c1f54171893e201209cc6450247127c32341058f26127c3ca404b80962be41e94073809e00dc019861d00e61efc04e89bd0f9901ce019804f000e187431d8263083a231c0128073012213ac2a68171089a0c8c4a983ef159e0a7c158843312220cc41aa8943070d01ce13d86488093130c0f34007806617e4039800700920eec130840f15d229cc1d1869e80930034027852114f5001e0398105000e01240d7808f89d226f429382dd0ccd012601985f900e604140038049024601cc25184e9061d0126024844d0621012627483010d35001e01985f9000e023c0248123085226f42508b5d117e200a091c3a109d221ec43e853305ee0b440ca4049806617e40278007011e012427489bd0a4e0b741928800811f0e840914049813a29ea003c13909d62d8c27489bd0a9a04dc180869b0092106c271850d088e10342318ab5000e05ac14f88570af609c40eb8ad1011d04e617189bd009104162fc8073020a04e40c783a3137a06cc333844d14621f920d9c87d05a20e8443d82f709d214cc251830f032b272c39a8444831f01cc09c85f907420414027818f032a06be2268a31137a1f920cac195004a06bc4838930835f21c44de87e2832b21c44de8800831f027431584e7094621c4230417189d226f429382dd103504e6082807309d20c044de80330d3604e42268a310f9904e6019869b08361c0445b41058bf203441d081050247018c43e826b0685041653c83571546128c26e809d0cd503460198a72812f) (ReplayFast.packedGroup 6 0x17140e881e901b2036c05d814c81b72b9c2f140d9833617d405dc0e10a1602ea05fc007007e016c05480778002181a02dc4210516271415e802b04f216bc09c81f103da01dc06c892904bd00fe0a5803f03ca036c4bc81e503a209041078345082a275c2008007001a06940fb84d516a2027c54888e5023e0e7c044816b019a016c0bc80bf0b6105e6287853102b616d202dc05b0a1e02fc2fa814d91ce1b6a02dc5630a62278c0ad8624807f001c0a5803f00b600a40a6823b0bf1016e054800d0b0217e40a68543073e016c116414d815200042f08605090e18220a5c007045625aa084c1d114ba074a025c103130a0edc4b9858100960d7c5a5838105220376175899d021209fa057c0110c3101562708054815324842fe403f8b66004c2db4007800e00fc1c28973029900fe01f80a90295013e210838500520c5c027403f800e0244054803f023605e40cb80dd015d065e01f81790e5602a4057c0af093e1a3443886ae82f3001c0548263084202044c6841702f2127c3558b590d2905e6054800704c610844c68081082e1aa45ac8692823f079400d882103a102be35688710d1502a611b8007007e046c0578179088e02a406e8195023e0bf40cb81eb0dc5065e0cb82fd09d22acc2be824e82f300fc11b80af000e03fc0bc814d0e4e1cac37182fd03d70b8437e417981fe02bc11b8007007e05343958238829b03a41c2802913ae040c2a180a5069e0d141d2839306e1047e5af86f8815f08dc003803f023602440578447032a037408f814d05fa065c43c88710e6105365af87ba823f00fc00380af03d613a42938121026e28e206ec9d5117a087c0ee81f7049205e2057c237007e001c39580dd043a02ba06ec03f046e1cac0a640af81ba21c4274811f0f662d643c340a9870a00a42a18973075a02a41c980af02060d92057c543075a00a41c2897301520d3c20a83dd003602bc042823e849f12a4239423f822e2b7c08c4237800e00fc08d8263084202044c6828b01de2dec37a88a9041e105c11b84e90a6616a406e4237846e08e6274811f01a108de0f58ae716ea1b6a10ec417003e0a0c1af84eb0ace19bc50e8b03073e0b442948b4a80b7065c4f184f50abe037c42388611121001e01f800101fa087401f822d00b608ec074803f0bf2000419f828505fa0b8400386e50c0622441cf81e9091908b6000860480b700fc11d85f901c2138c455805b09d20874000811f0a7a1d1202dc2fd00b5087601f800101fa00fc000811b08420a2c0d284e9023e17fa108c6e9093e1b9a106c1d7057d03763c58b590f6d02c60c08aec809f13645368029070a27ac02780a9041a02c406e80b484030fe41fa837b04a5038e0f681f1011e0b9412f403f82b21094145803f02b2109413180ef0bf2038c2e241db947201b40f085088383070409841b3893e1dea0d7c49f0ec906ae3af849f0eb906561db8973044223cc50284bc831f1a0c24f868481931084145826311420d444a180c9050226545b940ef847625cc4ca80ee82b3185c0a4c49f0c2904f60c989e0827324144ee837b16290476040857312c202544a14109880608b2081c38513ae25cc584837e81ff25cc077c3b7044229a45b640e3805609e42d783731575035e1af82d881ab0d7c16440cf838e1242064c21b035502de0dd893680bb0fcc02e409d8826087204bc0110b6d02561af8b48811f233c524405f8006017a040c2671141002e133800a80ef0cb40a4400182020002020c37b008101761e380eb06a1013e014838513d60ccc4a5820107da1d241d382b4809700bc024c3f301ae0e9c0784047893e1d2a010c00102d1001e2c188bc8003000414280210122013c019811b0892001c0068013001e0174081804712d62c241b3856f08260e7c5bd83350092127c335816f128a22a4168887280932c242098b7b0122046c334867103d60d6c454404796661772003c0010092113c2248007008e26f402586311612104c32f404b809e001c224823b008e26f414288fb02d618c401680190096197c03b899d00cf169c15c404980021124003857101e50006000804f089e0034290813880030084003804f00ce000419280d48003001c0278001001e023c4da86d08003013c003823b0066011c0248081023621c44de80010a2a025c04e86cd0c02076c5ae40818122046c134801316b213ac438800109d2153428a8527005a02540408b5d06ba076c14f8b5507de18fa040c0811341025636886df004a0422024c7ef01c61b4c04a8871137a13ac3e5881500921534577835c80cf013c18580070fea019c19286d680cf00dc3d187f5001e13ac4de88710a9a209c414853707de104c5ae829f06ba1f52010c021007f17c424f85f2804300fc027802116720174162857104ce013c59185ce80bb001c0794047809e00dc00387b1006e017201fc30b0bd60c2c027803f167218ba01fc0470616001c32a4021807e008405b8007009e08ec0648025019e03bc07f8047023a0fbc191831b0b4e0e0439b8ab7005a019a08ec87f0e0d04261f783230636169c55b838100cd03fe012871b07de0c8c45f85a70e6e1c7c38182730bdd03be01b80fe81a3127c37d40cf8192001c027828b01a2108441e849f10750326064870f093e1c32064c04f01922ce431540c9808e001c06a40b7816e0c2c003804f0caa)) (q (ReplayFast.packedGroup 6 0x2b41cf83a5095e235c1188079016a004c03e807102be06e40df805108ca0b44434881a816b21ac3e740ad9686101c427802702e9024e393849f0e49013e46784d50176024c009804e8127013c007809306e60d3c5bb836702c9024e007819312162b8c2a988ab0a5e1584376855b0dfe1ad42bf8712809f02e4027404b889203a402a80bd019a012a03ec5170a3a21440d284d11029012e03e804b0026024c3ce86f905f6037c38c87ac809701f402586f9040a1e1a03ec07d0026024c056884f06e60702056c72f0de5024e009885902a901f6025807d004e2d0c0fa884f0a762b341be840701221e043a181fb0696091a048cb5b161202d203ec6f30de21d8442286b280ab112411d812b0026033402a80bd089217e42758a9d0ace01f41b98379059e208c1cf8b0680fb004c26f850309d6153407082690122001c554809303d207e40e881d503ae083c42b80c1113605b41cf83bd059e0d444fa8355071a0fcc13882a300fa02b2095c4490476033402a80bd089217e4095837306f20d3c167839f027a208c3f48a9706ce003c370413d81c20bfc0c9813d07aa22d440f839d0fa504ae05e80550bf204ac33780bd00aa17e40db812b85fe064c1d88ae280ab11240668055017a04ac00984e90a3605543dd872f0f41055646784d5040104ae02587bb0f421e2c3b088450d91015605e844906f2015415e82fb09a21554282800703620de4048823b119e092c2fc84d501c22a3c2cd859703d2129c0e8847f0b31015602a812b017a004c0d6412b80261124048820c80ab04ac02a80bd089206b40aa878102f61f320aac15508262c240cd41ad86f206b40e0419b801e05ec36041558e561e6a02ac44902ce015430c412b817a112406680070362115c048823b119e092c2fc84d501c204ac395879c82570de417f859b0952141a066c9ff089102f6224812b000e191a038c1d903a1015e27488fb0a66015c0f481d103aa075c107885b0336057202bc16b09c622ac275856701c22aa45ba837302aa0b3c02b839f00e202f416180cd135d05d61a881fb048d058e00387c68257112424f80070c8902e60c982fd01720bf40c9813d13560e7c10784b9097a111c534404b919e135445e89d50096087c22980e30256058c0ba895683f70f340fa81fb14c1080645e89d50096087c229812b0401083600383b5139a11444f389f506aa2a941d4420583ea2d6c427853b159a2c241be80b4840308340b141eb88462d0a0d6c03b035a22f20ecc1d503ae083c44440bb83260bfc46e820f135602ec48541c1941a2a143ce41a18b220024467844d0342087c5578ac4835b2aec2fc41a58a9a291a06bc363076a279c13780d6833704dc5274199841e2bea06ac081076a03544e64197801e177a040c4230101065603a83d282f3004c31c4169889a11f45088b2482bf23d452f8a8c829b108c3804043808611b20a5c0350046227400a80d30812256c2d7821303da097c0ce81c11279051620f8144807f00fc21e404380720c540d4804313d904e6152864a8087008c0218068826b0f3c1a8411d800e03e607c874e820708140f340f9893e1d32077c75901dd03d61758b0c81df008439d40e7826a13f42ac834681bf107c5a140dd883e2b1a06dc00d10a9036622382cf06a2091c1e68a60819300e442e40bf800a000c1f186b900dd02ee06f8373109d02563ac8168811b0bfc5134055855603e201ec35f131500ce3a88033004900de15288ac804b00f439f4007800e0094131896300ee00dc1c2827900aa017624f861680ab00dc1c282790c2900de003802510fe001c012826312c600dc02a80010c11015601b808d0c2d00de003802504c6258c01b404794aa0d42020c25d035900de0038037008e001c0128095083a2cb402083fb00ba0e0410080bb0236098c1ee800103320e944a18b73108201545b58355041e086c241825d11aa02fc18d83ef15d2113414f843313f609c40c685470a92211c297893502ba1b92023c0470175025600380c907de169c15d83fb064608ec04a40c98192015405d80010bfe21c430240c9864a001a05fc1d908062a9a046c23b011902ee11d849f011a185204ac007005a00941bd83810d9e1cb41ff408d800e00b40038025084a16bc0f682790702233c076837b011a023c12f81cd04662db41d288d7167e0a62046c025033a02dc1cb40478002011a01ec49f0e79001e01e80070ca6001c186407b81de101c0ca404f81ce1c5a025c8c902be087c153403f873610ea015c76d093e1daa003c007001a00fc02584210056105c177828306be2c540278095075e01ea027c2a909b500ae15e803f0096013c003800d08421c042f68263117e04740778b7b001200ac06481a511520d8c1af827714b208541f8860d011a013203dc34f059e0f0c003800d007e17b45968295001209d403d8234811b01e40c5404b800e003401f8103017617b4025808d059e0d3c1d683a506be0ffc15482eb12062624596829516e6296402f408d86f60e040468b4b056a0aa406e40bb884a00ac13c85af09ce27ac502808d16962dc415483d8811b03d446b82a912e100fe003803f002225aa02dc0110c6900fe003800d007e108414589c500b602fc1a281e512f2100c0e889d5041e086c5a8809f03ee047c4728a3b011a02241b080cd162a121425882cf06e6) (ReplayFast.packedGroup 6 0x86420892715ad00461fe80ce8017046c005801100a203fa008c021001603fc1108985076e25cc2238a5514ae110a005c0170042004420b822903c2077406a800b02ee00c41a6849b038e097c48c821703460582028c017012602ca005c00b0c5100464ff801102ee0c1a008c969002e099c0108011082a28e40c388d500a2022402480e904be07240e388cb07a60bcc1768009018e235c1be839880a3004451c88d5026e111c0c384150016008405789690192137c423812103d2075410d84af04be0724232404983e6102a008c00b004202bc165800b0cfe1872005c9ff0116005c010800b11e616240178581130a0edc4b980a114ae0f04024400b8042002c008805500a2001c5af85b880ab25a402d80bd00160084028801116be16fc456405192d2016c00b802100160044133811b0132022446a81dd11520664088400b92d2016c05e8267000e022c010811b0016105451c806d030e111c4ca88d512ca07240dd80991196119417980c7114a12b424084268017099c003808b002e002c044827d00a21f1424f816280a30154189400b8116001c315808b002e25a402d802101aa046c45480c9041e12c425983a5075a033c1fe82f500160144016809900a607740b580d080a3054c08d84d302ba14cc31684e900aa025a005c3fd017a035400b800700a209740ee849d0452100453f847d00be0c7c030800a80a3097c0c1809900a2234c0de40bd802e104411481dd1669016e133808b0042046c12c821b03aa074c0f481f301920e7c02d84151472061c4ca813712ca10bc09088cb0a4e0b442b282c3017a18b202dc021002e022c10d81d503e603241d683a5019e0ff41c885a7049a07a40e9825904ae001c08d8b7b12ae101c2268681029e04540b5805b01ae18ac00384eb10e2159c2a687f112fe200206bc21b03aa07a40e9824d12ae113402d81f301920eb406783fd0b4e2dec20383a507221a0406b887109d6069433040d7843607540e9824d12ae1134438863480b7016c42540d5879204d2068c1d103d2212c4bd805b8322016a067c00715b103261a88a570121031e56582ce817b00442744099805a005c0c1819504bd022e0458017082e08a40ee81e105060d7c0a3809301ea086c26288d716da262a045c017082e08a40ee81e105060d7c010811b0166131407f83cf011602c446b898b16da086c12f81831279022e08d8017082e08a40458259043625940ea89bf03d205ac48e85c48117046c00b80b301fe105c11481e1098a0774141835f05de008412f8183137e04dc06782eb11ae262c5b6820f11c21712044c02d10b9021e04e80d71399011625e8251018d00e600289c8803707940e884050036034c01789cf013223944264021804227fc010816700360d1420a8411004225e410d81e503a2046c02288e7027600e404384a109161962043c48b0cd9011658780c8804302f40108087000e079400d81230089021e010801b03ca021c30f863d11ce14842de408783ca006c25080458c4e191447385210b85008605e808700420cd404582a50c5201542e281e503a207a44bc820f068a10545bd809f16a2101400d811b1646047c51e81f702d62394425815b011206342968045138201aa045c345082203ca010c0210c6e127c0108638810f0d1420a8101010e034406a80e101ce022c41840e7854a0b5c136865a81c30d14208865d10550356068881109462092068c4a1153d03361528866810f00843ed87eb0042168a01cc039062a021a064c979043e1b7205ec21f12f1021e0438ad308f502ee0c181148173061408a402180422c2420b8076816b00741b489d88167105c1788187147227e4465817f029d024e04981ca804300042a78759004102c601682eb164d024e17883de80af024c02b40ad8a420ae202bc01d00ad024e17482b30a95024600389f4810f0994064407b84ce01ea03fc01514d500de0808036806700cc07e407d933a0bc4069802f009a02c44d84079844223cc0598574806700cc02780ee80af0dac07d83fe806700cc29e87468067013c00380f90066009402ac2fb01cd013e01b8606809708ac45640378b8a112411d804f0892012c2118b43017a099c01b805513fe015c4ba842b000e01e424f89510e2e1c7c38c870a80f31c2438a871d05f61c6202bc423168627fc03c849f00ad01e638b872304e61c2a02bc7090e2a09cc3904055806e112402580bd01aa05342118b43010201541cf805706e60d3c1b38079001e171a03cca970bd1015e43585e880ab001c4fa84c916e100de224804f009602f403c89ff0bf2108c133807d12ea01541bc817900ae206401b87d280ab02042118b4300aa015c2bd81390c5901f6211807d06f205e44de8057103d01f60408423168601f402ac05500fd01f64de80570c9901e602580bd089201e403e837306f20d3c1678367073e065c54b865280fb108c0408b4300aa0cd203cc44901aa012a024c049059e0d44078808714c1013e224804b08462d0c05e81a1009e1bf40d0842316860342027c9ff0342013c1b98379069e0b3c3d0839f05f62c4c43d404f8102108c5a1804f00ab001c435839f13ea0e24264845d16e1013e4ff81a10771012e224823b017a03342fc804b089203a402a88cf009e024c06f8b4303ea2d6c47a88dd109e14ec566837d080e283c1b9809104be))) (q (q (ReplayFast.packedGroup 6 0x127c3374025803600941528027134e1712013c01b004a09a4002853d000e009c4ff861d0b76064c02d402793fe193a012c2670102002c3098083003b0b5c066401b800a006c00580250c22099c00e80810b89007608080050a7a007401387b7093e1ed2013c2a511020bfc29a81930aa622ac297857900b22a6404681b504460ca427d8172804b001441b849f1071006e4ff8607000a009432f801b00390096002864c803b0014333401b854a004c195401591ba08540248add004e01a412f80e9033a2a32006c2191199001600a805508262c24028807909ce029404e800d03a207bc03f825d011e286c10780d5007214f4012800100c21854015801d00362d9424f82f70ebe227c4bd818d02d60014178802d00a5009602a841309ce2c240288079014a0274006825d011e017c012400d80aa104c2738b0900a201e4052801501aa099c0068975008200cc02b802e8083003402080550826139c584805100f2029400a80d500720184022805700aa099c0068975005f26740038066801b010400680550826139c584805100f2029404e820911aa001c303842700020184220829f056600f4017837314b5010602a80510145003602a8051014601b400680550826139c584805100f2029404e8039071e111c00a853d000e109c020801d092610b404b803d00fe027c1d683e5048e00141e8827e80db0154028860701460186000807c801b015420984e71612014403c80a5013a286c10780150bf20e3c0038423091e11e423b8097007a01bc048858f073e0a0c00680bf0b8a018400e806c80df005402a84131612014403c838f091e025c03f84e708ee11e421180a7088e001c1fa83ad096a0f44037805f012501be02a84e70846099c4ba8413003a0014056827e800b0014001806e814f11d426a40a5888e246c10a84c3045e0f8425b84cd08c9027602a8051013a028e027802910fd027e003809f0b1e024418e80bf0505027e1fb8336813b01542098b0900a2079c03c825f071e042404b844700aa104c17484950302119a03cc25504ae233c024807583ce0422028c05500a2015400f84e704ce053403a405580aa01e402a800b0c2a015404ac00b00b901e646781da80eb233c04a40658a7a06aa02ac60700020564467806500aa1352032c04f0052099c03c809d04b601d40328129048a040a032c015119e013c04e819d151a00a40168064813b01e421188cf009e00a406e84470a7a099c04780e303ae283c0ea825f041e23540ef812d0c0e03640c684af08d605ac06d810b0a3214bc0ab862880f300a4027844704ce183c03c819d0352038a03cc267088e00a43078b43119e0054027813102d2038c01680b680ab108c02a826712ea005404d81eb009e00b403c409b80be0562044c509006102160b8880281072d3c01540818046258a035c06b00ff0fa4076407d800e024a03dc05f0d7501e6014842311d606a40a8401187ee0042039c33906a5016e327863b0b76192c326862d0272161201dc03b0822050c20f803f112a016c2b5403b882200ec101889513bd01b606086ea8077050420f803a803b027400e4063803203d202bc019016101360938028808f005407f404581020072014c023009d0076030804d0055005600a84e7003a108c03d8448802b0054223844904420edc02384ba803b0074028823a803b139c20982610b1223cc0fe8221088e02244ac84c100c60074014842700ae0ecc25e8499008a09441f381f70106029400480ca8053018c00e84470b1223cc110841304c202244ac84c103fa02d403680ab07fe12f424c804504a20f9c0fb808300520292036c41305520ba411240638b1223cc0fe8447082609840448959098601440f3404d8c2a15fc045818f05f601444ce8033053e003c2a8403b840610ea017c5fd09d6006e00785ca802b005405980f700be00aa00ac58900be02cc036801b010a034c00a8581069e026c147401b813e01fc031803b03c6077c00d80d3005e0f2c4d8804d12b606240c5406380fe078c0ef82bd01a600bc00a807900e6018c03e407381a600541b480b100e60ffa03ec1e303be034c017836d12b60ff412f82f5009901e601d807f03c6006c069802f002a028c1b6807d00f2029c306804d0315029e03f80d3005e09dc17583ff01ca2af406281cd0eb6029a051c0b300be006c03f80d3005e00541fe8369138e02a4168860b00fe0d540518864809b034c0178015009a070c4d840b38036052c02740af8266013a055c4d712ed028e1cf8574814327fc01540999672063a00dc017005e034c0f2801b022e273c08c820b0306086406181ce8083095c020408793a605bc4d6855c80b70ff425589de804f233c4b4850915ba009c5ad88f513b607d454685a500b5012e152804a807300e404340438086013a04ac41515ba2bf404a80b8812f0e0c1be803c80b7028c0558981040e016a044c089114100de01b8b4f0891011e0238351059e295c0754095827e061428484c308d501a602488dd11ea089c284403d807a0d3a01ac03500d101b63d484a100d9022621180950016022204ac0970002025204bc4230113022421184a1093e1dc2049c769093e1d9a045c49f0d7d02263be84a30edd01b6251877c80c3002c000803280bf0004005860680b7082c0894055888e268a018c0170175002e185800b07d5) (ReplayFast.packedGroup 5 0x97c5a1890103ca035400284c5039a099c450844d082e043c25d8011074a230c21b40038002108c4f981d1141e16bc0278009000607740f2800704b200340d380d5025e043448c400793e6013c211850914c6097a000c013000207540e88007083e005a003c9ff003a017c015800b0026001c2078b090002075410d8a0f002a1afc05e872f001e181a00ac05f0291002e02f81b30c29001e4ff805f005600040e88005001607943038065002a001c3bb401580be18540d7800513fe007402f802b0002074400581e50c0e0be40eb80870c21002e02f8615000a000400580150032181c038801a803300040ea821b141e02f400940158002075410d8a0f002602f403d400b80be0192003c2730ec500064ff8001000e00543058007002a00ac002800b0c0e01941398610802b002c03b40018016181c0038013081e2c2400c80010029006612a825703e601d200ac01d0016181c00386150026103c584803900560054045800f09ee026200ac0070026103c0028a690032018c01e8a1511ae091c22a81f7080e097446a896c8017002c00380950c29001e009800703da00540278145011d001e00381ed002a028a003c1f1039a135400282a703da004c00a804f028a00a40f880df083e001a00ec0210026007c20f801c8043007c0f68015009e00a443f8013003e07b400a804f028a107c06f81f10052001c20180e2800f008412f8013000a008c09280070d0210e4008832f067a084c0354007800e169c15b832d06760fdc01a8916804700fc039843e802b004c20f8005000e10440a1803f004200ec4ef89bf0672005200ec1d503a2005e05781dd048500562d382b68027004c02f807d002e007400a401780be001c00980150146024a00ac007002600140428023002a00940038023002e004c13380810c0e09cc5a7863a804b001c009862a8047004c00fc05f00f9005e29e8007020a004e04d8013009e0074009809b002b005402740138136264c04d80170026007c3038023000a099c06d823c803f026c13380808037127c3bc4017802e181c00d800b0a7a06ac00ec417003e2b7411481e1119e022200dc013092d005e29e8013002e006c08380170202028a00dc1010a7a028c3c4401780020192009c53d003a188400e805f0026185424f87748027006c00b8607002626f200bc269002b2b7400b8005008e233c4ff8a6912d200540c1850902fa00c408880d50022032420183a512b2230c21b81fe803b006c012801d0016012c30a401d8c0e009c29e8037005a1e7c00e87b8805b09cc32840278ae21852012c01b004a181c013802d0ae20282016c49f006e194a013c2d70e66)) (q (ReplayFast.packedGroup 2 0x28c000826708462284001804f11d604dc02180291686001420c8939086a023c06d82f703ae001c064839f10b60844275887b0ab224343a9400790b60472001c0070002108c5a1800303e207b40e9817d11c60324258808f000e000c0008423033e2404026844d0389001e4ff80010846000c0f881ed03c2) (ReplayFast.packedGroup 0 0x892017c000861500ba00060238003009e00a413382450006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16150 : (runProg 6 (evenMask 217) (s16150,get4 s16150 0) p16150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h5 h9 h50 h57 h68 h70 h73 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s16150 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z7787,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R u96 Z1445 96),(R u113 Z2506 113),(R (R Z6796 u4 4) u68 68)⟩,⟨(R Z484 u9 9),Z1762,Z2837,Z7097⟩,⟨Z883,Z2004,Z3420,Z7355⟩,⟨(R u70 Z1137 70),Z2226,Z3829,Z7644⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7812 u122 122),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u125 (R u89 Z1511 89) 125),(R u113 Z2613 113),(R (R Z6823 u4 4) u68 68)⟩,⟨Z558,Z1819,(R u57 (R u49 Z2901 49) 57),(R Z7155 u122 122)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2026,Z3500,(R Z7389 u122 122)⟩,⟨Z1187,Z2313,(R (R Z6003 u4 4) u68 68),(R Z7665 u123 123)⟩⟩,⟨⟨⟨(R u70 Z284 70),(R (R Z7846 u122 122) u123 123),(R u70 Z284 70),(R u70 Z284 70)⟩,(R u96 Z1599 96),Z2679,(R (R Z6851 u4 4) u68 68)⟩,⟨(R (R Z644 u5 5) u9 9),(R (R (R Z1894 u5 5) u33 33) u53 53),(R u125 Z3192 125),Z7230⟩,⟨Z1017,Z2084,Z3615,Z7503⟩,⟨(R u96 Z1238 96),(R u48 Z2363 48),(R (R Z6744 u4 4) u68 68),Z7734⟩⟩,⟨⟨Z342,(R u113 (R u65 Z1695 65) 113),Z2777,(R (R Z6870 u4 4) u68 68)⟩,⟨Z735,Z1956,Z3320,(R Z7288 u123 123)⟩,⟨(R Z1089 u81 81),Z2166,Z3665,Z7590⟩,⟨(R u89 Z1338 89),(R u112 Z2430 112),(R (R Z6765 u4 4) u68 68),(R Z7756 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7794 u122 122) u123 123),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1452 96),(R u113 Z2513 113),(R (R (R Z6804 u4 4) u68 68) u123 123)⟩,⟨(R Z506 u73 73),(R (R (R Z1788 u3 3) u33 33) u51 51),Z2865,Z7111⟩,⟨(R (R Z907 u17 17) u50 50),Z2010,Z3433,(R Z7359 u122 122)⟩,⟨(R u70 Z1141 70),(R Z2240 u123 123),Z3866,(R Z7649 u122 122)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7819,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1547 96),Z2628,(R (R (R Z6827 u4 4) u68 68) u123 123)⟩,⟨(R Z562 u73 73),Z1845,(R u57 Z3012 57),(R Z7164 u122 122)⟩,⟨Z971,(R u48 Z2050 48),Z3506,Z7404⟩,⟨Z1193,(R u125 Z2329 125),(R (R (R Z6024 u4 4) u68 68) u123 123),(R Z7670 u122 122)⟩⟩,⟨⟨(R u70 Z293 70),(R u96 Z1603 96),(R u113 Z2713 113),(R (R Z6856 u4 4) u68 68)⟩,⟨(R Z669 u73 73),Z1918,(R u125 Z3251 125),(R Z7236 u123 123)⟩,⟨(R Z1036 u68 68),(R (R Z2105 u9 9) u33 33),Z3635,(R Z7510 u123 123)⟩,⟨(R u96 Z1245 96),(R u112 Z2378 112),(R (R Z6750 u4 4) u68 68),Z7741⟩⟩,⟨⟨Z349,Z1712,Z2784,(R (R (R Z6875 u4 4) u68 68) u122 122)⟩,⟨Z771,Z1962,Z3326,(R Z7318 u123 123)⟩,⟨(R Z1094 u81 81),Z2177,Z3706,(R Z7603 u123 123)⟩,⟨Z1360,(R u112 Z2434 112),(R (R Z6771 u4 4) u68 68),(R Z7764 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7800 u122 122),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1489 u25 25) u61 61),(R u113 Z2552 113),(R (R Z6813 u4 4) u68 68)⟩,⟨Z512,Z1800,Z2876,Z7133⟩,⟨(R Z930 u81 81),Z2017,Z3452,Z7371⟩,⟨Z1161,(R u112 Z2274 112),Z3881,Z7656⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z7824 u122 122),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R u96 Z1557 96),Z2664,(R (R Z6842 u4 4) u68 68)⟩,⟨(R Z613 u68 68),Z1852,(R u125 Z3147 125),(R (R Z7170 u122 122) u123 123)⟩,⟨(R Z985 u81 81),(R u112 Z2065 112),Z3522,(R Z7432 u123 123)⟩,⟨Z1200,(R u125 Z2335 125),(R (R Z6733 u4 4) u68 68),(R Z7676 u123 123)⟩⟩,⟨⟨(R u70 Z297 70),(R u96 Z1608 96),(R u125 (R u113 Z2724 113) 125),(R (R (R Z6860 u4 4) u68 68) u122 122)⟩,⟨(R Z697 u6 6),Z1924,(R u48 (R u32 Z3280 32) 48),Z7259⟩,⟨(R Z1041 u68 68),(R (R Z2134 u73 73) u121 121),Z3644,(R Z7543 u122 122)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R u112 Z2388 112),(R (R Z6755 u4 4) u68 68),(R Z7745 u122 122)⟩⟩,⟨⟨Z353,(R (R Z1736 u33 33) u50 50),(R (R Z2810 u51 51) u53 53),(R (R (R (R Z6881 u4 4) u68 68) u122 122) u123 123)⟩,⟨Z775,(R u70 Z1969 70),Z3335,Z7333⟩,⟨Z1113,(R Z2188 u122 122),Z3759,(R Z7616 u123 123)⟩,⟨(R u89 Z1397 89),(R u48 Z2471 48),(R (R (R Z6776 u4 4) u68 68) u122 122),Z7772⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z7806 u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u89 Z1504 89),(R Z2574 u122 122),(R (R Z6819 u4 4) u68 68)⟩,⟨Z546,Z1814,Z2890,Z7146⟩,⟨(R Z934 u81 81),Z2021,Z3491,(R Z7381 u123 123)⟩,⟨Z1175,(R u112 Z2281 112),Z5289,Z7661⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7835 u123 123),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1574 32),Z2675,(R (R (R Z6846 u4 4) u68 68) u123 123)⟩,⟨Z634,(R Z1869 u68 68),(R u125 (R Z3154 u121 121) 125),(R Z7186 u123 123)⟩,⟨Z990,(R u112 Z2073 112),Z3589,Z7491⟩,⟨(R u96 Z1229 96),(R u125 Z2341 125),(R (R Z6739 u4 4) u68 68),(R Z7682 u122 122)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R u96 Z1645 96),Z2750,(R (R Z6865 u4 4) u68 68)⟩,⟨(R u70 Z714 70),Z1951,(R u112 (R u96 Z3309 96) 112),Z7274⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z2150,Z3651,(R (R Z7564 u122 122) u123 123)⟩,⟨Z1325,(R u48 Z2403 48),(R (R Z6759 u4 4) u68 68),Z7750⟩⟩,⟨⟨(R u70 Z395 70),Z1756,Z2820,(R Z7065 u122 122)⟩,⟨(R u112 (R u96 Z813 96) 112),Z1989,Z3388,Z7339⟩,⟨Z1128,Z2209,Z3821,(R Z7625 u123 123)⟩,⟨(R u32 Z1419 32),(R u112 Z2477 112),(R (R (R Z6790 u4 4) u68 68) u122 122),(R Z7779 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7788 u122 122),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1446 96),(R u113 Z2507 113),(R (R Z6799 u4 4) u68 68)⟩,⟨Z497,Z1763,Z2838,(R Z7104 u122 122)⟩,⟨Z895,Z2006,Z3424,Z7356⟩,⟨(R u70 Z1138 70),Z2228,Z3830,Z7645⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7813 u123 123),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1521 32),(R u113 Z2614 113),(R (R Z6824 u4 4) u68 68)⟩,⟨(R Z559 u73 73),Z1820,(R u57 (R u49 Z2907 49) 57),(R Z7156 u123 123)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2029,Z3501,(R Z7390 u123 123)⟩,⟨Z1188,(R Z2318 u61 61),(R (R (R Z6018 u4 4) u68 68) u122 122),Z7667⟩⟩,⟨⟨(R u70 Z286 70),(R u96 Z1600 96),Z2680,(R (R Z6852 u4 4) u68 68)⟩,⟨(R Z665 u73 73),(R (R (R Z1896 u5 5) u33 33) u53 53),(R u125 Z3193 125),Z7231⟩,⟨Z1019,(R u57 Z2086 57),Z3617,Z7505⟩,⟨(R u96 Z1241 96),(R u112 Z2375 112),(R (R (R Z6745 u4 4) u68 68) u122 122),Z7735⟩⟩,⟨⟨Z344,(R u113 (R u65 Z1701 65) 113),Z2778,(R (R (R Z6871 u4 4) u68 68) u122 122)⟩,⟨Z761,(R u70 Z1957 70),Z3321,(R Z7305 u123 123)⟩,⟨(R Z1090 u81 81),Z2167,Z3666,Z7593⟩,⟨(R u89 Z1339 89),(R u112 Z2431 112),(R (R Z6767 u4 4) u68 68),Z7759⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z7797,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,(R u96 Z1456 96),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z6808 u4 4) u68 68)⟩,⟨(R Z507 u73 73),(R (R (R Z1789 u3 3) u33 33) u51 51),Z2866,(R Z7115 u122 122)⟩,⟨(R (R Z908 u17 17) u50 50),Z2014,Z3443,(R Z7360 u123 123)⟩,⟨Z1143,(R u48 Z2260 48),Z3868,(R Z7650 u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7820 u122 122),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1548 96),(R (R Z2651 u50 50) u51 51),(R (R Z6839 u4 4) u68 68)⟩,⟨(R Z564 u73 73),Z1846,(R (R Z3101 u122 122) u123 123),(R Z7165 u123 123)⟩,⟨Z980,(R u112 Z2058 112),Z3517,(R Z7421 u123 123)⟩,⟨Z1195,(R u125 Z2331 125),Z6465,(R Z7671 u123 123)⟩⟩,⟨⟨(R u70 Z294 70),(R u96 Z1604 96),(R u113 Z2714 113),(R (R Z6857 u4 4) u68 68)⟩,⟨(R Z670 u73 73),Z1920,(R u125 Z3252 125),Z7250⟩,⟨(R Z1038 u68 68),Z2110,Z3639,(R Z7528 u122 122)⟩,⟨(R u96 Z1247 96),(R u112 Z2385 112),(R (R Z6751 u4 4) u68 68),Z7742⟩⟩,⟨⟨Z350,Z1723,Z2785,(R (R (R Z6876 u4 4) u68 68) u123 123)⟩,⟨Z772,(R u70 Z1963 70),Z3327,Z7323⟩,⟨Z1095,Z2180,Z3733,(R Z7609 u122 122)⟩,⟨Z1380,(R u112 Z2435 112),(R (R Z6772 u4 4) u68 68),(R (R Z7766 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7803,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u89 Z1498 89),(R u113 Z2554 113),(R (R Z6814 u4 4) u68 68)⟩,⟨(R (R Z534 u3 3) u9 9),Z1808,Z2878,(R Z7134 u122 122)⟩,⟨(R Z931 u81 81),Z2018,Z3454,Z7372⟩,⟨Z1164,(R u112 Z2275 112),Z3886,(R Z7657 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z7825 u123 123),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,(R u96 Z1558 96),Z2666,(R (R Z6843 u4 4) u68 68)⟩,⟨(R Z616 u68 68),Z1856,(R u125 Z3151 125),Z7176⟩,⟨(R Z986 u81 81),(R u112 Z2067 112),Z3524,Z7446⟩,⟨(R u32 Z1206 32),(R u125 Z2337 125),(R (R Z6734 u4 4) u68 68),Z7678⟩⟩,⟨⟨(R u70 Z298 70),(R u32 Z1642 32),(R u125 (R u113 Z2725 113) 125),(R (R (R Z6861 u4 4) u68 68) u123 123)⟩,⟨(R u70 Z702 70),Z1925,(R u48 (R u32 Z3284 32) 48),Z7266⟩,⟨Z1042,(R (R Z2135 u73 73) u121 121),Z3645,(R Z7544 u123 123)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R u112 Z2389 112),(R (R Z6756 u4 4) u68 68),(R Z7746 u123 123)⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),(R (R Z1737 u33 33) u50 50),(R (R Z2813 u51 51) u53 53),Z7046⟩,⟨(R u48 (R u32 Z793 32) 48),(R u70 Z1970 70),Z3339,Z7335⟩,⟨(R Z1121 u6 6),Z2189,Z3763,Z7619⟩,⟨(R u89 Z1398 89),(R u112 Z2472 112),(R (R (R Z6777 u4 4) u68 68) u123 123),(R Z7773 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z7808,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u125 (R u89 Z1505 89) 125),(R u113 Z2602 113),(R (R Z6820 u4 4) u68 68)⟩,⟨Z547,Z1815,Z2891,(R Z7149 u122 122)⟩,⟨Z936,Z2022,Z3495,Z7384⟩,⟨Z1178,(R u112 Z2285 112),Z5291,Z7662⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7837 u122 122),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1576 32),Z2676,(R (R Z6848 u4 4) u68 68)⟩,⟨(R (R Z639 u5 5) u9 9),(R Z1870 u68 68),(R u125 (R Z3156 u121 121) 125),Z7202⟩,⟨Z991,(R u112 Z2074 112),Z3594,Z7494⟩,⟨(R u96 Z1232 96),Z2343,(R (R Z6740 u4 4) u68 68),(R Z7683 u123 123)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u96 Z1649 96),(R (R Z2755 u50 50) u53 53),(R (R (R Z6866 u4 4) u68 68) u122 122)⟩,⟨(R u70 Z715 70),Z1953,(R u112 (R u96 Z3310 96) 112),(R Z7275 u122 122)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z2153,Z3654,Z7568⟩,⟨Z1327,(R u48 Z2411 48),(R (R Z6760 u4 4) u68 68),(R Z7751 u122 122)⟩⟩,⟨⟨(R Z404 u68 68),Z1759,Z2834,(R Z7066 u123 123)⟩,⟨(R u112 (R u96 Z819 96) 112),Z1990,Z3397,(R Z7340 u122 122)⟩,⟨(R u70 Z1131 70),Z2217,Z3823,(R Z7628 u123 123)⟩,⟨(R u32 Z1424 32),(R u112 Z2478 112),(R (R (R Z6791 u4 4) u68 68) u123 123),(R Z7780 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7789 u123 123),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u96 Z1450 96),(R u113 Z2509 113),(R (R Z6802 u4 4) u68 68)⟩,⟨Z501,Z1765,Z2839,(R Z7105 u123 123)⟩,⟨(R (R Z905 u17 17) u50 50),Z2007,Z3427,Z7357⟩,⟨Z1139,Z2230,Z3854,Z7646⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7815 u122 122) u123 123),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1533 32),(R u113 Z2617 113),(R (R Z6825 u4 4) u68 68)⟩,⟨(R Z560 u73 73),Z1821,(R u57 Z2952 57),Z7159⟩,⟨Z967,(R u48 Z2035 48),Z3503,(R Z7392 u122 122)⟩,⟨Z1189,(R u125 Z2327 125),(R (R (R Z6020 u4 4) u68 68) u122 122),Z7668⟩⟩,⟨⟨(R u70 Z287 70),(R u96 Z1601 96),(R u113 Z2708 113),(R (R (R Z6853 u4 4) u68 68) u122 122)⟩,⟨(R Z666 u73 73),(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z3210 u122 122),Z7232⟩,⟨Z1022,(R u57 Z2089 57),Z3632,Z7508⟩,⟨(R u96 Z1242 96),(R u112 Z2376 112),(R (R (R Z6746 u4 4) u68 68) u123 123),(R Z7738 u122 122)⟩⟩,⟨⟨Z347,(R u113 (R u65 Z1704 65) 113),Z2782,(R (R (R Z6872 u4 4) u68 68) u123 123)⟩,⟨Z763,(R u70 Z1959 70),Z3323,Z7308⟩,⟨(R Z1091 u81 81),Z2169,Z3668,(R Z7595 u123 123)⟩,⟨(R u89 Z1341 89),(R u112 Z2432 112),(R (R Z6769 u4 4) u68 68),(R Z7760 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7798,Z35,Z35⟩,(R u96 Z1457 96),(R u113 Z2549 113),(R (R Z6810 u4 4) u68 68)⟩,⟨(R Z509 u73 73),(R (R (R Z1791 u3 3) u33 33) u51 51),Z2867,(R Z7116 u123 123)⟩,⟨Z920,Z2015,Z3445,(R Z7367 u122 122)⟩,⟨Z1148,(R u112 Z2269 112),Z3874,Z7654⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z7821 u123 123),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,(R u96 Z1549 96),Z2660,(R (R Z6840 u4 4) u68 68)⟩,⟨(R Z591 u4 4),Z1847,(R u125 Z3134 125),(R Z7167 u122 122)⟩,⟨(R Z983 u81 81),(R u112 Z2061 112),Z3519,Z7427⟩,⟨Z1196,(R u125 Z2333 125),Z6467,Z7674⟩⟩,⟨⟨(R u70 Z295 70),(R u96 Z1605 96),(R u125 (R u113 Z2718 113) 125),(R (R Z6858 u4 4) u68 68)⟩,⟨Z671,Z1922,(R Z3262 u123 123),Z7251⟩,⟨(R Z1039 u68 68),(R Z2130 u121 121),Z3641,(R Z7536 u122 122)⟩,⟨(R u89 Z1281 89),(R u112 Z2386 112),(R (R Z6752 u4 4) u68 68),Z7743⟩⟩,⟨⟨Z351,(R (R Z1733 u33 33) u50 50),Z2786,(R (R (R Z6878 u4 4) u68 68) u122 122)⟩,⟨Z773,(R u70 Z1966 70),Z3328,(R Z7329 u122 122)⟩,⟨Z1100,(R Z2183 u122 122),Z3756,(R Z7610 u123 123)⟩,⟨(R u89 Z1388 89),(R u112 Z2436 112),(R (R Z6773 u4 4) u68 68),Z7769⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z7804,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u125 (R u89 Z1499 89) 125),(R u113 Z2555 113),(R (R (R Z6815 u4 4) u68 68) u122 122)⟩,⟨(R (R Z538 u3 3) u9 9),Z1812,Z2882,(R Z7135 u123 123)⟩,⟨(R Z932 u81 81),Z2019,Z3488,(R Z7374 u122 122)⟩,⟨Z1165,(R u112 Z2279 112),Z5194,(R Z7658 u123 123)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7827 u122 122),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1559 96),Z2667,(R (R Z6844 u4 4) u68 68)⟩,⟨(R Z617 u68 68),Z1858,(R u125 (R Z3152 u121 121) 125),Z7180⟩,⟨(R Z988 u81 81),(R u112 Z2070 112),Z3525,(R Z7471 u122 122)⟩,⟨(R u32 Z1215 32),(R u125 Z2338 125),(R (R Z6736 u4 4) u68 68),(R Z7679 u122 122)⟩⟩,⟨⟨(R u70 Z299 70),(R u96 Z1643 96),(R u113 Z2726 113),(R (R Z6863 u4 4) u68 68)⟩,⟨Z704,Z1929,(R u112 (R u96 Z3300 96) 112),Z7267⟩,⟨Z1044,Z2136,Z3647,(R Z7549 u122 122)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R u112 Z2390 112),(R (R Z6757 u4 4) u68 68),Z7748⟩⟩,⟨⟨(R u70 Z382 70),Z1749,Z2818,(R Z7050 u122 122)⟩,⟨(R u48 (R u32 Z796 32) 48),Z1971,Z3384,Z7336⟩,⟨Z1125,Z2203,Z3793,(R Z7621 u123 123)⟩,⟨(R u89 Z1400 89),(R u112 Z2473 112),(R (R Z6780 u4 4) u68 68),Z7776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z7809 u122 122),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u89 Z1509 89),(R u113 Z2604 113),(R (R Z6821 u4 4) u68 68)⟩,⟨Z555,Z1817,Z2892,Z7153⟩,⟨(R (R Z958 u17 17) u51 51),Z2024,Z3496,(R Z7385 u122 122)⟩,⟨Z1180,(R u112 Z2286 112),Z5332,Z7663⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7838 u123 123),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1578 32),Z2677,(R (R Z6849 u4 4) u68 68)⟩,⟨(R (R Z640 u5 5) u9 9),Z1871,(R u125 (R Z3157 u121 121) 125),Z7217⟩,⟨Z993,(R u112 Z2076 112),Z3613,(R Z7498 u122 122)⟩,⟨(R u96 Z1235 96),(R u48 Z2352 48),(R (R Z6741 u4 4) u68 68),(R (R Z7685 u122 122) u123 123)⟩⟩,⟨⟨Z331,(R u96 Z1652 96),Z2771,(R (R (R Z6867 u4 4) u68 68) u123 123)⟩,⟨Z720,(R u70 Z1954 70),Z3317,(R Z7276 u123 123)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z2156,Z3661,(R Z7575 u122 122)⟩,⟨(R u89 Z1335 89),(R u112 Z2428 112),(R (R (R Z6761 u4 4) u68 68) u122 122),(R Z7752 u123 123)⟩⟩,⟨⟨Z459,Z1760,Z2835,(R Z7092 u122 122)⟩,⟨(R u112 (R u96 Z822 96) 112),Z1993,Z3399,(R Z7341 u123 123)⟩,⟨(R u70 Z1133 70),Z2219,Z3824,(R (R Z7630 u122 122) u123 123)⟩,⟨(R u96 Z1440 96),(R u112 Z2481 112),(R (R Z6793 u4 4) u68 68),(R Z7784 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z7792 u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1451 96),(R u113 Z2511 113),(R (R (R Z6803 u4 4) u68 68) u122 122)⟩,⟨Z504,Z1770,Z2841,Z7108⟩,⟨(R (R Z906 u17 17) u50 50),Z2009,Z3430,Z7358⟩,⟨(R u70 Z1140 70),(R Z2238 u123 123),Z3861,Z7648⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7818,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1546 96),(R Z2626 u123 123),(R (R (R Z6826 u4 4) u68 68) u122 122)⟩,⟨(R Z561 u73 73),(R Z1843 u4 4),Z3006,(R Z7161 u123 123)⟩,⟨Z970,(R u48 Z2045 48),Z3505,(R Z7393 u123 123)⟩,⟨Z1192,Z2328,(R (R (R Z6022 u4 4) u68 68) u123 123),Z7669⟩⟩,⟨⟨(R u70 Z291 70),(R u96 Z1602 96),(R u125 (R u113 Z2712 113) 125),(R (R (R Z6854 u4 4) u68 68) u123 123)⟩,⟨(R Z667 u73 73),Z1899,(R Z3234 u61 61),(R Z7235 u122 122)⟩,⟨Z1028,(R u57 Z2095 57),Z3633,(R Z7509 u122 122)⟩,⟨(R u96 Z1244 96),(R u112 Z2377 112),(R (R Z6748 u4 4) u68 68),(R Z7739 u123 123)⟩⟩,⟨⟨Z348,(R u113 (R u65 Z1705 65) 113),Z2783,(R (R Z6874 u4 4) u68 68)⟩,⟨Z765,(R u70 Z1960 70),Z3325,(R Z7317 u122 122)⟩,⟨(R Z1093 u81 81),Z2171,Z3670,(R Z7602 u122 122)⟩,⟨(R Z1359 u122 122),(R u112 Z2433 112),(R (R Z6770 u4 4) u68 68),(R Z7763 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7799,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1466,(R u113 Z2551 113),(R (R Z6811 u4 4) u68 68)⟩,⟨(R Z510 u73 73),Z1796,Z2869,Z7130⟩,⟨Z927,Z2016,Z3446,(R Z7368 u123 123)⟩,⟨Z1160,(R u112 Z2273 112),Z3875,Z7655⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z7823,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,(R u96 Z1556 96),Z2661,(R (R Z6841 u4 4) u68 68)⟩,⟨Z594,Z1850,(R u125 Z3141 125),(R Z7168 u123 123)⟩,⟨(R Z984 u81 81),(R u112 Z2064 112),Z3521,(R Z7431 u122 122)⟩,⟨Z1197,Z2334,(R Z6481 u122 122),(R Z7675 u122 122)⟩⟩,⟨⟨(R u70 Z296 70),(R u96 Z1606 96),(R u113 Z2719 113),(R (R Z6859 u4 4) u68 68)⟩,⟨(R Z695 u6 6),Z1923,(R u48 (R u32 Z3274 32) 48),(R Z7254 u122 122)⟩,⟨(R Z1040 u68 68),(R (R Z2133 u73 73) u121 121),Z3642,(R Z7537 u123 123)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u112 Z2387 112),(R (R Z6754 u4 4) u68 68),Z7744⟩⟩,⟨⟨Z352,(R (R Z1735 u33 33) u50 50),Z2787,(R (R (R Z6879 u4 4) u68 68) u123 123)⟩,⟨Z774,(R u70 Z1968 70),Z3331,(R Z7330 u123 123)⟩,⟨Z1102,(R Z2185 u122 122),Z3758,(R Z7615 u122 122)⟩,⟨(R u89 Z1389 89),(R u112 Z2437 112),(R (R Z6774 u4 4) u68 68),Z7770⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z7805 u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u89 Z1503 89),(R u113 Z2558 113),(R (R (R Z6816 u4 4) u68 68) u123 123)⟩,⟨Z544,Z1813,Z2885,Z7145⟩,⟨(R Z933 u81 81),Z2020,Z3489,(R Z7375 u123 123)⟩,⟨Z1167,(R u112 Z2280 112),Z5286,Z7660⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7834 u122 122),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1561 96),Z2673,(R (R (R Z6845 u4 4) u68 68) u122 122)⟩,⟨Z618,(R Z1866 u68 68),(R u125 (R Z3153 u121 121) 125),(R Z7185 u122 122)⟩,⟨Z989,(R u112 Z2071 112),Z3533,(R Z7472 u123 123)⟩,⟨(R u32 Z1221 32),(R u125 Z2340 125),(R (R Z6738 u4 4) u68 68),(R Z7680 u123 123)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R u96 Z1644 96),Z2734,(R (R Z6864 u4 4) u68 68)⟩,⟨(R u70 Z706 70),Z1930,(R u112 (R u96 Z3306 96) 112),Z7272⟩,⟨(R (R Z1064 u17 17) u53 53),Z2145,Z3649,(R Z7550 u123 123)⟩,⟨Z1307,(R u48 Z2402 48),(R (R Z6758 u4 4) u68 68),Z7749⟩⟩,⟨⟨(R u70 Z383 70),Z1755,Z2819,Z7058⟩,⟨(R u48 (R u32 Z797 32) 48),Z1977,Z3385,Z7337⟩,⟨(R u70 Z1127 70),Z2204,Z3810,Z7623⟩,⟨(R Z1411 u123 123),(R u112 Z2474 112),(R (R Z6786 u4 4) u68 68),Z7777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7810 u123 123),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u125 (R u89 Z1510 89) 125),(R u113 Z2605 113),(R (R Z6822 u4 4) u68 68)⟩,⟨Z557,Z1818,(R u57 (R u49 Z2895 49) 57),Z7154⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2025,Z3498,(R Z7386 u123 123)⟩,⟨Z1181,Z2295,(R (R Z6001 u4 4) u68 68),(R Z7664 u122 122)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7840 u122 122) u123 123),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1582 32),Z2678,(R (R Z6850 u4 4) u68 68)⟩,⟨(R (R Z643 u5 5) u9 9),Z1873,(R Z3181 u61 61),(R Z7225 u123 123)⟩,⟨Z1016,Z2083,Z3614,(R Z7499 u123 123)⟩,⟨(R u96 Z1236 96),(R u48 Z2360 48),(R (R Z6742 u4 4) u68 68),Z7733⟩⟩,⟨⟨Z333,(R u96 Z1658 96),Z2774,(R (R Z6869 u4 4) u68 68)⟩,⟨Z724,Z1955,Z3319,Z7279⟩,⟨Z1082,Z2164,Z3663,(R Z7576 u123 123)⟩,⟨(R u89 Z1336 89),(R u112 Z2429 112),(R (R (R Z6762 u4 4) u68 68) u123 123),Z7755⟩⟩,⟨⟨(R Z483 u9 9),Z1761,Z2836,(R Z7093 u123 123)⟩,⟨(R u112 (R u96 Z823 96) 112),Z1996,Z3417,Z7354⟩,⟨Z1134,Z2224,Z3825,Z7643⟩,⟨(R u96 Z1444 96),(R u112 Z2487 112),(R (R Z6794 u4 4) u68 68),(R Z7785 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16150 ok16150)
