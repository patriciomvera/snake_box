import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s23340 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9298122862643030704144) (lf 1138821) (lf 1138821)) (node (lf 1071961176731410574) (lf 74772293885960) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448465) (lf 108856349179924) (lf 14027448465) (lf 14027448465)) (lf 69827377979499)) (node (node (lf 43433863553039) (lf 9372026939125384740892) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639529) (lf 141298384650278) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905995) (lf 1125991174495420454) (lf 52232909905995) (lf 52232909905995)) (lf 3211529)) (node (node (lf 50031738724379) (lf 9150548923247225389096) (lf 50031738724379) (lf 50031738724379)) (node (lf 401441) (lf 74770146295816) (lf 401441) (lf 401441)) (node (lf 1827025) (lf 1126010965704917042) (lf 1827025) (lf 1827025)) (lf 3178821)) (node (node (lf 12282355879) (lf 8855392018564662329398) (lf 12282355879) (lf 12282355879)) (node (lf 1486246157188956235) (lf 693632413443768334) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 17114718415) (lf 3539313))) (node (node (node (lf 84122371432581) (lf 7822320290746845429784) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686383) (lf 1157555955514064908) (lf 16174686383) (lf 16174686383)) (node (lf 12470512453668972429395) (lf 1126010965704917012) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 139654890217690)) (node (node (lf 1187857) (lf 7822320294045380313118) (lf 1187857) (lf 1187857)) (node (lf 67623924883483) (lf 17247649834) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956933029609626) (lf 5503336490) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3473689)) (node (node (lf 85837127663781805736230924) (lf 9371765740242601426990) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 1071931485487251464) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023663) (lf 8781541999571487998020) (lf 2023663) (lf 2023663)) (lf 3539273)) (node (node (lf 128104447402149) (lf 9298239979323086733370) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 1098956382189010958) (lf 114912724082885) (lf 114912724082885)) (lf 7852679219) (lf 3391869))) (node (node (node (lf 10403029131) (lf 6715371533333206204444) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834789) (lf 1157562552718147598) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106587207) (lf 84667898675226) (lf 48934106587207) (lf 48934106587207)) (lf 69827243729007)) (node (node (lf 221205) (lf 7895990182247599030312) (lf 221205) (lf 221205)) (node (lf 12685107381) (lf 1157552660737228868) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 111056177938474) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 14966841503) (lf 9150512897748741242926) (lf 14966841503) (lf 14966841503)) (node (lf 179225630408775) (lf 76971317035020) (lf 179225630408775) (lf 179225630408775)) (node (lf 16712016073) (lf 9076870049835984470086) (lf 16712016073) (lf 16712016073)) (lf 3424599)) (node (node (lf 1417261) (lf 9372081008709192351820) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 8781695092272004923406) (lf 43435743043599) (lf 43435743043599)) (lf 138555110105268) (lf 7379382255796850196496))) (node (node (node (lf 112710479093899) (lf 9371765730346996776988) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 141303216979988) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901717) (lf 90165456814116) (lf 8120901717) (lf 8120901717)) (lf 1056881)) (node (node (lf 14362591384) (lf 7600959370658021179432) (lf 14362591384) (lf 14362591384)) (node (lf 4228243487) (lf 141303753916498) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 1071964470836232242) (lf 17114587355) (lf 17114587355)) (lf 3391789)) (node (node (lf 95119098552453) (lf 9372062977818008420398) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 1125976880844259340) (lf 57729259970569) (lf 57729259970569)) (node (lf 16913399980) (lf 1126030756914511954) (lf 16913399980) (lf 16913399980)) (lf 3309923)) (node (node (lf 1433647) (lf 9298239994716249522262) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 909818389160312852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712130743) (lf 9297915697060171284496)))) (node (node (node (node (lf 13221568645) (lf 9372080975723843518480) (lf 13221568645) (lf 13221568645)) (node (lf 3288719405) (lf 1157559253780561928) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 130849266090004) (lf 16174948553) (lf 16174948553)) (lf 68727732002875)) (node (node (lf 1216014783430656015) (lf 7379454321087469649950) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639129) (lf 141298384912422) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694811) (lf 8781541983078813581350) (lf 67626072694811) (lf 67626072694811)) (lf 3326221)) (node (node (lf 102815008776331) (lf 9298239969427482083368) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564857) (lf 693629114908885000) (lf 1564857) (lf 1564857)) (node (lf 2105565) (lf 135247849734194) (lf 2105565) (lf 2105565)) (lf 3293509)) (node (node (lf 31338833174565) (lf 9150666024534118629430) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410282221707) (lf 7453232281387094294542) (lf 120410282221707) (lf 120410282221707)) (lf 13577380161132323209296) (lf 3342709))) (node (node (node (lf 110511187370117) (lf 7822347312344609701912) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879653521) (lf 1157509776159227918) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 135247849734164) (lf 64327135158341) (lf 64327135158341)) (lf 139654822838458)) (node (node (lf 26939175854089) (lf 9371873817837565493278) (lf 26939175854089) (lf 26939175854089)) (node (lf 104466222637210) (lf 141303753916458) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869901) (lf 135247849472042) (lf 6241869901) (lf 6241869901)) (lf 3391773)) (node (node (lf 990895282853224588) (lf 9150422825756193669166) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 178126521466949) (lf 7453367386077380771848) (lf 178126521466949) (lf 178126521466949)) (node (lf 2023591) (lf 1098986069003223108) (lf 2023591) (lf 2023591)) (lf 3293515)) (node (node (lf 101716168319113) (lf 7822347338732888768584) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713566560397) (lf 9076680867865308987406) (lf 112713566560397) (lf 112713566560397)) (lf 8255332435) (lf 3506557))) (node (node (node (lf 13624369291) (lf 7895963154052764991516) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 141298384551956) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 882790194863439898) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711701987074490430)) (node (node (lf 679963) (lf 9371729708147047514152) (lf 679963) (lf 679963)) (node (lf 12685058221) (lf 1157552660871446598) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 130849266352170) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 270365) (lf 9298113871936450363438) (lf 270365) (lf 270365)) (node (lf 14430052551) (lf 738667310205927436) (lf 14430052551) (lf 14430052551)) (node (lf 132506789159081) (lf 1071967769371230282) (lf 132506789159081) (lf 132506789159081)) (lf 3318163)) (node (node (lf 24741897609229) (lf 9298122896727891165262) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 84667898478612) (lf 61028197523471) (lf 61028197523471)) (lf 2023543) (lf 9297843639466133225488))) (node (node (node (lf 95118293049477) (lf 7896107269240841109532) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544570728486) (lf 141297579343898) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901657) (lf 1071946878650302500) (lf 8120901657) (lf 8120901657)) (lf 2105585)) (node (node (lf 1253401) (lf 9371846801737359360040) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 1157560359734657128) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 909835981346619442) (lf 17114587343) (lf 17114587343)) (lf 3506485)) (node (node (lf 94569275629700) (lf 9372080995515052818484) (lf 94569275629700) (lf 94569275629700)) (node (lf 128106595147973) (lf 1044912086343893004) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 9224480049914646020200) (lf 1957999) (lf 1957999)) (lf 3309929)) (node (node (lf 25841409253391) (lf 9372026973210245202010) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465229) (lf 1098969576328445972) (lf 5436465229) (lf 5436465229)) (lf 113643749955258445950943320) (lf 9371729694952907980816)))) (node (node (node (node (lf 882795696314450053) (lf 7600770210677578252312) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3288703017) (lf 1157509776025010188) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 107757643005972) (lf 5839167571) (lf 5839167571)) (lf 69827243630683)) (node (node (lf 113810124955787) (lf 8855193846986918133790) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622837) (lf 1157560355305472038) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139035) (lf 1071947978161930278) (lf 138003542139035) (lf 138003542139035)) (lf 3326223)) (node (node (lf 837756402579759242) (lf 9372026947921477763116) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1548465) (lf 74772293959688) (lf 1548465) (lf 1548465)) (node (lf 2105553) (lf 1108013059601662002) (lf 2105553) (lf 2105553)) (lf 3227975)) (node (node (lf 57727112241161) (lf 9372080996614564446262) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860593516682) (lf 78070828843022) (lf 119860593516682) (lf 119860593516682)) (lf 16175194345) (lf 3424633))) (node (node (node (lf 110512261177481) (lf 9298113859841822457880) (lf 110512261177481) (lf 110512261177481)) (node (lf 63225610018867) (lf 1157532865903755278) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135043605) (lf 1108019656671526932) (lf 64327135043605) (lf 64327135043605)) (lf 14020102025499227422780)) (node (node (lf 82209907429036952849055752) (lf 9298239963929923944478) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124077) (lf 10805198898) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 1126007667169984554) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 10551960982613844549658) (lf 7822320302841473335342) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 117111747289221) (lf 1044909887320637448) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642313) (lf 9002920943954426413126) (lf 66528037642313) (lf 66528037642313)) (lf 3457359)) (node (node (lf 8560118009301034123428) (lf 8855392028460266979400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832738501) (lf 909805195557945358) (lf 14832738501) (lf 14832738501)) (lf 68727597867093) (lf 3408255))) (node (node (node (lf 42333143965709) (lf 7822203199355556839452) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460773) (lf 10804936724) (lf 134702859460773) (lf 134702859460773)) (node (lf 16577667287) (lf 1044919782925287450) (lf 16577667287) (lf 16577667287)) (lf 140204578824415)) (node (node (lf 29139004497941) (lf 8855256902879259574312) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091053) (lf 1157562556476244038) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 1108013059601661994) (lf 6376054863) (lf 6376054863)) (lf 3457321)) (node (node (lf 1319069) (lf 9298122879135705120814) (lf 1319069) (lf 1319069)) (node (lf 44535120453701) (lf 76971317215244) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960491) (lf 8781695125257353756746) (lf 7449960491) (lf 7449960491)) (lf 3473761)) (node (node (lf 97318390243469) (lf 9298239990318203011150) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 90165456699412) (lf 114912858267791) (lf 114912858267791)) (lf 66528440148023) (lf 7822122127965194256400))) (node (node (node (lf 6346382602072256233604) (lf 9298086840443081441308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974287311014) (lf 1157555956453589018) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384921) (lf 91264968376358) (lf 14564384921) (lf 14564384921)) (lf 3350935)) (node (node (lf 12416393353) (lf 9150512894450206359592) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 1157562559160598638) (lf 12819226783) (lf 12819226783)) (node (lf 778329) (lf 1098987168514752562) (lf 778329) (lf 778329)) (lf 3391803)) (node (node (lf 30239724216359) (lf 7600959378354602573878) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 1125976880844521484) (lf 119310502109321) (lf 119310502109321)) (lf 69826572574767) (lf 3309935)) (node (node (lf 61026049777679) (lf 9372081032898448162936) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965261) (lf 107756703268884) (lf 7583965261) (lf 7583965261)) (lf 113643749955257345633878072) (lf 7822320286348798918672)))) (node (node (node (node (lf 40134926016521) (lf 8855220865286147522584) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703081) (lf 141296639754252) (lf 7583703081) (lf 7583703081)) (node (lf 63228026216531) (lf 1098987168514752532) (lf 63228026216531) (lf 63228026216531)) (lf 67627146502203)) (node (node (lf 927828394321764490) (lf 9371729702649489375262) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34638576115755) (lf 17247387690) (lf 34638576115755) (lf 34638576115755)) (node (lf 138003407790235) (lf 9076870032243798425638) (lf 138003407790235) (lf 138003407790235)) (lf 3490065)) (node (node (lf 981886983952621706) (lf 7600878309163263246382) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105521) (lf 891787497708077064) (lf 2105521) (lf 2105521)) (node (lf 1958121) (lf 1126030756914511922) (lf 1958121) (lf 1958121)) (lf 3375433)) (node (node (lf 89464347826477860678565896) (lf 9371873833230728282170) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 42336231399437) (lf 909805195020877838) (lf 42336231399437) (lf 42336231399437)) (lf 9445818464106941382832) (lf 3187075))) (node (node (node (lf 900812294115631236) (lf 9372080980121890029592) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 63225878470707) (lf 1157552657113350158) (lf 63225878470707) (lf 63225878470707)) (node (lf 120960776315076) (lf 84665751126042) (lf 120960776315076) (lf 120960776315076)) (lf 16980598973)) (node (node (lf 7674566190327676371080) (lf 6862972514117985091624) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107765) (lf 141303753916466) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 1071965570347876394) (lf 14832853197) (lf 14832853197)) (lf 3178789)) (node (node (lf 12819095707) (lf 9371846805035894243374) (lf 12819095707) (lf 12819095707)) (node (lf 116561924366468) (lf 1125974681821265928) (lf 116561924366468) (lf 116561924366468)) (node (lf 1621361844068098120) (lf 1098987168514850886) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3424597)) (node (node (lf 10994736881380318609451) (lf 9298239987019668127816) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 44535523139655) (lf 1071934784022396942) (lf 44535523139655) (lf 44535523139655)) (lf 13724918087124272185396) (lf 3539327))) (node (node (node (lf 1207006484530167821) (lf 7600878299267658596380) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 134152768102564) (lf 141300532297748) (lf 134152768102564) (lf 134152768102564)) (node (lf 5973401685) (lf 747687703600218148) (lf 5973401685) (lf 5973401685)) (lf 2105473)) (node (node (lf 12282224793) (lf 7379535391378320605224) (lf 12282224793) (lf 12282224793)) (node (lf 4228341791) (lf 1157562556744679498) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 891820483057057842) (lf 6375989279) (lf 6375989279)) (lf 3195179)) (node (node (lf 160531650773029) (lf 9371927869829187059758) (lf 160531650773029) (lf 160531650773029)) (node (lf 57730333745223) (lf 76971317280780) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980517037) (lf 1108013059601662034) (lf 16980517037) (lf 16980517037)) (lf 3162467)) (node (node (lf 12684992677) (lf 9298239993616737894484) (lf 12684992677) (lf 12684992677)) (node (lf 122609439662223) (lf 91262283989012) (lf 122609439662223) (lf 122609439662223)) (lf 13798732086666477846614) (lf 7379454313390888255504))) (node (node (node (lf 7527046286980976582788) (lf 9371900838335818137628) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825639465) (lf 1157559255659610148) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 891803990382493734) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 1269787) (lf 8855392010868080934952) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 7231763262812585050120) (lf 516145) (lf 516145)) (node (lf 663585) (lf 1044946171204288562) (lf 663585) (lf 663585)) (lf 3473729)) (node (node (lf 161631833538599) (lf 7822347328837284118582) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262142083443769480) (lf 78070828662798) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13503584176538449985582) (lf 3441009)) (node (node (lf 131404458745999) (lf 141296371138568) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965201) (lf 134148203560980) (lf 7583965201) (lf 7583965201)) (lf 136905641107641) (lf 9150512881256066826256))))) (node (node (node (node (node (lf 1130628) (lf 9298239956233342550032) (lf 1130628) (lf 1130628)) (node (lf 8781505959783715618958) (lf 74775448403976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 111055640870932) (lf 14027432137) (lf 14027432137)) (lf 69827377979483)) (node (node (lf 43433863667727) (lf 9372062967922403770396) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639513) (lf 1157532867514368038) (lf 8120639513) (lf 8120639513)) (node (lf 52232909840411) (lf 882796791933206566) (lf 52232909840411) (lf 52232909840411)) (lf 3293449)) (node (node (lf 50031738740763) (lf 9298122875837170237480) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056817) (lf 74772293779464) (lf 1056817) (lf 1056817)) (node (lf 2105567) (lf 127550328815666) (lf 2105567) (lf 2105567)) (lf 3195205)) (node (node (lf 100067236446375) (lf 9298113876334496874550) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486246157188972619) (lf 8559982882616152113166) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16040714415) (lf 3178869))) (node (node (node (lf 92918464454789) (lf 7896107267041817853976) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686313) (lf 1157559254048997388) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 127550328815636) (lf 1744981) (lf 1744981)) (lf 139654890217658)) (node (node (lf 9346855575561) (lf 8855337962174994251806) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558541550665754) (lf 141302814277674) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820175514) (lf 127550328553514) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3490073)) (node (node (lf 103914386186381) (lf 7600896323561772761134) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459212463857270853) (lf 1098953083654127624) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1958087) (lf 909834882371895364) (lf 1958087) (lf 1958087)) (lf 3162443)) (node (node (lf 101716168335497) (lf 9372026955618059157562) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432139) (lf 1107963581577969678) (lf 14027432139) (lf 14027432139)) (lf 8255365235) (lf 3416479))) (node (node (node (lf 13624254603) (lf 7379454319987958022172) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 141297579147284) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 1071941381091901466) (lf 65426915254343) (lf 65426915254343)) (lf 69827243728991)) (node (node (lf 417813) (lf 8855220874082240544808) (lf 417813) (lf 417813)) (node (lf 12685107373) (lf 1157555959272161348) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 1071967769371164714) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 122608365592719) (lf 9298086850338686091310) (lf 122608365592719) (lf 122608365592719)) (node (lf 179226167279687) (lf 1098955282677137420) (lf 179226167279687) (lf 179226167279687)) (node (lf 16712016041) (lf 9224444002425929318470) (lf 16712016041) (lf 16712016041)) (lf 3359067)) (node (node (lf 26941055131685) (lf 8855392031758801862734) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028197556239) (lf 9076842997451894620174) (lf 61028197556239) (lf 61028197556239)) (lf 1135043461982617780) (lf 7600743184681767469072))) (node (node (node (lf 86321394720901) (lf 9371783744745506291740) (lf 86321394720901) (lf 86321394720901)) (node (lf 34638307680295) (lf 141303619682324) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 1107975676205875236) (lf 5973385241) (lf 5973385241)) (lf 2105599)) (node (node (lf 117659959279768) (lf 7896107275837910876200) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341871) (lf 141304022384722) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 1098986069003108402) (lf 14967070879) (lf 14967070879)) (lf 3457325)) (node (node (lf 99517145063557) (lf 9372080992216517935150) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877768) (lf 882782498282045452) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16107798700) (lf 1108019656671526994) (lf 16107798700) (lf 16107798700)) (lf 3342691)) (node (node (lf 26941189349415) (lf 9372026971011221946454) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 91264968343572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144050661371592886) (lf 9371702673355143708688)))) (node (node (node (node (lf 11074117765) (lf 7822122132363240767512) (lf 11074117765) (lf 11074117765)) (node (lf 3288719401) (lf 1157560353292206088) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 134148203626516) (lf 14027399313) (lf 14027399313)) (lf 68727731871803)) (node (node (lf 1216014783430770703) (lf 7600815249972386922526) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622839) (lf 1157552658723962918) (lf 16711622839) (lf 16711622839)) (node (lf 67626072629275) (lf 909818389697478694) (lf 67626072629275) (lf 67626072629275)) (lf 3211535)) (node (node (lf 120407194820747) (lf 9372026945722454507560) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564849) (lf 8559982879317617229832) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 137447141425202) (lf 1777873) (lf 1777873)) (lf 3342661)) (node (node (lf 22542605918217) (lf 9298239977124063477814) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860593524939) (lf 747675608972312590) (lf 119860593524939) (lf 119860593524939)) (lf 13577380161132323012656) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 8855364980474223640600) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174686377) (lf 1157516373229092878) (lf 16174686377) (lf 16174686377)) (node (lf 46734814781461) (lf 137447141425172) (lf 46734814781461) (lf 46734814781461)) (lf 2072701)) (node (node (lf 82209907356971112272592904) (lf 9298122870339612098590) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 137451705696443) (lf 141304022384682) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869853) (lf 137447141163050) (lf 6241869853) (lf 6241869853)) (lf 3473693)) (node (node (lf 1302559) (lf 9297996778346138517550) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 882780299258789896) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630375) (lf 1107993268392181828) (lf 1630375) (lf 1630375)) (lf 3342667)) (node (node (lf 128105521160357) (lf 8855365006862502707272) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738507) (lf 891790797048430606) (lf 14832738507) (lf 14832738507)) (lf 8255332403) (lf 3539325))) (node (node (node (lf 909811796654784651) (lf 9297915703657241051164) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 93091568025198314593337364) (lf 2818842644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856315822162) (lf 891797394118197274) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 140204578889967)) (node (node (lf 679987) (lf 6863008542915004121128) (lf 679987) (lf 679987)) (node (lf 12685058205) (lf 1157555959406379078) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 134148203888682) (lf 6376087639) (lf 6376087639)) (lf 3309863)) (node (node (lf 270361) (lf 9371900848231422787630) (lf 270361) (lf 270361)) (node (lf 14430101703) (lf 747674506776330252) (lf 14430101703) (lf 14430101703)) (node (lf 1117024664621220008) (lf 1098989367538106442) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3375457)) (node (node (lf 33538124898317) (lf 9371909873022863589454) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 90162772344852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528440377431) (lf 6198808649475800924176))) (node (node (node (lf 112710479093893) (lf 8855337961075482624028) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639143) (lf 1157536165243994138) (lf 12416639143) (lf 12416639143)) (node (lf 14564384981) (lf 1125990074984054820) (lf 14564384981) (lf 14564384981)) (lf 3219847)) (node (node (lf 10330573028833030774804) (lf 7822347321140702724136) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17114325179) (lf 1157562558757945448) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 108857154650162) (lf 14966972575) (lf 14966972575)) (lf 3359031)) (node (node (lf 98967322140804) (lf 7600896327959819272246) (lf 98967322140804) (lf 98967322140804)) (node (lf 110514274869385) (lf 1071933684510769164) (lf 110514274869385) (lf 110514274869385)) (lf 62129856929871) (lf 3211631)) (node (node (lf 61026049810471) (lf 9372081016405773746266) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465225) (lf 1107976775717404692) (lf 5436465225) (lf 5436465225)) (lf 113643749955258445950943288) (lf 9297978747454954586128)))) (node (node (node (node (lf 1122313) (lf 8855193843688383250456) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 738678858970333196) (lf 3288702993) (lf 3288702993)) (node (lf 63228026200147) (lf 909835981346619412) (lf 63228026200147) (lf 63228026200147)) (lf 69827243630651)) (node (node (lf 113811198697611) (lf 9297915704756752678942) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416524441) (lf 1157562554328760358) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356811) (lf 1098969576328806438) (lf 138003676356811) (lf 138003676356811)) (lf 3408145)) (node (node (lf 981871590655615114) (lf 9372080991117006307372) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2105533) (lf 1044909887320309768) (lf 2105533) (lf 2105533)) (node (lf 9445732885817342951584) (lf 1126027458379579442) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260743)) (node (node (lf 57727112224777) (lf 9371846811632964010042) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1107963581577904142) (lf 1679437) (lf 1679437)) (lf 16175194289) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 8855401009271242670104) (lf 110512261243017) (lf 110512261243017)) (node (lf 3959857203) (lf 1157533965415399438) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632852) (lf 1126034055449444372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020102025498824769596)) (node (node (lf 79724190736521) (lf 9372026940224896368670) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107771) (lf 141302814277682) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 909835981346619434) (lf 6241755165) (lf 6241755165)) (lf 3408159)) (node (node (lf 86441664369572614550798350) (lf 8855337970971087274030) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 116561924391109) (lf 1071931485487513608) (lf 116561924391109) (lf 116561924391109)) (node (lf 66528037642281) (lf 9076707920249398837318) (lf 66528037642281) (lf 66528037642281)) (lf 3162451)) (node (node (lf 8560118009301034123400) (lf 9298113886230101524552) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13758931085) (lf 8560199055398266290190) (lf 13758931085) (lf 13758931085)) (lf 68727597867061) (lf 3441023))) (node (node (node (lf 1206988891270283277) (lf 8855220867485170778140) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 103366442524836) (lf 8657453076) (lf 103366442524836) (lf 103366442524836)) (node (lf 14967038151) (lf 1071941381092163610) (lf 14967038151) (lf 14967038151)) (lf 140204578824383)) (node (node (lf 46731190542357) (lf 9150404808059149271080) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091037) (lf 1157552661139882058) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 1126027458379579434) (lf 8523604055) (lf 8523604055)) (lf 3506473)) (node (node (lf 1319065) (lf 9371909855430677545006) (lf 1319065) (lf 1319065)) (node (lf 48933166964805) (lf 882782497342373900) (lf 48933166964805) (lf 48933166964805)) (node (lf 8255266891) (lf 9076870052035007725642) (lf 8255266891) (lf 8255266891)) (lf 3490145)) (node (node (lf 11879686309) (lf 9372026966613175435342) (lf 11879686309) (lf 11879686309)) (node (lf 113813078204559) (lf 1044925280483049492) (lf 113813078204559) (lf 113813078204559)) (lf 69826975260727) (lf 8855139796094808195088))) (node (node (node (lf 7527046280383705464964) (lf 9371873816738053865500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825655849) (lf 1157562553523453978) (lf 3825655849) (lf 3825655849)) (node (lf 14564368585) (lf 1044926379994726438) (lf 14564368585) (lf 14564368585)) (lf 3416479)) (node (node (lf 14563877001) (lf 9298086847040151207976) (lf 14563877001) (lf 14563877001)) (node (lf 17114325167) (lf 1157562559697469558) (lf 17114325167) (lf 17114325167)) (node (lf 778273) (lf 1107994367903711282) (lf 778273) (lf 778273)) (lf 3350935)) (node (node (lf 1324087980348211239) (lf 8855337975369133785142) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595131529) (lf 78068681179150) (lf 128106595131529) (lf 128106595131529)) (lf 62129856700463) (lf 3342703)) (node (node (lf 97318524477583) (lf 141302814277665) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 111055640805396) (lf 5436448785) (lf 5436448785)) (lf 136905775554793) (lf 7896107262643771342864)))) (node (node (node (node (lf 40134926082057) (lf 8855256894083166552088) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 76969169657868) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 1107994367903711252) (lf 6107619411) (lf 6107619411)) (lf 114248139091603013227069530)) (node (node (lf 927837190414786698) (lf 7822239229252087496734) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 32439015923739) (lf 141300398063658) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967399051466) (lf 107756703334442) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3522833)) (node (node (lf 15944730714125) (lf 7822239238048180518958) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105505) (lf 909801896485994504) (lf 2105505) (lf 2105505)) (node (lf 2023657) (lf 1108019656671526962) (lf 2023657) (lf 2023657)) (lf 3424585)) (node (node (lf 97318121824421) (lf 8855419042361449857082) (lf 97318121824421) (lf 97318121824421)) (node (lf 51132458688525) (lf 78070828908558) (lf 51132458688525) (lf 51132458688525)) (lf 7986913395) (lf 3219847))) (node (node (node (lf 900812294652502148) (lf 7600770212876601507868) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7717969971) (lf 1157555955648282638) (lf 7717969971) (lf 7717969971)) (node (lf 134155184308437) (lf 84667898609690) (lf 134155184308437) (lf 134155184308437)) (lf 16980549821)) (node (node (lf 7674638256168252850316) (lf 7379481348182792060968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 141304022384690) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 1098987168514752554) (lf 16980353243) (lf 16980353243)) (lf 3195173)) (node (node (lf 14966579355) (lf 7896134300734210031662) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 639588116256112652) (lf 1630279) (lf 1630279)) (node (lf 1621357445551554600) (lf 1107994367903809606) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3490133)) (node (node (lf 1342130966160048171) (lf 9372026963314640552008) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 61028331806791) (lf 1098956382189273102) (lf 61028331806791) (lf 61028331806791)) (lf 136905641074869) (lf 5756068777307456864272))) (node (node (node (lf 95117487743115) (lf 7822239228152575868956) (lf 95117487743115) (lf 95117487743115)) (node (lf 134153036538020) (lf 10805198868) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973401673) (lf 90163309264932) (lf 5973401673) (lf 5973401673)) (lf 1056895)) (node (node (lf 14429708441) (lf 8855274917277769089064) (lf 14429708441) (lf 14429708441)) (node (lf 4228309039) (lf 141302814277714) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 909834881834975282) (lf 8523603999) (lf 8523603999)) (lf 3244331)) (node (node (lf 160532187643941) (lf 9150666020136072118318) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259986953) (lf 1071933684510507020) (lf 57729259986953) (lf 57729259986953)) (node (lf 16174915757) (lf 1126027458379579474) (lf 16174915757) (lf 16174915757)) (lf 3195235)) (node (node (lf 11611185293) (lf 9372026969911710318676) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297862) (lf 91262820859924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13798732086116386258998) (lf 7600815242275805528080))) (node (node (node (lf 1171471) (lf 8855401011470265925660) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 1157560355171254308) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 909818389160411174) (lf 14564270233) (lf 14564270233)) (lf 3547567)) (node (node (lf 32437673631771) (lf 9298113868637915480104) (lf 32437673631771) (lf 32437673631771)) (node (lf 516129) (lf 639585919380340744) (lf 516129) (lf 516129)) (node (lf 106390194915959185433296928) (lf 1071967769371164722) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506497)) (node (node (lf 100617059377319) (lf 7896134305132256542774) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443753096) (lf 1071934784021889038) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17114734831) (lf 3457393)) (node (node (lf 855780697969049742) (lf 141296371384328) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 135247849406484) (lf 14027448525) (lf 14027448525)) (lf 9445854497302812229816) (lf 9298086833846011674640))))) (node (node (node (node (node (lf 9463472261) (lf 9372026932528314974224) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664227982) (lf 1157552656710696968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948557) (lf 5503336468) (lf 16174948557) (lf 16174948557)) (lf 69827377979451)) (node (node (lf 1215997190170869775) (lf 9372080982320913285148) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416639157) (lf 1157533967026012198) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694859) (lf 9002893904764476096550) (lf 67626072694859) (lf 67626072694859)) (lf 3326217)) (node (node (lf 102814874558603) (lf 9371909852132142661672) (lf 102814874558603) (lf 102814874558603)) (node (lf 96718788214909369626001440) (lf 1098953083653881864) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810649) (lf 130849266352178) (lf 1810649) (lf 1810649)) (lf 3227973)) (node (node (lf 1384489) (lf 9371900852629469298742) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 9076491716680959082510) (lf 120410416455883) (lf 120410416455883)) (lf 1144046262788145326) (lf 3277173))) (node (node (node (lf 110510650499205) (lf 8855337958876459368472) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686289) (lf 1157562552583929868) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369477) (lf 130849266352148) (lf 48933972369477) (lf 48933972369477)) (lf 1144052860663316666)) (node (node (lf 26939175854093) (lf 8855364983772758523934) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001394393243) (lf 141303216980010) (lf 138001394393243) (lf 138001394393243)) (node (lf 1126021967331803290) (lf 130849266090026) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522841)) (node (node (lf 990895282853224602) (lf 8043618181331607306286) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 178125984563269) (lf 1107960283043086344) (lf 178125984563269) (lf 178125984563269)) (node (lf 1958055) (lf 1044942872669470788) (lf 1958055) (lf 1958055)) (lf 3195211)) (node (node (lf 128104447402121) (lf 9372062984415078187066) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793849541) (lf 1125977980355887118) (lf 121509793849541) (lf 121509793849541)) (lf 7986896979) (lf 3441021))) (node (node (node (lf 10403045515) (lf 7600815248872875294748) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412517) (lf 141298250317844) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232641470535) (lf 1107970178647736346) (lf 52232641470535) (lf 52232641470535)) (lf 115457138711704186634616894)) (node (node (lf 679957) (lf 9150368779262130241576) (lf 679957) (lf 679957)) (node (lf 12685107357) (lf 1157559257807093828) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 1126010965704917034) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 8191210140627843104910) (lf 9371873826633658515502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167328839) (lf 693631313932140556) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638012073) (lf 9224480031222948347974) (lf 15638012073) (lf 15638012073)) (lf 3473755)) (node (node (lf 26941055131661) (lf 8855401038958056620110) (lf 26941055131661) (lf 26941055131661)) (node (lf 61029271330887) (lf 9076870019049658892302) (lf 61029271330887) (lf 61029271330887)) (lf 136355885252788) (lf 7822104113566684741648))) (node (node (node (lf 112710479126669) (lf 7600959364060951412764) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258023) (lf 1157516374034399258) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901705) (lf 9002902910864219226148) (lf 8120901705) (lf 8120901705)) (lf 2105597)) (node (node (lf 14362787992) (lf 8855337967672552390696) (lf 14362787992) (lf 14362787992)) (node (lf 12819325111) (lf 1157555961688080488) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 1107993268392067122) (lf 14967038159) (lf 14967038159)) (lf 3391797)) (node (node (lf 99517413499013) (lf 9371765743541136310324) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485861384) (lf 891789697536802828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16913105068) (lf 1126034055449444434) (lf 16913105068) (lf 16913105068)) (lf 3178857)) (node (node (lf 61026184060967) (lf 9372062999808240975958) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092016033906830) (lf 1044926379994693652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2039929) (lf 7379481334988652527632)))) (node (node (node (node (lf 13221601413) (lf 8855139800492854706200) (lf 13221601413) (lf 13221601413)) (node (lf 3288719377) (lf 1157503178955145228) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 135247849472020) (lf 16174948497) (lf 16174948497)) (lf 69827243696219)) (node (node (lf 96216999387275) (lf 7822176178857304195102) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622761) (lf 1157555957258895398) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 9076707902657212792870) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244303)) (node (node (lf 120409073901723) (lf 9372062974519473537064) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 747672310437429256) (lf 2105535) (lf 2105535)) (node (lf 2105561) (lf 1071984262045827122) (lf 2105561) (lf 2105561)) (lf 3162439)) (node (node (lf 57727112241189) (lf 9372026953419035902006) (lf 57727112241189) (lf 57727112241189)) (node (lf 113263389532298) (lf 9076545759876487626766) (lf 113263389532298) (lf 113263389532298)) (lf 111225898279995991730552880) (lf 3277175))) (node (node (node (lf 92919001391241) (lf 7896161310237346398232) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686353) (lf 141296773971982) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158293) (lf 1099005860212703252) (lf 64327135158293) (lf 64327135158293)) (lf 14020102025499227619420)) (node (node (lf 82209907429036952849072140) (lf 9371909846634584522782) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1126004373065261210) (lf 107756703334433) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820749) (lf 107757643005994) (lf 6241820749) (lf 6241820749)) (lf 3490077)) (node (node (lf 10551816850933027127310) (lf 9371783754641110941742) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 112713432342661) (lf 891787498513547272) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365787725990) (lf 1126007667170099268) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3391821)) (node (node (lf 128104447385737) (lf 9298086864632337252424) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980237) (lf 8560181040999756775438) (lf 13758980237) (lf 13758980237)) (lf 7718199347) (lf 3359103))) (node (node (node (lf 1155085) (lf 9371702679952213475356) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 17247322132) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856315822150) (lf 8560181047596826542106) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 140204578889951)) (node (node (lf 3557007381) (lf 7379517376979811090472) (lf 3557007381) (lf 3557007381)) (node (lf 16980091061) (lf 1157559257941311558) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 135247849734186) (lf 6376087631) (lf 6376087631)) (lf 3326247)) (node (node (lf 270353) (lf 8855401021365870575662) (lf 270353) (lf 270353)) (node (lf 117661570236615) (lf 747674509460684812) (lf 117661570236615) (lf 117661570236615)) (node (lf 8255299691) (lf 1107996566927065162) (lf 8255299691) (lf 8255299691)) (lf 3408225)) (node (node (lf 90671650296583557193433100) (lf 9371927887421373104206) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929432590) (lf 90163309215764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69827109511255) (lf 7379400270195359711248))) (node (node (node (lf 112711552835717) (lf 9298059818845317169180) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292327) (lf 141297579606042) (lf 12819292327) (lf 12819292327)) (node (lf 14564384969) (lf 91262820892710) (lf 14564384969) (lf 14564384969)) (lf 3252619)) (node (node (lf 10330573028833030774792) (lf 7896134297435675148328) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 1157559260625666158) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 1044943972181000242) (lf 17114587295) (lf 17114587295)) (lf 3424567)) (node (node (lf 98967590576260) (lf 8855274924974350483510) (lf 98967590576260) (lf 98967590576260)) (node (lf 128106595147913) (lf 1098955282677645324) (lf 128106595147913) (lf 128106595147913)) (lf 62129856929839) (lf 3244399)) (node (node (lf 34637770743823) (lf 9372063014101892137072) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965263) (lf 1125991174495322132) (lf 7583965263) (lf 7583965263)) (lf 113643749955258445950812216) (lf 9371765723749927010320)))) (node (node (node (node (lf 22541666230281) (lf 9297915701458217795608) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703085) (lf 1157515273583230988) (lf 7583703085) (lf 7583703085)) (node (lf 6107603027) (lf 108857154650132) (lf 6107603027) (lf 6107603027)) (lf 69827243499579)) (node (node (lf 113811198828687) (lf 7379481342685233922078) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622809) (lf 3355787297) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 1107976775717765158) (lf 122610245001371) (lf 122610245001371)) (lf 3440913)) (node (node (lf 981886983952629915) (lf 7600869301964008489006) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515697) (lf 1125974681820938248) (lf 1515697) (lf 1515697)) (node (lf 942187) (lf 1099009158747635762) (lf 942187) (lf 942187)) (lf 3293511)) (node (node (lf 89462576903014139050622984) (lf 8043708259921224646714) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535388921925) (lf 882783596854001678) (lf 44535388921925) (lf 44535388921925)) (lf 16175145137) (lf 3473785))) (node (node (node (lf 756688309946753156) (lf 9298239960631389061144) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7717953587) (lf 1157536164438687758) (lf 7717953587) (lf 7717953587)) (node (lf 134704738771141) (lf 1126035154961088532) (lf 134704738771141) (lf 134704738771141)) (lf 16980599029)) (node (node (lf 97316511015053) (lf 9372080983420424912926) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074925) (lf 141303216980018) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 108857154650154) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 10551960982613844549646) (lf 9150485876150976970798) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 112163609419908) (lf 1098953083654389768) (lf 112163609419908) (lf 112163609419908)) (node (lf 62129453998121) (lf 9224281872839343685702) (lf 62129453998121) (lf 62129453998121)) (lf 3277139)) (node (node (lf 8560118009301034107016) (lf 8855401035659521736776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8117504253868195217548) (lf 9076707889463073259534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 66528305913909) (lf 3473791))) (node (node (node (lf 1207006483456327693) (lf 9297942725255005323292) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1098981675520925860) (lf 17247387668) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1108007568621101254) (lf 1107970178647998490) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445881521099733975230)) (node (node (lf 46732801155093) (lf 9297978760649094119464) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 1157555959674814538) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 1126030756914511914) (lf 6376054815) (lf 6376054815)) (lf 3522857)) (node (node (lf 1319057) (lf 8855419035764380090414) (lf 1319057) (lf 1319057)) (node (lf 57729259987013) (lf 891789696731332620) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266859) (lf 9224444004624952574026) (lf 8255266859) (lf 8255266859)) (lf 3514795)) (node (node (lf 11879686285) (lf 9372081009808703979598) (lf 11879686285) (lf 11879686285)) (node (lf 122609439694991) (lf 1098968476816801812) (lf 122609439694991) (lf 122609439694991)) (lf 65428660084791) (lf 6198817656675055681552))) (node (node (node (lf 7527046286980976582794) (lf 7896161312436369653788) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3825655833) (lf 141298250432548) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 1107976775717437478) (lf 16711885013) (lf 16711885013)) (lf 3449251)) (node (node (lf 14564139161) (lf 9371873823335123632168) (lf 14564139161) (lf 14564139161)) (node (lf 17114325151) (lf 630578717978099720) (lf 17114325151) (lf 17114325151)) (node (lf 761937) (lf 1126008766681628722) (lf 761937) (lf 761937)) (lf 3408193)) (node (node (lf 161631296618535) (lf 9150485880549023481910) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262142083443769540) (lf 882783596853755918) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69826438094895) (lf 3375473)) (node (node (lf 131403519221903) (lf 1157502079175065608) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965257) (lf 5503270932) (lf 7583965257) (lf 7583965257)) (lf 136905775554777) (lf 8855337954478412857360)))) (node (node (node (node (lf 1188989886728896521) (lf 9371765728147973521432) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702701) (lf 76974471397388) (lf 11879702701) (lf 11879702701)) (node (lf 7718232147) (lf 1126008766681628692) (lf 7718232147) (lf 7718232147)) (lf 114248139087094465260372026)) (node (node (lf 927837191354318991) (lf 9371783745845017919518) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67623924949035) (lf 141300532297770) (lf 67623924949035) (lf 67623924949035)) (node (lf 999920078253801626) (lf 108856349179946) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408153)) (node (node (lf 85837127663781805736280084) (lf 7896026214343152943150) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9445588753034933305504) (lf 74772294025224) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1908935) (lf 1126034055449444402) (lf 1908935) (lf 1908935)) (lf 3457353)) (node (node (lf 101716168335525) (lf 9298140900131284402234) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458639373) (lf 1044913185855258638) (lf 51132458639373) (lf 51132458639373)) (lf 8255348851) (lf 3244411))) (node (node (node (lf 900812294652559497) (lf 9297870667660967264284) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7718002739) (lf 1157559254183215118) (lf 7718002739) (lf 7718002739)) (node (lf 1098999269854716100) (lf 882790193923768346) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9445872513900345000124)) (node (node (lf 7674638256168252850312) (lf 7600842277067709333544) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 1157533969039278148) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 1107994367903711274) (lf 14832853149) (lf 14832853149)) (lf 3227941)) (node (node (lf 122606218076303) (lf 8043708253324154880046) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834058006599) (lf 639588118403596300) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598065704) (lf 1126008766681727046) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3539285)) (node (node (lf 1342130966965354539) (lf 9372062992111659581512) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535523106831) (lf 1107963581578231822) (lf 44535523106831) (lf 44535523106831)) (lf 139104664330421) (lf 5829855753602429288464))) (node (node (node (lf 112709673787531) (lf 8855256896282189807644) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675520925860) (lf 17247649812) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901719) (lf 891802890870865956) (lf 8120901719) (lf 8120901719)) (lf 1056893)) (node (node (lf 14429905049) (lf 9150422822457658785832) (lf 14429905049) (lf 14429905049)) (node (lf 4228309023) (lf 141303216980050) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 107757643006002) (lf 14967070935) (lf 14967070935)) (lf 3309867)) (node (node (lf 160532187676709) (lf 9298239972726016966702) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729796874309) (lf 1098955282677383180) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980222125) (lf 1099009158747635794) (lf 16980222125) (lf 16980222125)) (lf 3228003)) (node (node (lf 12684992653) (lf 9372081013107238862932) (lf 12684992653) (lf 12684992653)) (node (lf 8191291231262545068174) (lf 882796790993436692) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114800375) (lf 7895963147455695224848))) (node (node (node (lf 25840603766799) (lf 9371927859933582409756) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639541) (lf 91270269976614) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 91264968441894) (lf 16711884953) (lf 16711884953)) (lf 3383707)) (node (node (lf 50029859676187) (lf 9371900844932887904296) (lf 50029859676187) (lf 50029859676187)) (node (lf 466993) (lf 9076437670186895654920) (lf 466993) (lf 466993)) (node (lf 1827037) (lf 1098989367538040882) (lf 1827037) (lf 1827037)) (lf 3522881)) (node (node (lf 11745435815) (lf 9298086854736732602422) (lf 11745435815) (lf 11745435815)) (node (lf 1663051) (lf 1098956382188765198) (lf 1663051) (lf 1663051)) (lf 16175194319) (lf 3482023)) (node (node (lf 1071961176731410598) (lf 1157532865501102088) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448521) (lf 137447141097492) (lf 14027448521) (lf 14027448521)) (lf 9445854497302006923448) (lf 8855391997673941401616))))) (node (node (node (node (node (lf 11074084997) (lf 9372062961325334003728) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 1157555955245629448) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 127550328553492) (lf 14027432081) (lf 14027432081)) (lf 68727732002907)) (node (node (lf 1216014782356914191) (lf 6420223629252828135454) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639145) (lf 1157536166049300518) (lf 12416639145) (lf 12416639145)) (node (lf 50033349713947) (lf 891803991187963942) (lf 50033349713947) (lf 50033349713947)) (lf 3293453)) (node (node (lf 120409073885339) (lf 9371927866530652176424) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 7305604282303086018568) (lf 1564861) (lf 1564861)) (node (lf 1810641) (lf 134148203888690) (lf 1810641) (lf 1810641)) (lf 3260741)) (node (node (lf 26940786663461) (lf 8855401025763917086774) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455051) (lf 747675606287958030) (lf 113813212455051) (lf 113813212455051)) (lf 1974385) (lf 3309941))) (node (node (node (lf 92919001325701) (lf 9298059816646293913624) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686381) (lf 141296773791758) (lf 16174686381) (lf 16174686381)) (node (lf 51132995625029) (lf 134148203888660) (lf 51132995625029) (lf 51132995625029)) (lf 138555311210682)) (node (node (lf 44531361898509) (lf 9150512888952648220702) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001528610971) (lf 141303619682346) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869909) (lf 134148203626538) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 8117414157133615939724) (lf 8855274920576303972398) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178126521434181) (lf 1125974681821003784) (lf 178126521434181) (lf 178126521434181)) (node (lf 2023623) (lf 1071964470836346948) (lf 2023623) (lf 2023623)) (lf 3244363)) (node (node (lf 97318121808009) (lf 9372080998813587701818) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980293) (lf 882783597793673230) (lf 13758980293) (lf 13758980293)) (lf 7986896947) (lf 3473789))) (node (node (node (lf 13624270987) (lf 7822176177757792567324) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 91270269943828) (lf 64324987412501) (lf 64324987412501)) (node (lf 65427317907539) (lf 1125984577425653786) (lf 65427317907539) (lf 65427317907539)) (lf 115457138711704186097745982)) (node (node (lf 417819) (lf 9297942731852075089960) (lf 417819) (lf 417819)) (node (lf 16980091067) (lf 1157536168196784198) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 127550328815658) (lf 16980353181) (lf 16980353181)) (lf 3227943)) (node (node (lf 270367) (lf 8855392014166615818286) (lf 270367) (lf 270367)) (node (lf 13893181639) (lf 738667308058443788) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803273) (lf 1044946171204354122) (lf 136905372803273) (lf 136905372803273)) (lf 3539291)) (node (node (lf 33538124898341) (lf 9150548944137946316878) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232104501263) (lf 84665750994964) (lf 52232104501263) (lf 52232104501263)) (lf 138554908508340) (lf 7895891089861657165840))) (node (node (node (lf 112711552868493) (lf 7822320292945868685340) (lf 112711552868493) (lf 112711552868493)) (node (lf 65425170161703) (lf 141297579278362) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973286937) (lf 1044925280483426340) (lf 5973286937) (lf 5973286937)) (lf 2105593)) (node (node (lf 14362787998) (lf 9298059825442386935848) (lf 14362787998) (lf 14362787998)) (node (lf 12819325103) (lf 1157559260223012968) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 1126007667169984562) (lf 17114587351) (lf 17114587351)) (lf 3473717)) (node (node (lf 98967590600869) (lf 9372026952319524274228) (lf 98967590600869) (lf 98967590600869)) (node (lf 119310502125765) (lf 909804096046317580) (lf 119310502125765) (lf 119310502125765)) (node (lf 138554572898476) (lf 1126035154961088594) (lf 138554572898476) (lf 138554572898476)) (lf 3211625)) (node (node (lf 34637770743847) (lf 9372081014206750490710) (lf 34637770743847) (lf 34637770743847)) (node (lf 1712209) (lf 1071947978161569812) (lf 1712209) (lf 1712209)) (lf 66528440393833) (lf 9297942718657935556624)))) (node (node (node (node (lf 13221798021) (lf 6420178589958019465240) (lf 13221798021) (lf 13221798021)) (node (lf 7583703087) (lf 141296639574028) (lf 7583703087) (lf 7583703087)) (node (lf 63227757764691) (lf 137447141163028) (lf 63227757764691) (lf 63227757764691)) (lf 69827243696187)) (node (node (lf 96217938911371) (lf 7895963155152276619294) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622745) (lf 1157559255793827878) (lf 12416622745) (lf 12416622745)) (node (lf 121510733373595) (lf 1044926379995054118) (lf 121510733373595) (lf 121510733373595)) (lf 3293455)) (node (node (lf 120409073868939) (lf 9372080988917983051816) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548473) (lf 74770146476040) (lf 1548473) (lf 1548473)) (node (lf 1777825) (lf 1099005860212703282) (lf 1777825) (lf 1777825)) (lf 3211591)) (node (node (lf 31338833174537) (lf 9372062982216054931510) (lf 31338833174537) (lf 31338833174537)) (node (lf 119860459298954) (lf 78068681359374) (lf 119860459298954) (lf 119860459298954)) (lf 13577380161131920359472) (lf 3408249))) (node (node (node (lf 110511187435657) (lf 8855392002071987912728) (lf 110511187435657) (lf 110511187435657)) (node (lf 3691421747) (lf 141296774037518) (lf 3691421747) (lf 3691421747)) (node (lf 64327672045637) (lf 1126030756914511892) (lf 64327672045637) (lf 64327672045637)) (lf 114852675792889672658288700)) (node (node (lf 82209907429036952849072136) (lf 9371927861033094037534) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124085) (lf 107760797122610) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 1098986069003108394) (lf 8389369941) (lf 8389369941)) (lf 3522845)) (node (node (lf 10551960966121102983182) (lf 7600959373956556062766) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 117111478853765) (lf 909801897023062024) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 8560199086184591867974) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 6789194545579406164104) (lf 9371873840927309676616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432133) (lf 9076689875064563744782) (lf 14027432133) (lf 14027432133)) (lf 2007157) (lf 3383707))) (node (node (node (lf 24740957921293) (lf 7600842270470639566876) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025317) (lf 3355713556) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384967) (lf 9076689881661633511450) (lf 14564384967) (lf 14564384967)) (lf 140204578889919)) (node (node (lf 5704687637) (lf 7822239234749645635624) (lf 5704687637) (lf 5704687637)) (node (lf 12684992669) (lf 1157560357452955718) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 137447141425194) (lf 6376087583) (lf 6376087583)) (lf 3424553)) (node (node (lf 1319071) (lf 9150548926545760272430) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 76969169731596) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 1126010965704982602) (lf 7449960523) (lf 7449960523)) (lf 3440993)) (node (node (lf 11068316686594672508940) (lf 9150666037728258162766) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912858300559) (lf 891802890870751252) (lf 114912858300559) (lf 114912858300559)) (lf 69827109511223) (lf 7600761199080276983824))) (node (node (node (lf 112711552966797) (lf 8855364982673246896156) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577388711) (lf 1157552657918656538) (lf 16577388711) (lf 16577388711)) (node (lf 16711885015) (lf 882796790993469478) (lf 16711885015) (lf 16711885015)) (lf 3318163)) (node (node (lf 84628054252200188107194376) (lf 8855364989270316662824) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325175) (lf 1157560360137310318) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 1071965570347876402) (lf 778333) (lf 778333)) (lf 3522871)) (node (node (lf 1368103) (lf 9150422830154240180278) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 1107962482066604044) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574799) (lf 3285391)) (node (node (lf 61026049810447) (lf 9372081028500401651824) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465169) (lf 3355787284) (lf 5436465169) (lf 5436465169)) (lf 113643749955258445145505848) (lf 7600959357463881646096)))) (node (node (node (node (lf 40133852274697) (lf 7600842268271616311320) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 1157516373094875148) (lf 3288670225) (lf 3288670225)) (node (lf 7718215763) (lf 1071965570347876372) (lf 7718215763) (lf 7718215763)) (lf 67627683373115)) (node (node (lf 783713206245908618) (lf 7600842271570151194654) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1531963) (lf 10804936746) (lf 1531963) (lf 1531963)) (node (lf 138003676356763) (lf 1125991174495682598) (lf 138003676356763) (lf 138003676356763)) (lf 3457297)) (node (node (lf 981886983818403978) (lf 6863008546213539004462) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2105529) (lf 882780298319118344) (lf 2105529) (lf 2105529)) (node (lf 23757471850) (lf 1108016358136594482) (lf 23757471850) (lf 23757471850)) (lf 3342663)) (node (node (lf 89464347826477860678582280) (lf 8855364999165921312826) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535388921869) (lf 891790796242960398) (lf 44535388921869) (lf 44535388921869)) (lf 16174948529) (lf 3506553))) (node (node (node (lf 900803498022609028) (lf 9372026936926361485336) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3959873587) (lf 141296774299662) (lf 3959873587) (lf 3959873587)) (node (lf 134705007206597) (lf 747682206042079258) (lf 134705007206597) (lf 134705007206597)) (lf 16980599005)) (node (node (lf 6493974569610265067656) (lf 6715398561528040243240) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094074909) (lf 141303619682354) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 1044943972181000234) (lf 14832853205) (lf 14832853205)) (lf 3522847)) (node (node (lf 10671579279) (lf 9298059828740921819182) (lf 10671579279) (lf 10671579279)) (node (lf 116561655931012) (lf 1107960283043348488) (lf 116561655931012) (lf 116561655931012)) (node (lf 66527500509225) (lf 1071965570347974726) (lf 66527500509225) (lf 66527500509225)) (lf 3293523)) (node (node (lf 32438747504683) (lf 9150548940839411433544) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 1044913185855520782) (lf 1695823) (lf 1695823)) (lf 13724936103172250681428) (lf 3506559))) (node (node (node (lf 1207006484530069517) (lf 9371729701549977747484) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134153036562613) (lf 141300398063636) (lf 134153036562613) (lf 134153036562613)) (node (lf 1777753) (lf 1125984577425915930) (lf 1777753) (lf 1777753)) (lf 9445881518900173848766)) (node (node (lf 46732801187861) (lf 9371765736944066543656) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341815) (lf 1157560357721391178) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 1126034055449444394) (lf 8523604047) (lf 8523604047)) (lf 3162411)) (node (node (lf 1351717) (lf 9298140893534214635566) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 909804095509250060) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 1071984262045827154) (lf 7181262891) (lf 7181262891)) (lf 3539297)) (node (node (lf 103915460010125) (lf 8855401042256591503444) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717199) (lf 1107975676205760532) (lf 131405532717199) (lf 131405532717199)) (lf 69826975031351) (lf 7379409277394614468624))) (node (node (node (lf 7527046286980775231620) (lf 8855392004271011168284) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639543) (lf 1157552658589745188) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 882796790993535014) (lf 14564368537) (lf 14564368537)) (lf 3482023)) (node (node (lf 972878685320454280) (lf 7896161319033439420456) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516153) (lf 630578720125583368) (lf 516153) (lf 516153)) (node (lf 729169) (lf 111056177938482) (lf 729169) (lf 729169)) (lf 3440961)) (node (node (lf 161631833489447) (lf 9371846809433940754486) (lf 161631833489447) (lf 161631833489447)) (node (lf 7969930299079227113608) (lf 891790796242714638) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13503521126143666798638) (lf 3408241)) (node (node (lf 105015105872015) (lf 1157503178686709768) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 130849266024468) (lf 5436416017) (lf 5436416017)) (lf 136905641238745) (lf 9298059812248247402512)))) (node (node (node (node (lf 1188989886728962057) (lf 7600959361861928157208) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702673) (lf 1157552656979132428) (lf 11879702673) (lf 11879702673)) (node (lf 7718264915) (lf 111056177938452) (lf 7718264915) (lf 7718264915)) (lf 140204578660539)) (node (node (lf 927837191354310794) (lf 7600959365160463040542) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 67623924949019) (lf 8657715242) (lf 67623924949019) (lf 67623924949019)) (node (lf 1126021967399051418) (lf 111055640870954) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 9150404811357684154414) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 1044909887320375304) (lf 1613893) (lf 1613893)) (node (lf 1908903) (lf 1126035154961088562) (lf 1908903) (lf 1908903)) (lf 3490121)) (node (node (lf 92919941079177) (lf 9371927876426256826426) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344237589254090412032012) (lf 1071934784022134798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7852679251) (lf 3375485))) (node (node (node (lf 9597722763) (lf 9371657643955939688476) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 1157560353694859278) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 891797393312727066) (lf 1761367) (lf 1761367)) (lf 2089087)) (node (node (lf 7674638256168252833928) (lf 7822203205952626606120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 141300398178372) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 1126008766681628714) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 14966579343) (lf 8855364992568851546158) (lf 14966579343) (lf 14966579343)) (node (lf 1468220762757857351) (lf 76969169551372) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16712081641) (lf 8781695123058330501190) (lf 16712081641) (lf 16712081641)) (lf 3359063)) (node (node (lf 1342130966965370923) (lf 9372081006510169096264) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 61028197556295) (lf 1125977980356149262) (lf 61028197556295) (lf 61028197556295)) (lf 138555110105300) (lf 6420151563962208682000))) (node (node (node (lf 95118293049483) (lf 9297978754052024352796) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 141302814277652) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 909817289648783396) (lf 5973385289) (lf 5973385289)) (lf 1056889)) (node (node (lf 12215107736) (lf 9371783751342576058408) (lf 12215107736) (lf 12215107736)) (node (lf 8523341879) (lf 135248588226642) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 1044942872669356082) (lf 14967070927) (lf 14967070927)) (lf 3326251)) (node (node (lf 99517413531813) (lf 9372026949020989390894) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745221) (lf 1107962482066341900) (lf 57730333745221) (lf 57730333745221)) (node (lf 16913400012) (lf 1108016358136594514) (lf 16913400012) (lf 16913400012)) (lf 3260771)) (node (node (lf 846773498580074636) (lf 9150666042126304673878) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781587041621250719886) (lf 891803990382395412) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16712130775) (lf 8855193839290336739344))) (node (node (node (lf 43432789811215) (lf 9298239962830412316700) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541145) (lf 141298384584742) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 1071947978161668134) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 3959660571) (lf 8855401018067335692328) (lf 3959660571) (lf 3959660571)) (node (lf 1056825) (lf 74769609424904) (lf 1056825) (lf 1056825)) (node (lf 1827033) (lf 1107996566926999602) (lf 1827033) (lf 1827033)) (lf 3547567)) (node (node (lf 12282306727) (lf 9371873831031705026614) (lf 12282306727) (lf 12282306727)) (node (lf 1486246156383649867) (lf 693632411296284686) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 132507191861423) (lf 3506545)) (node (node (lf 1071953480082833550) (lf 1157533965012746248) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948559) (lf 107756703334420) (lf 16174948559) (lf 16174948559)) (lf 2056315) (lf 9298113855443775946768))))))
set_option maxRecDepth 524288 in
private def p23340 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2baa6d6c5171b5a0dfa71ac3251c6724840ac4e318cce19942e046a98d521e8c34e4e2f8cd2157a716c6770ef538a62d7825c9c4f19a43338ae714f206b42a549fd93fe27f41aa8a048e3b17c41b287950efa1c72712c00b000506ce18c8317036306c40d98e1f800e000a70bc6690cce057c2a54db38cf61b526d7c6670cca16fa55bcdd50179263e02480028ceb02c434a86750d3e03b24bbc34311af0c9c40ecd930e191fb610d83f90b1d0ae615c863284ab1e8c3d041e58cd219942af856104aa198c333898f131a264432c850906360c4c0f288d7050208646d9881d0be21e3c3c886730cea1e843bc858f09ea0fe431987ed057e019c714481d903a055c33486650abe198c333898f0a1a14242308465130a25dc1958daf087920766d986630cd226340f288d70432199c4c7828104aa1964286831b062e2adc2f884f708d2163c40e877901ee19d400986cf033136ce33286630cce263c4c88317062616bc2d98db295db35ec0de4ab78cc619a44c682190cce263c14086650abe158412a86590a220c6c18c87910f2a19d433b87790da2163c0cc83f900261fb403380be951f0ca4524c70b0d8205720f2c6690cca158433383170626079470f85c092cb378c0bb49218d7e15163a4870883cb198c2a286690cca158418b831303ca38b44b241e58cc6199c4c7897708ca19a44c683f50cca09544c8865906320c342d9827d15ce17c428f85190f222a3c57686750ef2163c0f281fd124115162a286630cd219942b0855f156e0954333898f13220c5c57385b31492259255bc6670cca144428685bf0656151471342558cc6199c4c78669131a1994288850d0a5e14cc29888d712ee09542b0855f0b7e3894195837484ab198c334898d0cce263c29889770a66235c29785110a1a0c6418b8255036614ac1bc42558cc6199c4c78665132219a44c6853311ae0c5c2b08a4912ca16cc55b8e17033e095270bc6630cce263c332899112ca16cc70b8a789c5b057c12e4e2b8cf61a92714c12910c1389e1ba8e258cce199418c83170b8214ac711c15f0361388619585be9c3f057c129402b8056000a70ec1010c1629ca51eca79147a298a70dc3250e03145c3808e198f321d626d9c25712c928f61218ab684ab09545218003151e198c18c830d008a2a9c51e81fb03d2248212ac6630a1a142418d8317062609540038db3001603dc5318129130a2074069886084ab2adc3318317062629e412a89651c2f090c5314e1595a20efc5784e13808a0462708c6690cca157a707c1370225383602080029b4b0e646d24e0b8a221434006800506f538260ba801d0d8619fe3cc867e9c0f018c0944dd98d9a37641a14e05808a000a701c24902b9380653080c3156937ee33184e90a25042617481090289088e111815f035d197e32f845d099613ea201c4031bf537fe18685030289041608280029bfb0104039480f810201fc4074dfb86560dda6fcc47308750d9e1fe84df102e0d9c289838508e60ce26bcc32b097e0ed240bc4b709720ce2408c81100fa205a44fc5171af206ea1b3c3fd06ce144a44ac89f010201fc44a489f913e01f44974df782be06d21b3c36707b937d633d8756916f235c17188b69be70544262806f024d1d4e33c875309f51eb63d787ac942b0c1437287a30de9284e11182c902be2854509831c9be3088c164815f03bd29260af82c904a9291e5238a4906392a5e54c8a97063929f653e8a7f063937be17282a89bdb0dfc6d0cda10379370628b8dc102e937ae045899d8d1a1c4246ec08b0d8e1a363c5868c8c93196c269864891b7196c32448d98cc21634182877b0efa1be239fc78b0f391cbe3d7873e8c331dd4309c7af0e5d18466d083808c1307ac0f88a2c8c03199433186010c12184c30c89ea8c0f19a433388dd11b214c446d46018cca198c300899f0c0e269a300c6110c0226726c2cdd706811c563a487148cdb19b46c24de983d206fa6f3c1751bcb056c6f1cdb10d85375601f8db68dbf19a43338dd48ce319c436f4de18aae0e0c6d081be9bbf36641a04ddd82f2376e33886cc9bb319c438b468b8f361a2a6ebc7150e921b2a4c4c6690cce14d429b89889bab14d429b89de9ba700240014da79b4e145a393c78b0e4d1b0633886c09ba30aa43114dcf8cd219946df4dcd801a0ea419c4dcb8cd219941d4855e9b9305746e3cdb10dad35b62a88d6c8e6f1d2439b47358ede1cd26e2c1eb0375370e28b8dc18d8a1e6c3ad4dbf874e157a6dec18d02b536ee0f881789b730d541a04db7801a000a521ca4314d2030452a4db581aa298a6d9c50d0a12003c21e4db18f321ae26d7c6670cca0c5c18982530b81363e6c78a708cdf19bc1c04dad9aee1c9a6d5c0b3007e026a6d4c5d712c1369e3b08d9f070536961c08da38e460c926d0c6dd1b3f1d24394466f8e52145c33787609adf07ac3358d6e9b3b0efc6cdc383068a36666c387249b2f0e046cac3290e471c8c6c9c7990e0136460c281749b1f0304530466b8db219ac36281749b1b00fc0014d8b8a2e0d146c4c75b1b0f1e6c3874d858db606f26c1c5171af206fa6c0c78b0db535fe6ba81be9afb19b43aec75d0a2d35b66b68d7b8a2e35e636d8d778f161d726bac1791ae71b646b8c79b0d8935be0f58551037d35b60f581be9487030c0638a429ad70fd410c85350b19) (q (ReplayFast.packedGroup 6 0x17c2052c78f023e198c333866913da1964288831b063202a44f1845d014a201405f81b7005a00bc485854b0502287c52f85ef0236029a052c6630cce19a44f680a913c602944b380ab025a0a04085890a825b198c33480a512ce02a44f186f502921994331866913de0afc32c878f0cce27b422e80ab060a1d34286831b062e0c4c07b810b025a001c0ca825d0b5e17c2096c31b062e143407b80a10072000c33186670cd227b422e866513de12d40a4811f0cb21444281812d1166135417084fb12be0fbc70889d31cb2024c1c3836b07b904b633486630a060c6c06c81e505ae0b6c4d1895f011e0422085c31b062e143407b80130cc6199c33489ed08ba1d34349866513de12d40a486590066009c4dd83f709f6197c05784d513d201ec4598dff0216000a054c6630cd21bd433289ef057e052433389ed0cb2036c06e88b303ca09dc16e83050cc619a405289670d66052408f866713da1444286831b06320c5c07b80a90156201401680bb036e152c03d8a5f143e046c09640ab823e19a433182170426242c6f88910815319a4331802f0066201410b890a814b1bd4359869d0cca198c33489ef057e052408f866713da1964288831b063209f40908837015613c422e89e301b6037445981e505ba0c1409a807b0176201405486690cc60be4052813501b622ca054c6630cd2199c4f680ab08ca26ec22e89e309e21a74090883704fa1bd4359866513de0afc0a4811f0cb2036c06e88b303ca0b741828135042e02a4485803313e902ae33186690cce27b434e8121106e09f433289ef0b6608fc3c7869302921964286831b062e17c40d780d701ee276c0098195000604bc0db8805039a02ac05841cd823e19a433183f71c2226ec1958e588157004c08f86690cc60c64189830d042e084c106890b1222257c01989bb03be0fdc73080ab00f607ea0dbc02d005e23a2097c31b0cc619a433389ed0d3a048441b81af04fa19944f785b30cb21e3c2f686f50d660afc0a4811f0a220c6408d80a713c6036c06e88b303ca0b74096830500f602940db40a78e9a1acc33286630cd227bc25a8149023e199c4f686590a220c6c18c85d103ca036445984d509f604bc03d80a7036f02ec40241af8cc6199c33489ed0cca27bc2d9823f1c62298a0cac029004e23a2090c27d029211a406880ea823f1994331866913de199c4f6804d023e20dc0a58469050606544b381210a120c6c18981250e7638320cac1af0a3e19a433181b70dc207344858e4f02ae06bc0b786630cce19a44f6811f106e0a0c234814b1412201400a821701da0654350877d0da12826288831b06322ada370c1b70e76047c18b8313006a094c0db873b0dc107360db81cd0e76047c288850d062e0c4c1bd803504a61b8602d8168857b052c7314209862e0c4c12b41cd8e76047c01d8e50836f198c3348a09023e0c5c189825302ae057c48880df0cca198c33489ef057a1cec50488b3035e199c4f6811f106e0a0c0a5804d0cb20c4c186817b12be0b8410483050dea19cc37081cd036e268c70682a88d3f1e4c34f473b8cc619a408f8837062e0c4c005800d0e76094c718473b8cca198c33489ef0cce27b42868509062e0c4c39d4a099b6a19a4331866513de199c4f683170626000c005825312ce16cc7188a3c8d5328245664121910212d406881210d5203aa37bc6f7060936d618d803f1cbd06be0d786ef8dde000a0d7c11f0a22143418c83170016001400681af1ca2382c28e83768e7710f412e89db1b6a259a377c04114851a9e34f87930d2919e633c873a8cfb19ec377411f9ce20134334866306360c4c1868003007e01040218e411bfe22044598e731cee079406e89e309aa39d408f462f83de2a3208fc6650cc619a44f782bf096a052432c8313061a047c35386ad0cfa19e435887a9026218bc16c85ff055a268a73bc6650cc619a44f782bf096a052432c85090a060b7473b811f0d4e1ab433e86790d621ea4098862f099e17fc25089e89cef198c3348313061a39d2375c7af0dd539d607d82a9134539ce33186690cca27bc33389ed062e0c4c2d785b304ae259a738c50d06360c5c00280f69c83142418d83131c81396633486630a22142418d831906260ed41c4804700920e1c4f480bb024e37fc4e98805110222cc03f80fd1451395e3cb87550d452b16107858e95872a1454e81eb15952a0e54d8ac303d62a0a504ca0906ae2b12729c04700052af629a8e5682430afc09042b98b660ae24fece5313fa2af41ad8ac091d319a433188e90a623962474c6690cc623a44dd4df786320c5c6fb4e498a663922737c6690cca1582736ce650e9539ae34f87930e9d19de33b86969cd319ec3a34e678eea39963d786b09cc703bc35481209cc3067c0b54e5f808237fa72ec317061a149c138405b80b6000a729c9fd06c2394a72dc0430005248649083269cb314dc48548e98a6623a272bc0191409395633286630cce27c433489ef0a2214341bd89bf0a62005c5024e5386ae2b22728c6690cce152c33189ed106e242c4dd8537003628126dac5b31b69172e2e585169c9f0c5c18982529c9b24840ad4e4b8cf61a6a724c0151409391e00280029c8b362428b4e438a220c6c18c807900ee00fc05e4e418082049271fc2711c7b09940f24e3b95b6032c5594e399566031c5374e378c46) (ReplayFast.packedGroup 6 0x1994331866713e2037423482830026117444240dd81b21994331866713e2029441c811b0066243c29980dc8237198c33281cd110a16bc33389f1014a19644df83f50a62119408d890f04320a042f887910f261de42c7411b94be198c332883912d2009c01680031012046c0608a6e823719943318041143e37c4027891281bb1994331850d0a1210e40db89dc81b3198c3328885029216bc33389f1014a196418f824d137e0fd4298846514be2b6c278801304120d9417b82fd04ee0a0414187190e3e1c6c4c8890f10721ebc3aa8793005a1ac43cb86951012037406c85e90162279c45a811b088e04c2278c0a50cca198c33389f10a620c6c288850d06320c5c07b8a051072005c4048ab7017d09363318665039a25a4442866713e2029418d85110a1a0c5c12680f706f220e4047800d09e2390c6fb890f1c92016c40444f18cce1994710424d8cca198c33389f1049a09f61408283121e00cc41c424d86d6004c2d786650cc6199c4f880a50cb209f441c846909e214cc48780311012086c1fc85b10bda16cc4e0832b13ba034c52e824d14b116ce0a480510ce916c605283f904361994331866713e211a40a487910f2e1e4c3aa86950d4602c4077805101a6270419589dc89e31994331866713e209f441c8469002611760a485af05f3196414fc5f10f2e1d5435180ec84fb0dac00981490b5e1994331866713e2029432c802f00662024487821b07f214cc56d8ac9049a17ac3c885bf0f260cac34a89c100a202c2126c6650cc6143428185c9089211544f3420987ea14c4232871c839b199c332823f0b8106de52f8ac108562b6a0cac6650cc60c6c284850306260c34023838900920aa40a28127134e1894104888482672af44df408f811e39ba085c6670cca0c5c18980030662003c12985c281fb00241b58334811f023c18c831301fa077a081c14b050611a40758e570be1040625a82bf0c6604743d487550d5903f600181651c6103ee07d887d10c6040c41f40fb81f6227407e899e8153287c537811b14bd024e0e68093053e0a8454c409395560a6c55d408f8b5e198c284831b06260c3405481270216011c154824d04fa024c080812f011e04cc43e8863107e040c0e6413386260c34154824d04fa08240db410186260c3415485090636049c05286690cc607842c28133020226642b98a21032a29c2080c50906260c6c093830d055204cc334866303c2161405281cd020227342b98a21032b046c53041338cd2198c0f08585014a1994442887310fa218c2b9819481270c4c18682a9008e093413e807b0cca198c0488093025e04cc442883f10fa218c30582b9820629ca13ec6650cc61892126c6650cc614242818623094104ce189830d0552199433181330c4a0822099c1490cca198c32c89a7133e227425a82bf0c66133c17080fd0f5604cc106c67b0d6d082633180fb039b299c539829d14d106de331899f113a03f453581af94da1214539410b8cd21994085856081f7040407d88ae821714ac054850906260c6c093830d06320aa402586690cca157c1c486630c4a148c100812f1cba0794085817114fe2a340f78a2a821738c42888319063602ec3318df102161f8a097c663025e215a08fc2a10379042e18683130152012c33486650abe0e1c291866307120aa43128df1021614ac72e410b83ca029410d83f9029a1424189831b024e0c6418b830d0402060c085811f025e06bc532811b148d06be332866302e21824483890f11be06563058af0825f1994331896312b23874496412d820229ca08fc663141a285c50c8a25142207a4150892c815302a4708410b814a199c332866311062214431884d10e6215c13b82b305ae14cc2b988d881530c6c02485110632011405d86690cce19946d78d790ac2170418c831303be37c470b80a90a4e14ac72e81e5021623a45458ae904ca2aca085c0a50cce198c4de8807157a2432052c6690cc6142418d8313023e029409488808157077c2b040a78cd219942b340a58cca198c33489ef057e12d433389ed0cb20c5c18980a50ce61e8405382b90c6638a44b340a79c2219a4331866513de199c4f682bf014a19cc3d084b50cb218cc2d889db0156029c003811f0656396400140ab814a19cc3d086650cc619a44f784b50cce27b432c80ab025a042c15c8966825b029c003811f0cd2198c33389ed0a220c6c18c88e90a96287c08d803914de381405d410b82be39ba055c157014a19cc37286650cc619a44f782bf0cce27b40558967025e16bc10440ab8b6609f412640a9800e057c01c40a7814a19cc3318669025e16bc054812d0cc619a405286730216029c4ed40a98cd2198c08589db0a1a142405580a9087904be3348663014a19cc3d0866513de0afc25a86590c6502ae331866906360c5c28680f7106e03444b385110632047c05f880513763944055815f009e2442096c9bb0cc619a428883190636047c05f88050a1a0c5c07b89f9002e20da085c6630cd21e8433289ef057e12d433389ed0cb216c431940ab8cc619a428883190636047c05f88050a1a0c5c4fa801701ee20da053c0a90a1a142421c40a58cc619a40a4811f0cce27b432c85110a1a142418d83190d3a1e3c052883708d20a0c07680eb0026034c05f89db100a005c4dd80a906f6029c21e40a986563842053c5af0a5e))) (q (ReplayFast.packedGroup 6 0x14442848377087a26fc4ee801701a627e2081c0230cca198c288850d001a002c1bb81cd0d5226fa032c6650cc63904001806b00d20194489402f8cca198c33389f1014a004c01785310a6626fc48781a5006600c441c880902960a0c23483f9020619d20b1c0230cca198c18b8313110a034c06889dd12d20cac12e815f00f1040e3318665014a199c4f8802f0a6226fc299890f006220240198839034a004c18d8509062601340b1819f020615a40ca8129110a013c068891302be25a20cac0a507f21994331866713e220e423482830296196407786a30eaa1dfc2c54163809a029433186650cce27c40178531137e14cc48780331072016c076c0230cca198c18b831314c609745228969048a295202dc0230cca198c18d8509062e0c4c094825d110a03444b4402f8cca198c33389f1032a09f40ca81a501da0dcc01786630cca016c404801305021e0437f86d50ef61df43ca866713e219640b1890f006606b441c8469039a17c2140c0a50cb2163a0b1c19702de082202dc1950cca198c18d85110632009405d811b00ca016c48940658cca19a40e08566805f004c01186650cc6199c4f880a5063614442868509063213dc27a83f907e220244e080bb006200bc0338065009a243c41c8913110a0a0415d82bd01a6058a076c195034a029433286630cb20c6c288850d0a060c6451c837515920934076858d07f20fb41f8880913aa270405d83a907b903b60ca802315ce069400986650cc6199c4f8831706261dec3c0877d0dfe1b5407688390066243c140819902ae0a7e52f825d049225a2076c6a113e61994331866713e20a0c23480ec834b029433286630432086c48780311011065600980230cca198c33389f1014a19644df83f508ca065441c81a515ce28e45648a5f04460d9438f87550efe09342c68d6b0436243c0168808849b199433185110a0615a41e483e313a9088e01186650cc61434284831f0862058a0d2c6630cca065441c86670cd2152c0d2802d1012082628c81038a22140c18c830d0205065633286630cce27c44df8465014a0fd400986690cb2052c14180ed0d461a943aa86ff0f2e1c842f88365063e06542a581ad039b008c33286630cce27c42868509062e0c4c12e843d036f25a42da89dc832b1994331866713e2196414189bf08ca004c0a580ed0d461d5405283f50d4a1bfc39083630eae1dfc28885031472065427d83c713aa0f8c2b48588832b02943328663137e0fd4009866713e211940a5828301da1a9437f872106ca0c7c32c86a30eaa1e5c2f880230a1a14242178163887a2772081c3e30406199433189d5014a258c2b986650cc6275433489630b0a020451d40d98efe01863aa86988053086c1fc80ac804f052c076402381b214bc2d786650cc6199c4f88659063614241898061002600a409488850292008c41c828308d20a7a011c6650cc60c4c284831b005204a4442814901b201840138023002614bc3338511005e20242df8003020601444e081951af1040e05283f9043619640588699011f1d543bf87ec8053036403080270046147c009852f0cca198c33389f1014a196418c830d009a00a441c802f00662024487814d04360fe414080b10d32000c3aa803f0da61dfc0fd81970b1a18244b140298cca198c33389f108d20a0c0308013029616bc06c852f05f1009e01180d900c2147c29785af0cca198c33389f1014a19a432c85110a060c6418689bf0a960fd4232851d0a32009c0148839006e0a0c05985f107c6080c3c889d512c61e4c2b9820f0ef21632014c6650cc60294288850306320c34001802d008636d401f880907b607ec45a89d512c601f42b98a3a804f0c4c06c80610cd2199c2a581ad0632077c737402380c2036429785af0cca198c33389f1014a19a432c8029137e152c2328027004620e44048283011d00a6332866301b214bc2d7866713e2029432c8029004a20e4404828308d2023e2f887910f261de43f6406181b214bc2d786650cc6199c4f88659063614442868317062603dc41c8163020601847188377011e042c090c00b04a5042e331866510720c6c286850906263834092888501a610e44ee40618cca198c33389f106360c5c28680f7107211a414185af01b214bc32c85f10f2e1d54351814b01da058c3c887930e9e1e3c3d1872d0a22142418c8313063e06dc030832b1382042c09480bf110a2024090801512d2243c6f880a6821702941f886650cc6196418d85090a060c4c0268e0d024a221425984fb073e0df424e89eb0902120c53640618cca198c0b181b70cb216bc06c852f06360c5c28680f71072199c4f881030a120c4c4ee833901a622140948061021506de1978dae82c71994333831701b219a42a5851f0b82088c737411b80ba000a06cc6650cc6199c4f880a50636143428483170626036409281290082046c07b883902c626fc2988a05002e2024031800282c70c6c189850901b204a409280411c16000a08dc3130a120c6c06c8129024a03760208e4681b3198c33281cd12d2199c4f880a5063614442868319062e036406e80f706f620e44df8e550a6227f44048a05011e02f400d803f121e06d40b1800281bb03643318665110a052433389f1014a1444286801301ba0a0c234811b0a6214cc4df890f06ea00c40478809009a086c1fc86748237) (q (ReplayFast.packedGroup 6 0x12c14f8a41065e0e042428a36865f0aec2ab87290e921b740de829d145d0be60e082bb0aae0df433486650cc609742c2804503c206ec2af86dd07261d24394838108fe18840d7848b090e2b8a17bc66306320c3451d8a2914820efc2458a330a56149c1018a3f0c8202942b98958857b19a433188a9114a15c444b42bb95420314526429f8cca198c311810f0c4107360e6822304b90a0e28b8d8906810a0633486650766157a12ec5110a0606e429183dc849b24bc4d785711355088e0228a428413179c55341cd8092290a0dcc6690cc60c6418685850a4a07ea0dbc14901a609fc07741b5859e02c20d2c661043214d42c741298a1e14141658128832b089405d41638a9e15dc1bf81339b3e1dc208dc4e10cad042e27384548207247c6d4894e81db099414e81791ae606e2075c6610b19035e20580ba81a3083c2c540b182a204a2054c2bf0c61023e27682f50a36195a028c4fb1cda04d2017c131091a39a435b402b848a0924600402989f639ac0754023804600a46c6802e805300a4002800b0215008e01480230cca198c18c83130056014400381df039a244c53c8a2303922a9a028c5090a2200a470883b51ca600ba027cae503d62a2a015c6651c5e144418c831b017e00a40178509061a0ed4023802b07a6026c291852b03f900ae05286630cca144418c831b017e20241fc821b029a00a4017807b0cce27c432c850d061a0ddc4df853113fa1fb428f85190efe07f43aa89630d322a0c5618357015d00a6017807b0cca198c05286690cce196418d85110a1a142418c8317062600ac297851d011e000c01f8045024e22140a480a9017e202410d83f90fda1dfc3aa8699015e00a402889c1009e03dc41c801701a626fc20189dc81530dcc2a581ad0155013e017808f000600fc507802314c619943318509008a0c4c18d8127110a00ac28e866713e214442868319062e02fc07b89f9101220e400a801700a2013c48789bf1382244c2018df1036d023e01186650cc6199c4f8831b0a2214342848319062e0c4c004800d001e04a405f825d01ee221440489691072034453189f90b6a005c4ee832f137d016e6ec817680571994331866713e20294288850d011e016c05485310a6626fc487802b06f102a602d80d7014f003c001405b811e00bc03d86650cc6199c4f880a5063614442868509062600fc0228127110a052405485310a6626fc48783790062004c0d28033101220e41fc828308d202bc34b877d0d4203bc06980d100b627744b4832b02be029a054c6650cc61424017803f06260c6c054408f805e1994331866713e2029418d85090626023c4df85310162375400180a9808a049c05488848163002400780b0811f0dac18b86630cca199c4f880a501da14cc487802f0162003c18d850d0a120c4c6ea8003008a049c44280f7020620e406980d113ba023c4b440ed80462b9c3328663062e0c4c52f82571566091c4b440b18cca198c33389f1014a0c6418b81b5121e14cc06b40659c660c9a017c065005e02c4076836d06d2042e01186650cc60c6c2868509062e0c4c12e80f7039a10f44b488390216298a076c0b100ca00bc01186650cc6199c4f880a50a1a142418c83170626097406b89690a66243c0da836b006603b421e8839021703544ee40b180ca1994331866713e202944df85310162035e0118ae714ee1994331831706260a7a058c51d005d023e1958df7014d01960ab802f00461994331866713e2029418d85110632019440480bd0176001c04789bf0a62389c0b1811b0669023e01186650cc6199c4f880a506d60db40188163121e14cc5734065805e008c33286630cce27c4052831b0a1a14241898065000e02c40948885011e0dac1b6843d02c627745738a631446035c299804f12d2243c0af8912811f19943318065002602941fc802f0676199c4f88659137e14c42328363011e1c7a058c013014a0fe410d814d005e0cec33286630cce27c402680b10d361bfc390810b137e14c42328362821700bc01186650cc6199c4f880a50a1a14241b5836d087a2774099816315ce14cc48780330215058e332866300461434284843d13ba04cc2168223157d04ce5318a5708522972032c06500161bba081c02314c61994331866713e2143428483170626095c4b485b508762772032c6630cca0c6c18b850d01ee20e40ab802f0046029428483130252040c44280d301a227744b4843d00ca013c02889131382057c195890f0a3a04ca032c31f0cca198c33389f1014a0c5c18689f5050200544df890f0656284c053402f8cca198c18d85110a1a142418c8317062600bc05e880900ca03dc0948839110a040c06989dd02c6100c708416380ca198c332851106320c6c01780bd1012199c4f880a5137e14c40b18a39140a028c50f41638cc619942888319063600bc05e88090a3e0822081ca0f13f2028c5134065805e1994331831b0a060c3403288b5028a040c70640658cca198c0328885009a144418c831b005e02f4404866713e202942868503062e03dc41c8103032a0c7c14089bf049a00544878163144e01fc4ea8dcb07b9093601786630cca144418c831b017a20244fb89ff00fa01fc126896313aa160c503428188d20fe410d814d0a62005c058836504fb1a6c37f8720832b198c332831b062e143407b88390046) (ReplayFast.packedGroup 6 0xc640fe8109009607ac1cf8a2a81f701b402d804f06260c34155831903fa0ab408483170a5a09c429780fb039a2ae414e845d03c50736286850308aa040a07dc30d0632016c0fe83130556013c036837d009607ac5158a811c220a740e6838501f50ab60498a4083cb120449c41099476024e025839e809f111c2aa81e50a52024c0848d8303ca111c049852b009e0c4c18682ad00da128423486690cca12cc2b889a10c060af44cd44b38a5e199c33185110a1a02944d285311326373c1ba44a180b6363a243c94f118214cc4a644818902157a0f2c05b009e0c6418681fd0a5e0c4c156804b0cd2199c18b809303ca24a44938533036222e20f2c05b03c912061d3837488d30ddc3348663132e15c44cc44658096142428183d3093e0e42027c04f0a3e38e2027c313061a0ab402d86690cce198c18c81fd08ca146c2938aeb15ca29bc0278a8b1592155415081bf090224b449386d904be15bc3cd85e30e1e06ba232c319061a016c0fe8313055a01b41be8093088e073422e81e583ca11a222ec6690cca198c496892b0c06249415ec3850abd07960f58d8e839b0c3418b82710cc6078c15e81cd151a19041bb899883c719a43338663124624b44948927122e173c2b78aee839b0c3418b82710cd2196415e81eb03c62ad413281e512da25ac32183ed0b1a18641e5405b80da012c28685030a42148c02d8a2d07ae0e440e68313061a0ab42908aa906320c5c2928a7d0a322a8c54b827101260994232405b80da117402d41cd839a1154086831a89071d7c28b431b80960c6c288831901c2000c04c8e71004202fa21ec6690cce10f44c489730a6625d2240caeb14de15541508d7e88bb0f5c189830d05560734292830d0a420c5c1388313055614640498e3908ca1174234ca65018e2a02232c5250a32012c334866712da25bc29981b31195117629185210a4a14640258003036604bc303818d032211741328a75000e27ea22eca7b000e282a223ca73018e2aea02dc5250a46148428c8a3900b628ca21ec6690cce234446985311199016e5158a3f148219a4333831706260c341558a2f04e2099414e896d12de079429985310b9a016a201cdc302ed01b602586690cca144428483190626157c2b0800300da0ed400781de87c32aa418c830d062e0c4c53e8e3f152d0e7e09b839f012d0f7647788f10a6223821e3c6670cc623a4486439f8096142418980030222018c05841038cce198c08143898cd2199c4a0893f0a6224ba1b6c9cb0ae227121b2c3db065d040e08183650b9e173448e43658cc6199c08181e50ba2254a197c137013d0be63cd876a857b2bbc0f58a908577012c04f810d03990ae62988900839b012c18d8509062604dc00181cd01310a7e3b1851684471d6c28b41cd9c0e04420d7c43f068904be02585110a1a0dd46e98378825b19a4332855f0ac20e4c0e0805e8213168c2d58ab880471854305802281f704dc08c40ed801a0cd202fc5571bd9012e025829f1485012e33486650ac20aec07681cd0096012456a855101f607bc56c807b065e0c6418d8511008202ec18682010cc6140c0e081bb0db21e6c387805f025e2b5c32089450fd204b403f8109113104be07d82bb01da073456a81ef00f60cbc18c830d040219a4333851b0a4e2b4c56383c9068224fc2988940825b198c01189590c1624b202fc0490a12140c24d404b8cd219942b080fb00f619a4332804b06da0cba025c2b906260c34156831b01f601ec6ff8319039a080415d86650a12012c021812700be04bc0d7812d057a250c49e8223124506be3328af106ca0be2096c12f0cd204b42b7895480bf0ae40e08313061a0ab40e680fb057607bc0f48af106ca2a3430081bd0a521b6c577878b0b461d72025c313061a0ab418c80fb00f6073410080ed05762b54025805f035d0ae633486650a12140c25083890abd03b633486650ac203ec03d837d04ba0aec2ab86690cca07042af839301da0dfc39487490dba06ec0f78e0081db290c0e0829f01f601ec1be825d0576155c1e183c105722bc456581e90a4e2bbc0768ab485730f0c1e08a8d0a562b2a111c605057103ee11180fa86d3144428185250a560f6a07dc0fb06d219a43328a3506db0e1c2af436986fa088c197c5110a0609741f040fb844603ea0d7ca6b15b20a842848503094219940d7864115ae14a454381eb05f32494301892a835f198c052812f0ae6266207dc1af0cd219940dc8a3b146a15840248a29063637fc28483130086049c15d85510cd21994331830d0382157c1d38393071228c43108a41055a0a8407d81bd0c821b7451f87490a36149c3848a3914660bde1aa8324835f39bc332866306260c340d780411ba206bc01f804114520be41be82bb0a12140c189830d055a128452082f70542122c4ca41af83820aec2ab86690cca198c2af8393065e06bc3118621052e11fc30881bc835f011433486650632157c1c982f903820aec2ab830d06d207840fe81bb0a561b743a4872907020dfc0d7848b1c290da6284804506260c34156831b024e19a4332855f07260be40e082bb0aae0db439487490dba0da21b6c37d0a12140c250855707020dfc1b6812d825a0dde2ba8573014904b6334812f0ade249c429861502590db6538848b15e10da615d809303790d9653882a115e10cbe15d855706fa)))) (q (q (ReplayFast.packedGroup 6 0x2b5c1c680031c160cb41bd80070155040e3348667117a2504299893e814b06c40af802300b614ac2918469012610fc03d830d0632080c33386630206097c6dd86cd0de61d8c0fd824d014a25842b585ca849b19a433385cd0ade256a0fdc6670cc625142e6894083c7199c3318a8b15222a4c32081b9814a258429988c88363057c011805b0a56148c2348093087e01ec18683190406149c28e86650cc60edc1a3804f15162ba455181030aa2097c0bc86cd0d8a1bcc3cd87730db215e46f48641052e38da0afc05b0a463802049c05b0a560c6428e804b062e06c4049412f8932290a049c02300b614ac291846900f60c3418c82030a3a024c1a481fa8127008c03d852b061a0c6429182030a4e147418b81e315d209c4081405b804601ec286850306320c340af851f0a4a14a422a820100b612cc1cf824d03de024c1e48acf020605fc097804e8127008c0af85250a52016c126839f03de147c2598319061a01ec10085030a220f8c33486670cca1434189893f12820e24299837506f222f40cf85610502077a02dc31902be1494186802300f6080428685030a52115428883e300b6024c0bf8e0106ee0f240818ace8127140c288802300f6057c29283e300961434294845506320c34100805b078e0e3428f825d012606e4001405b8a52149428f86690cce198c4e289cb138e016c5778ae50b9e14cc4bd817f11d9097656483c915c9093615c8aee83731444286832d06e9057e0dc802300f60c3418c85210406146c09781b303f606e428d81b3025e008c290848102bd07ee71d804f8cce013a0afc07b061a0c6410185030a220f8c3348667151a2a2c21e824d055a07ec2b8815e83f719a433383dc8373008c03d86670cc61964288850d0a060c6418b830d08aa09c40dc852d07c6080c297846902062b3c5488ab915c22bbc1e4893b123225144a08441088a098413184870bde17fc3c886450f261eca0dcc30d062e09c4286850308aa008c03d86650cc60c640fd825d037213d431184a107c211941cf81e90206117414e8ab8873f0e7c55444f58cca198c189830d05560aa424c862089e306146e043e195a20f84579446588ca2a42250c519025e06cc25044b395922ba42248ada894314342818455012638ea21eca8507922a321e3c43d078e2b2a243c66500462aa40f489430cc625142a88af30b5218140e6cd7b1bd1013e02781cd118a14c445d446988d212060f481f1154911a63178a7e88cb2a142248a88873f2a842248a9c8367012c0d940938cce024c1cf44479b0e1b6221ec3c307922b1a1f0c44915c50ae6565844915b9024e33380930dbe0ae21e3c3c115a90e7e04989b70a66238a1b6c15d06d3145c70c86b886370c6c388424d8cd2198c12643659b0a05e2036c06d0e210c6e3c5876c857715342d18641025908266b8870283fb168c320861c83cb1c04194417d8aa6122c1c1415f8a6e273a096c61d1afa1e7207dc54d1b15013e3348667009d01b63c5876d0af1016e334866306da24ea011c02300b628b4036830d0626198c3328dd080db01b42948aa90a562a742928aa50a3e2a8c33186650c42188c025850d0a06126408683691542115404f8449030203ea036c6630cca1884311804b06320c5c189830d14fa290c0868a9700da148c28e852703fa2a8c0d98aa904e2027c1328347087901b633186650c420c641868a430932012c288850300da14840fe836480b70c64186805b0a5214840fe85270cc619940118623052e188402585110a060c4c154849907b60cbc51d8a33146a0efc09640fb8096199c04f817d01f6057c2b7897b0b9e271a0afc6690cce277c2e78986812719a415d405b812614ac29286630cca008c31086230a2214342818313061a0aa424c810d07b6115418d805a8127198c33280230c42188c02d809300da0c6418681fd00960c5c18982710552043404f834b0211024e291806d8cc6199431086230a1a140c18b8313061a09c4154810d08aa039a02dca37019628ba011c319061a01b402d8023145a024c29581fd03ca1192049c319061a0c5c189815f0a5207f41558a970126031c533415f953a2a9455586690cce199433185110a1a0c641898aa90c820e7c28f8aa30abe15841d383ad15360dd40ef8355055a057c4de85c104110e7e5528aab155219041f042bd8e2a0d1215dc8ff0dbe26d2156c6670cc6029447483c70a6a26f20f2c04b07a60aec1c841e38cd2199c24341cd8a6614d449a404f92b6230c29b89328047013c02d806d00960c6418680230a56149c0fe81e3039a0c3418b8271147628ac51f8a2f0c8238f20f1c04b148207361e9832e80470c4c18682ab009e016c33180230a5207940e68181012628ec51f8a2f057a190414e892c839b016c02780230a52143428182ad03c60c641868201039a28fa156c05b009e0c4c18682ab0046079415685290a1a140c0f182bd8a22140c1f18a2f053a11a2156c5290a1a140c0f18a3a83cb29040f2818101250796294850d0a06078e22a8109826e039a07dc6670cc602944f285331209008e036805b009e0c4c18682ab063207f408482ad01f6146c71d804b0cd2199c0f180231252249c29981b31171008e334866500460794302895d12ae15bc15e894283cb19a433386650cc6144428680a512c214c40f241e380b6013c189830d0556) (q (ReplayFast.packedGroup 6 0x17466b88d87068617440bb47a388de0f723d0c3a707191e7623e829501ed1bd6236847b01c9187600280b081db0ecc076402380461bd2289c0230c390d9e0118366863b008c289425b80460c7212cc25b061e09623cdc449067d111e22383408f330e4c3cbc3b707190c3618685788cdb19b40ae47878a8a1e1a3cace4d064d1aae1db83408cef19dc3554793890a19ba3c8c19102e91e3e00781688f1b0efc39c478b853a360a1a4c04506911e162d1845c868f00141a34783873236b23bec04307520e323bdc3c10e711de6003819f00751dbe003876e8bb319042ec477388d209823b8c18d02e91dbe0cf81688edb09240ad476b8392380a3b3c59b08b91a5e2ab86968ecb06340ac87639bc605d234bc69706fd1d861aa82828ebf179c2ec475b8a9a11723acc55103751d5e52483248eab1c541a047518aa20a0a3a7c1eb02e917f62fe81bc804b009405f474d84aa10f23a5c701064d1d262ab8dac8e8725940ac47418446121c29e473b877e153c39ccddf06fd1cc60f5889e8e5b38b43da410f821e000a395cd81037d1ca602183ad0719098e0e4826283730d540dc4445903a0d020dcc1b906810bf60a68445088219dc34f80af05fa03ba05cc001017602e4114803a8e47003c19a472185e20512019c033052603da38fc09f01321c7610f80be8e3711241a2471988921a1a387c3bf06fd1c2607380df0dff11c407b44f183d213c237ec26502ed1bee188831504ad1be663c80c317bd1bde16682568deb0b2410e831c8de72d042188b6c8de330540618cea8ddf030c61146ed8bce14f20b9c26502e51b960dd81c11b2205a2278c4f102d2070444f46e381961b860628c008dbf10a45f446db8186304236ac75d08ba1c9c38a85e88d93012c36446d381be11c422a46d198a6030461246cf87820dfa366c35716151b160628b748d7b11241a146b9818a2dda35bc72707011ad6127816a8d63002c6c646978d2e1caa344c6710ee501e61b9868880eb01e400080748d5f189c31182ef023517a61e085e88d5b2d64354c0c3168119b633686bc8bd317a41a0444386a6110c1a1462b88fe0e4c0a945b78c5616da017c4cf005d0dd6204847306e91a9626086268d4736c434946478eba117439385450c8d1a8609181108d3b03145ff469b814a1b7234cc0cb187d1a5e33881ba8d2b00241b583368d27062c0ac46919c8a1a1a347c1ef03751a2600483368d0f0efc1a24685877e0cfa341c0cb0d0303145ed43058a620c1233dc1e902f119d60658673818a2cfa334ce450685199e0658c768ccb1c8c1bf46638322370232fc34f08460cda32cc75d03d236040dd46578316370232ac3550685191e1948415070119160f481ba8c870d6c1a1463d818a3022319c361160d18c62f385b88c5f04dc04b461d854a1872316c24f033a05aa312c40701791876153831c8c23131c16980b08c17028c02b460986ae0d0a303c0cb0c0b03145e6460383260562300c20f0ded17f66e381588bf7368c1bf45f1808236da2f7c1e1052e06fa2f6c00f067117ae007816c8bd30dfc2f1c34f07260cd22e7c36b006d17360058e0c8b9708fc0ae45b387820d122d8c56b0b3338b4222402f828e00ba047c663011d04060a481008b1f203c40841b788c606da068c66101a102a632e80a88b1b1984562411d829204722c5c65b0c89162632d8646815b053405645858cc2163a077c14b01dd160e32e86328ae31974316456b8cc2162a2b3c6ff0d5d14ce3aa871e8a631d5435a452d8de61a2228bc6f30d0914463a486868a1f1d24341450d8efa1cc2284c77d0dc5140e3c9874089f71e4c39c44f78f261bb227ac7a30de112ce3d7874289431dbc3c244878f361d9a240c79b0d0111a63cc878288cb1e643b2445d8ec2145a222c75109f511063a784fa887b1d3427d43f58e9613ea182c6fb060906d637c8304834b19042a685788263051c09840af829a02ba09ac147026906561fa81a480d301a40da411b8cc6046a0aac1550329035e0aa80d687cb003c19b41518cc21fb205fc155017d02e60aa80b8816f055405b40bd82aa02f2092c151024902ee0aa80ba824f054409343e18cd216620a9c557070103de0a980f687bf198c32b43dd8cce17f20a7c6670bf505160a78144878f198c32a439f8cca18f21c4c2cf1be50dee3c986ce86ef0c1427d8df50df90d2609b8098868f00fc0598072865f06340bb432d808a0cba18cc3130632347c2d68d66863316a42d58d08862f154c22484851b350c4e2d285a70b46342a186c5171aee1db2102c3e50a020f7a0ffc1ff0616081215cc54f06fd0ab61a082819b0e1aea131c36902b109863ac851684bb153c6d3424d80120de2101cd99070507ee1aa81e391ae0d020dcc81d064906ce09b8e128363028c044415f86aa04be214832682071bcc34840ab91ba05e2052c7490d1d024e3868d930645016e453807d0ff1013e0c8817680971dbc3c640238046016c295851d0365008e011805b0a56148c234807b061a0c6410185270a3a012c0af81b101262ba408183c315ae0e44097804e8127016c28e852b0a4e008c03d830d0632148c101809308d2057c0d880a50cce198c5458a91020609340dc404f8362057c011805b0a56148c234807b061a0c6410185270a3a012c33486650a22143418981e3014a2ba402781030786) (ReplayFast.packedGroup 6 0xcd22b3c4290acd29560f481f11949293627583e2949307ac6ee8994948f0f4c4e04a31801628c22ccc14d0b3116c633085b091830c54460475f8b361d7a08fc555023d27162d689c4841f0fb410745cf8012173a4f9c04913e5270602489c0948b001405980389487022c23f829702560462520c2c3055128fe31a8620947b06343a14a3b800e05aa51cc6350ac928de0f08182946b099433d436d8aa20db2519c6350ac128c60b5816d033a07422f9c5f30b7d28be0d68940945b28b469a8557197d28b62aa8553196528ae5158d430aa232fa515c5550a9a32e2514c6350abd186e320861a944f153c2a98d188d931b2425240bd845202f2512c635123a188c3d7811b8616046a50cc5570a9e329231dc6350c75220e2e088831431288e2ab8c8a9443153c2ab8cc8941b0bd41ef463b8b8e17044ba8a0c8b8718ec2e14a078c6a281c48e4a1f8c6a171a50cc47507b906860d08168942f285c667854d1991285e2aa85511ac1284e5098cc10aa6333a509c5550aae353a508ccc50a9a330a507c1ef037d1796247838e8b8b08fc2f285c4941b11d421c48db8b4e16b464a44278be6282c2e084c108711096213842506ed083646d8135041a1ee2505c5f30b891b960f586e49413333c2d58ca0940f1884502c2eb07bd27fe128816c93fb0a443d149fb9a12166c68349f9848e31924f5c1c113d51cf62a88d488acf10c45fa43d98ace1cf21e8c3d907a20c724fbc499127127d62a7845c93e712641c749f18b5233d2480c18d03d624024f6c22d045600e2101c3c1040616ca4f5c393068d27a61db809e89f713ec21949e58a221afa355c6ab1b5506be1db81ae92570634495490192021dc24e3c9c704c1273e21589ce93c710ac2148b428f5738ac3d549bd869e26f24efc1971b661e024e9c24504862fe24e7c42917f127366f58340938f364c17b49c58b4216ac6b249c189320e424dfc5ab1ac111161ab8444937b028401c48079a0616ac6ad479787261e5c1a045e58bca14f2222c445100d26ee2d685a519c926de1ab8340936b2e6c2d58bbe935f16a42d68ba4934f10a403249a58b3e16b45d049a386ae1fb24d0c6c10ed90f6e27e850707b51e1e0c68193161918961c982f68b7302b429d40778f0e16e2038c0710c4a01da348c54f0d211e561b08794933f1c044a7479583261e524cdc3550aaa1d2a4c8c2cb0592264418882cb059202f403849998a1e1afa4cbcb9f01962ee24cac551053d264e08d8622932301dc203807093130b9412d44818722247c240496b92d62df41218ba0930f07740ea825a8e57078439545379732155c5c744699b62364c234815b064e14dc2dc497b86ae0c9a4bac4b7097e0e3a1c1c557070525ce0648b848d731ae45d5496f86aa2076193881d0d7925b60f0817492d709141248b7292d303245c1496786aa1d2a35bc6b70e09258614e81bc92bf06341aa879492b7032c4acc0c516e5255e0648b7e927f155c2784779833e1de22ccc6610b3116c60a685b09183067c46048a5914a0e322ecc5a30bb118c62cd863081b30fec06c40ad843602b2107c20f127d234e14388d2920f0e9c48341018cba04022b5c3f90ad525562ab837e815312d4054406f859e01ba1e3c2eb078d00ce23d803280d3130c03445d18ba214f24a7c361064d176e20080ba81b30ff419a40ad87f202b406c856a894b168c2ed44a3894a13f425144bb89760e7a4a6c28f04ad250600581db02d124fe2b980ea927b2eb45e083bf1765160e25a85828b330fe42cc815086db07241b647318aa21cc249dc3d707211a2634485788ad7086c2b545b184360fe42d845db8c82176a49cc043075a0e3a49ac5a70eb924be0d68168925b0f0c0f7869688971104281844a925707240ac466986aa19a2029c149029a014a494c28f124f11dc07b457783de15442bb406f80de1312492c225017d10de21a84370639248e1d3838e8cdb1454336421d85a208740ef491f871e0fec1c8491d8c6a189a48cc4870d7515f62be891787fe0f82489c0011c1d24462a8845c921b00146c649078f42137c1c7476383161d8c34949019bc60562478c357031638d2474c1530aae368206acd931b620c9c06a815a91bf002c0ed816c91bb07dc15448d9808a04dc46bc1b3097b044425e80b082ab00d401d840b02a9234e142816a91970f246dc470f8a9e1c3a353c6a7015d11b62368454918b01f4170813483af07640e9825a83a307440eb825a8ed315143b448c387ae0e32460c0070ef20a3c0b54779806a035c3bc48af915e22f645e83c3079233a245eccfb078233ba45cc401017d22be5cf8b97077e2e621e3c4e10c3e0f1a453c47908ea0f92452c00f06720e3c391847309be12dc1fe831c913f0e6419246658732199419444c5898a02c244ec4c3016122660b6828d02d1225e00381a902d1220e00381a902d521f61b0832490e7028c00e486388120f8242bc2cd0f5d20de003819f10112046676835719bd203e25f831c901305a4164816a8e17145c385480786ae0c920d1c1a3030520161e183828ff312e41da47ed88620c9a3f4c39306511a8e35186c28aff08841ff83e107b6081411684eb012d08861ff857f04420f823f1c3550a760d043dac7150ed11ebe2b285610f5310141f0448189ca0c72074cd87090235c41a1801f02ee10fc074825f01c9))) (q (ReplayFast.packedGroup 6 0xf823c2c25b050a0ba407143c789a20fac32e854885530f8418582a886e318d42b083c70af6289207dc3c901f500de1b883e508ee00da30dc5a30c3519ae1aa87968c93010c712437386b61d543c241ad83d219ac322414f835a0dcc0a7431b8e9e35cc3ac41a5863606922ddc635066a28e42dd855e84d3175c16f82750c9219f413446498bae192242dc85b10ea175c43c4651819629aa269c64d0ca20f7418a83e088fb134426988f4852b11f414a83dc916f22dc16f82db119115b6561856d0fe12b0e00c801510410b8e171820c95031bec0b345678ace2a046654a6b980a302c2148bfe93432f4461382451809192616f8648847312140964231846208e43364789849218c40c689a10f11295e3928d870d0d0e861d0831c8efb0d543f643fd8efa295c6e683fd158520165358047086e0f3c3d047738b361dcc318475b81862bfa390c91303660b1405844a381962c7a169c3550d7901d603a85651bfa0b4a0d7c32d035e042218dc31b068907d627181f5093e128c023809509720e32350c54f100907d62718720816b00fc09b80b504b6144c35040b5807e07d405a809689eb168c3ad42a389ea0a8a563c47b08ee142c28283370769215e12d81d710ae05b2142c2c105092b1626f83fb06392b0e21b832b09260e3a40bc3c1068111ce08c8113058a1312223c68f0792111a06cc9390e52137c1d6800d0f8a036419c8473102e0c723a0c59b0bce1d02560c1c90dd11d660f58758957f169c2d08d62855b0d6c156860293330d6c30180a31332007255ecabb0ee208d46f24965847608d44b24abb831a08be11182611ae236c4117817695730e642fd4ab781862f2255ac0a501112a3635d8a8c8f1716ac3c546cd8186032c0638bc88453025c114809e8c6718cc1aa86cc8c6718cc626422f845e056a4b0c1c912c125964b2815a9567091460c4ab183922bb2555c0c3019630524fac3bf0eaa27d2554c0c3019616846134aa78186032c5e84a99872627ca3ccc7150a8a0d043cc83248d4f0d5435347978446271c6c3879693bf35741228c688d4f0d84596461d83de360a30cc0c30196307a263c0c301963042163c5271851049e0ba80810039041616384c7024e1874082412586120c1c058812501ba03da26dc27302e209a2014c14b0962034c014446793be05420cac195003214d44ef420d89b6020c2ba820c841f083c04182e115310e061f68573041e18641e6402785ba136409a4017802e09d42338026843b157c10e8562849b0ce41268332860716a42d68c4685ff1cdc6cf84210a2a0e0217ec2fd05fe0c0c077c6a701dd160e15f85828e9b135c1f587528a93052425a874d01510fbe115854910c501fe0a383ef00fe2a8a552c4cb08952a8e26c80509227244c70246018cc21802550c2c105ce096a3c9c5a90f250d9e3d0892306ce1f1254ec3bf03d6378254dc5a51c8a1af2200c1791ae61ba2114c40104512a667338134952f0e4c51c4a959602031458e4a93962e0d5458c481190222a461ad836119b12a360ad823504452a2e0f481eb01592486490815c951318146304a878852342a542c0c51a0d2a0e5f780c51941159e2b38cad085a2fc2540c9cf195d29fe0618c2694fb29f412182491a1d29f66168245180d29ee2158d0694f30b0c154830b03bd29de09b811089f70a44129444189f6110253ac13701c129ce0e4815c94e3044c16282aa85a7131c169812494df29bc5918249160129be1228243160911ae235845494db032c64f480f98ae0a74620472d8e5a203a240c72d09010a16396828494631cb451843d18e5a0f424c3c72d130d10de396843683a31cb40e841d78e5a075a452c72d1149008e39680228a271cb428943678e5a0d9a52fc72d1bf50c76396831c84b71cb412d493b8aca16ee11388628ab7011c49d454b80ce24920a7c00f02d2297c39183370ab6152c28d84750b760a440a74a6b808e241a534c045027a1c7a332c5150cc9279609b81090513038414480f68c1705744f2860a94cf0e9c3d08001066929960048e5294b7367c387492f800e24ba528c1c11471230e02388c294970e640a949898316056a474c42303c5017e0e4805e914f231c479808311251f8e0e4866c8dcf1b9c6f4472d8e5a2ac40628a508f8b0e9c19a472d8196030c52d46e98aae06ea373cd730cf51a5e14b88e88d1f1544347467983d21d922dac26f08a915b600d87c48a7b07a40ba450983d60efc34b44f9897e10ea279c8a707b90fc600781a707e200f2256c35512ed11861cc8d9686c7011c04f4229845202fa180c52107c10bee19e836281d713e418082fb09e615bc075872d0b110fc61128168842b2a540618a4a81a306341aa81b90fc60d040f183f10e1a1c5c6c384ad1b6211946ed815b0a7a05dc0ba82b504ee11842da822f019e092c37386e91c5a19e406884330ada105c11141cf842a142471681cf03d60342142c2851311298e31a891d0c46138425b849c94c3062c6f34a5f801e05aa3d7c51f0f5d1b7e36f8c83190a10b45ee46df94be1b7c5f14a5f886210ac64947b9881a0f8233ec67d0f71035633f818b01aa007a52ec5c70b7e11e414883dc8983158c2af82d109820e7a2fcc39907010bb62fc847d01ca0384176827085170a1414585c094b32964636480f866e0cd4235880e94b3032c6384a578752) (q (ReplayFast.packedGroup 6 0xf9c20380eb01b60ba412d8207002e03bc47d890f11ce235442588150cb6117c13a88f309ae00a2077c4af0b06211a00bc7a50f4e1a7c716858511ca204c3ef801711a103ae07584ef01de1ddc12a857111e6136444940ef81de13643ed815111dd03be448858d110d03ae075884511c21f6c47788eb11e612d422f859881d703bc0758909118e083c44940ef911a03bc45f40eb81d612bc21e879f08be399444488bb118a1f62013c03d0c6a16fc2a086350b7e00f42fb85f30abe287c148851f0a3201fc23c802707460c742498a3f0153023c07340278c6a287c2df8291007a1464297855f024216bc2ff808301520f9c203802708de03ac09a88ed111e238c47b890309b2052a09ac13509a213544454135826a1e5c479890911ce231c453833d070104d644688bf11d603be10788f881d7051c0a687d4804f02a41f380ef007a14640418635143e16fc14885f30a3e01fc297855f024216bc2ff86230046041c45b80eb08fa009c09a865d036e175c42088cd0bc2233a0dbc83d11f903ae476890511c623dc48188ff01d6135c0a5c45f087902a601e8519010602a431a855f0be611e450f85bf052204842c783b4826b243c2eb88d4815318d450f85bf052200f42f9851f0a3201fc05440ef807a146404186350abe17cc23c8a1f0b7e0a4428f807f024228fc48e8a0705d614044c383b5015301e43ce80e2810700f431a855f011e0dc203fc6af05ca09c2011c2e70045014602683b4807b18d42af8a1f02420b242df82910b5e17fc09a83dd052a27f452e850b09fe115c0ea846f077a0bb41d689c1071201fc01e8df1078e15a450683df05de038a01ec389030a00f402880830296006c17080ef036e02a426883eb087a0bd440140a990de02a44e842f58296134421e887f12ba12c4069808105f906de43d89e1015306dc3d580a881df1ff443b89d913ae270c1fb865d01dd0b8600d853509462cc2041c185007a11341fb8083101620bc418882d10521984077c4d10a91020e1fb814d010620d441984fb1055020e00c8535166203245854051871201442268821104e208c412881f029a140a03fc2250176096c02382f5013d01460a5838900fe14c40288525141901fe0a583890a62014417a827101c9014602889b10fe226a44d989311142198425a807e80a312c406980510fea26e44d589331146197403fc2e100fd014633080ef0fca1fbc3eb83ed05c2020c3f9814b09a20142077c21904fe005444a83f901dd14c63e6886b10ca21a443688670a070fe427dc4d10f2d134e41380d313650f1e28183c70fb2239c47188e511c212d426943c7878e13ec1fb865d0b0615243d38e2d0ad623fc26888ee878f1f743ed83c70fc1140e42288430f96211c424884b09a20fac0a6843c89f723ec48188f3121212c426944f78fa6034c3fe44db8152034c4ec44d389a216c2226c7c70f761f0c3e083c70f910ef631a813514ba287c2df829107ba157c1de8627070a0bb650f8121059218d42df829105da134c2ca43bd83aa18d42df8a1f052204d41ee84ff05d616041ef42d598820afe065820d818a2f1a0eaca1f0c6a16fc14881210abe04d44fe83dd0c4629740ea8295059217743c241d5947e18d43118a1f02420b242df82910932144c17681d50b29041e0838388826b18d42af8a1f02420b242df82910bea193427d825b0c9e188c51f82a70972127450f86350b7e0a4409085290abe17d427d8e230592096c3278623054e0e2451f84b9158a0ba4550828505aa17242d785ff0992137401382bf09ee180422c820d029212c426d8135116a258c4f780830cc20fb455141358cb6162c3d987b70a0614c43a9844d077a0fb409a88b089b725f44ea89430b1619f426d460188b212bc3cf87ad1cca1bac397858b0c021ec40a38135087a113426d83bd12891ec632e883f116620ec45446018cba25fc430883b131913de164829104b60b542d784f7095e1e7c3d68e650b16272c4568953010604d227bc9511156279c17189c8832b086c0ca42bf85920a4412d82d50f7a09cc3d8858b10f2252c4ee89db057e136c27b81490c011ec63d887b304aa13dc26d8851015225223dec9851136246c1718978804f1ef441e858b0f621edc12a8531095e235444988a7004e23ca41ec905121e23d4485884d08b2197441dc3ed0a911ef647e888d117e0b8c475464d87460eac18e84930c9a28fa03ec83b0f9e01f4427479788b210f227dc12103a618d42df8a1f059213ea2f0c45f0a9112be2578570887b1974257843c8bbb0c2c52045958a0a142c1da4593844e0f822c7c2c909a7076c129443d887a09542b8447989fa12e4503446f85e6008a0cac27302e206521b8c6350c4628fc25c84e3021a1272154c4b909ba0c72090c6350ac216fc29f8a3906e228fc25c8a1f0c6a158420285bf052204841ee831d0bc2177c27180e68457163c3e187bd01061efa106c871110a20f442a885f05be0832090c6350b7e11e41b88a3f143e188c16082910456048415482ed87ca094a154c5f508de28e425c86350ac210141da849905521494176422b88de0b042b0829104a605a4115828504b60ba40734371947218d42b084050b7e287c26984b909c20c742fb85f506e1134e51c86350ac21014148891d05820bac12d85950b26134c2ee8a0689a713fc269411b8236) (ReplayFast.packedGroup 6 0x30ea129cc2b0186342a116c1eb1aea1d62115c19b033a096a10cc19b033a28c4128825a842f0d543cc4213866e13e419a413f800e05a204fc0471186156c1eb84b9065a027c09f849e841f11242d9420b8a9e0c32103c4e50131073e3398b58836b06340f48dc081af0a04321408d88522072027c179076e0784196401f86c2064c6e0829f0446117428b86c11bb6121c2a2801d003e1a4c027853b10fa084c1f9827b056a073c16d81b4807703441564035800200ec01a808d043e035a08bc611022d07362aa81cc83ab1554132829d0dcd06de2d3826083330d5c0974005800a396a0cbc4d9026106562e3856508461fa20a8c3ad118505366e1867a82970d84439414987aa0c720a3c3a91185051634d80888287167c2d48d1c821b09140864135890e1742090c14909620fd2086c19302b5042e531801480f316bc03c410780860ff2080c54f1b3903be2aa878a81c7154c3c940db95222a4a069c50114d102f600387788177153430d4037801200da056c551141d02a62d68abe813b12e4562408f89da2832041c5510dc9020607683b303b625041f785628063102c01880bc80ff2654338868e803718d400d407d8c221592016c02d01bd01e6535842d08623372037c429095900ae23b80e48047008c678802b18b9019e11687b880c303145eb405187ae270201eccfb0073032c6a440298316009e0e4831a8047008c1218ab2804727e45e740199942032461c40179b860cba00ac6350b7e048400a8227002e14fc2be4017943e048400a82270c6a16fc14882c904b6009c14282e90032005c206853f06020f8414a85251c46163c129892502ca00ea00cc1210c6a16fc00a82270a8e29742908862802f287c31a85bf0052006431a8a1f02420b242df8291002a089c12d801b0052009c1758a3f004614a471185df002d00a631a85bf0a7e0052013c6350c46193c329853f00470f8428583dc80370bcc17386228033148414a89fd01c5005e04180e2802b18d42df803d0be617dc28e80150c46042c31a8a1f0b7e0a4401e85f30a3e146403f855f005217dc00a862302420b24013846f00ce023c2a0854301c60b2414882530f3a059401c40158c6a287c2df8291007a17cc28f851900fe0274054809d143e18d42df8291024200642af82c9007a17dc2f98029004e008c033851f0a3201fc2a08543002e14bc2d78a3f010600541f3831d00f2038a00ac06f0522008c16485ff00c2086403e80510f021ddc03d8db304aa0204115827f04a6055c0cc856d0036005425787f680c3018410b820b09ee1efa041c79d0072000404d80e70103138c174810d0289018605680610106214a030c27302e2018443d886f110220342ba826880c301843d2837b032e15b40698833106a20ac2688080815b206c4c080d310b9027631a85bf007a17dc2f985190a3a02ec0568a3e8107251c069881880c3136c2c1883480a31984030807d02921dfc3bb82550b06014404184d3013a034c258874d107102ee2738a04803300f428c86350be6006405d8a3f09ce281a05dc0190c6a16fc01e85f70be61474056c4dd08a90276231845f104d020e4d989d913061ffc0ca894880c316143ba877f0eee1eb40308255013a12bc0418050813b1f442b680ae8107221442f82df09ae15bc2c4407d8432161200cc6350b7e287c14881210592157c01e85f70be600a4013802300ce147c28c807f0a5e16bc2ff8019015a0f9c28083a3140e187c083807d0106216c25787a71c5a127428982070b0a220442e85d710f5020e31a855f0b7e00f42fb85f30052009c50f829102420b2401180670a3202b41d18501140e00642d780da80fb18d42af85bf007a17dc2f98029004e287c14881210592019c28c8083013a281c28f807f0a3a150c00b8393038216bc05d807d01b7040407c849c817732646468b8d125a31d203ec09d00fa2ebc6998d4103e20f0c427407d813a02ec6a98bc5078201f205dc0bb176a153c1df878d0f9e21bc42c8195109d02ee0f883c9109d02b631a855f0b7e00f42fb85f30052287c148831d00f2147c28c807f01cd02060a4865d0a921e5c22d89b080f3146404784e3147d019e20382250a96019c05d831d04b601e41da814306c5006650f86350b7e0a440908023007a17cc28f851900fe15042af85f70052009c2a1801700a2020418e84c90031020631a855f0b7e00f42fb85f30052009c50f81210a86005c2a082910a3e146403f802300a2147429783e70a020e8c50380830c3e027404089e112ba262c45889ef0bae0b8a040c21901de16143bf8533015901464d6897d12861fec0ca89d0803300f431a85bf0a82157c2fb85f30052009c2a180170a5e01444dc880313c227644ae845f07d6006410b808105f609f405740518c6a287c2df8291007a17cc28f851900fe150428e855f0bee00a40138543002e14bc10c83ed01b61dfc29980ef00a236fc19b808300020264056c0ad0ae602045bd40ef8fee20043f587e7067a05c42b98c8880a3086406d877f0a661dd430983ed00a202b64a48951126e116400c82fa80a30fb42b98081079602b41be805081d7189c270862281b70fb42c240298a3211e2013c3fb158a297c51f40178c6a16fc01e85f70be614bc2af8a1f02420b2414885af0bfe009c28e85190a3e150403f810b0c4628fc01181070552))))) (q (q (q (ReplayFast.packedGroup 6 0x26942314163947228cc1c9858702c5136e29388ae85ff2e7c1c88462837f12740f882ff1a0613942908ca103d2155c33c81b50ee2070436586c71b3e36040df829709b627ea272cd03031a286452a87710eca1b2c36186c70382367c6d88d81194206fc14b84db1a0e1db460244db923a18ac51c42ff893a136c2728521031a286452a8dc10ee21d942cf86cb0382367c20b841d083e0bfc350839314723452272c1f109b1136e24e81f109b2124c0f485570cf206d43b881c107a6105c20e841f0d9628e41c982fe89b3031460344d58aae083a1f9c95917350c8e3708cea841736544aa41f188de127428c81f10a3a2e5c28d8b9b173e153c1f98ba283e3135426c851b1a0a328468481f10a9e0f042ff80ab0646082a26cc51b09b2155c26d84e1841e345a26dc0c50aae0fcc60644d9994a153c1f98ca889ab12d427144bd8b0e15da25ac51d0dc1046625e8118841f083c2d28e44893b0144225ccf7018a300a21ecb970a462e7a15cc3c3057110be6eb89b6881f07c42a78dc087a716942cf8d1a878f167c67843918b4a16b45d1434b8192103a12ac4e506960f8a029c35b03223822028c05100a508b6004898e80a3014424e806b81862f42029c051093a3182028c05300a21364028849913e612d402940518d9a014c023849d09b61264650805112463372028c499138227cc1e98ceb00a234141c983b70372340c035804716b20e441e38d0704923012029c49d08de014c4fb86cd13ee3102029c49d00a608b412a89f301860e9c608425593e60e9c66e422d893a11bc12a8c41168a2e042068c510a363154132822d0a32314a029c49d087a13844e089f3093201241db83930372139c27686ef082607a44e083b713e60e4c24c80490a360e4435481c90186309c122875702ba2a3c1a983510d761afc2178d870d1635c42888345011628d402984d515be112a276c393063e11345ac83910392341c602807904922a3a273c4e91941138626d846f093a2ada21ec49d09da139c27b85230a3a13840c6843d08c608f46b744e196d213846ab44f7893a139c277c0c3182913b627384e981862fd2273c44d09c7147467544e183920f1c11a873089b711bc24e8c4089b327cc24c806b9c0a01ac489449d893a135e4fb827a893b181c24e827a89a7126425a89f28993032c67744bb8196327224ec9f3093a126425ac047026e11ca24ec49d0ce912c60e4818b0d4614f224ec0c501961274257827b16e61034603851b13e6126402489c1076e07a42398c0d025637ac38d44af818a032c5f744a3874e27ca106c46f041912760658493018a30045b98b3f0a3a10346034493818a2fba245c3570f3112160c8846289032a2c00e447d842e1afa04dc1e10135049e0c589b706ae049a23cc0c9050111de28c8c0888df0324148446383d615446e0445b900a005222bc5a50b5a33ca226cd0316b22e6c2068ca0887b2dac664840d177110b62a881eb0cad0e461c8851b0a320b8a20ccb9b0827030c5bc43c78aa207241e3815c881f031c675440d839219e212ec3bf04b9102e629852318951026229834c8803310c2918c3e87fb09141b643f196120fc45c043fb86b627d21fcc55708ba1c5413084650cfe064c1ad801d13ea098c40b85b887ef0d5c4db80d50e19082e0f583bf1492117410587150bae1a1a1f9c5a51c8a1c621f8c90d16890c8e2ea85d306450fbe2d3826502990fb61cc81c90a110f2e0e4873086070c0c1e540d781ae180a1d4c10b052e0ea21f5c5a50b5a31121f3cd87136d0da61e089b6821b0da408643e19b6226221eec3b701a10f2e62b85ab18810ed620b83268753005421183b4857f0afc1d44317877e0c5a1e3cdc71b8904ce2a981eb077e0f1c1e5860f0c2e15e4099838287970efc0f58553153a06fc3068688878f07ac2a98d831b4e185410543bd873207921dac1e515da0e4c52843ab869e29121d4cab718810e960c584028743108c00a40e1853e09843a586c108ca108c2e2815a81231124304403780120dac34a80fd0426113c01b8477069a01741f880e10122176a1c4c6bd0f6a1bb2037c44900dd04be09787690dd902361ab808c87031c044d1437b8dda24640ad4209929e08243c843238d0e0efc03641538a2a054c1a1840f08321adc19141538e1a1c446c987270646104c0a94371927a0dc46a883c11a7d0dc61e483c31a5d0dbe63f80c317cd0d8e542833d819629fa18ec0c317950c360628c0c86030efc3c142fd94e2046217dc30b05550bd616082aa839b0a740e6422d839208b20e6c5ab03990bce238807c85df070439842ed890a122c62042e986b636143c842e3947e13a450342e19276157a16fc3ff0812299a168cdbf12460b442b14149879e0522168c2d109750b6e48b8a6685b300340218366856313f427f843a85130a240734107801a041a154c3a5074101f61d583a305521202034c06900f90a8e26e84e50715087e0eb822b0aca0b340b64099875e0dbc0048334804b3814022832d0132087c012413194ae1c3a055c55703d2100433d86e701560ac436582d91b3e0e0c4aa84cf095204c401786b301960a8a164c6cb0f21050e2d68142856b03046144291818e0a060608c0484ff0eac1d1831c84fb30440618cdc84f7031406580c9178d09d60c8853a84ab095400c4269819632b212ac0cb018e) (q (ReplayFast.packedGroup 6 0x1561cc8557067601546bd8749053a03bc29183b71bd235b40f0840b065a2ee21afcb4516e201140e68b3c8243001c001851d0b0a04846288045176e155c1f7835d8a4e3562090c5ff000e000c2ab80550b4e048402281730a4e2ef20b9c23d04761b9a090c52718a901561cc80070aae004c19d8d7b053e098433787490a5a376c6c984cd0a4e0c94194893f06ba0d7c253848d0e8e1d142598e4b0a1a0f340f587590382071409f80af030a01540b98adf0241161600380030aae2d140228b3d07de149c5b7458181ba1b320cac2410aae131c2b9846f0b0200ec2c28589032a14746334195832a162e29383188b13162463585ab053a35b42918c688b13155c0e485831202148c6b0458596922dc42c1851d16d1160e2d58aba8b0311bc06e82be8afb030c61545758b5616b469645738a5615c6065856d81862f8a03fc1c900fd10260e481bc87a310d421b83d108110ae615c8d9f01710ed65c58c91076a15ae1e1854f1b590ed646d8c7c81530ed4054455f937634ac2d38cdc8a97360c6d381e113d115262ab85551a01151e0d3813e8a87155c281453f81862f82281c503142215446aa449d893a300a299c0c3184114be2a6829d0c39140e2aa8a1081fb0a746b640b98d961b74041405d86d603f42e78003080e017405c44fb8aae153c2a98cd48987108c2db44818aa62ff2233c29d1561117e122877287a7155c2a98caa85330a64017808a8437086c2334079863e01e2168c3a705a10b6e43182da824b130c09243b58b5a0f4a13ac3a70ac9007e0ab801e84970a8415d415b803e181206ac19106c21e4424082748077007c01d406b9b46255201dc06b18c1007e06a803b003e056c37740d5803e014412580d5183d092e06a803b003e2fd40c6855702ed0356061803a81570e4c34b403b8496007c0ad80ab1a06063465083b516b2375466e835508be243458e8c05007603541db86c312da0cb222fc01f05010ed600f805119ee155c0ad8d03031a02ac49581c9004e098c35d8a3d0eca17f46828d870a42097c0f0829713f606bc085428185020afa125c24b003e33ac197c5231a09092e00f815b0156092c0f58d03120207242988b59163a375466e8c0514c2033c104424b803e3282121c5271951007e065801e81d3090c215879480cb092c5298a4f1429007e0558065003e3754339401f8926140c00f80ab039224ac51e87650d76097c0f08d87019206bc15f40658d3a140c032801f01560d5406482bf0926155c0748d871ae2195427c832e81d31c0c1da822280cb007c0ad80ab00a2327c67c8cdb031a0d540328b57121a2c6c22f80e908561c0c4bd406599b607244d38065074233f225ac5a51a21007e0ad80ab003e12d427d852719da37545aa81c91202148467744fb896a149c64e44b5803e056c0558051092612d42ab84fb0156375433985570392140c0c6890104c616942918d168a07056c26c44fb99da115c0c68dd504c62d5225accff19d216946ea8b570796148c67d43e1808a374a00fc0c517fe007c2938c00803f117c25a818b02b6301c5f78a53149e30342ab85a504c6098400f83e089d3063413144b588be056c0558c0717de3034580818d0aae1694131850288bf0144601442f8a9e0f661df841a80f329ac03c8a7a863718f4682422f9226130c390417792ca08ba0adc31b0156104c022815b1ba601441ec842f0866155c271818b018637540bb8b40885f0f64274831a87b3032c18dc15b15060c6c0558413008a374c58e818b1baa2d640138536863702ac6ea80ab082601146e984970316031459f81c9063611da0bbc1c904c608ec3a14025826e00920adc15b096a05dc36d805108be138c1ec80c303162fd42ab842f184a2a342908d710dfa30a21eccc1f1982090c53081eb07b1138e0618b0282ef12d40ad8cdd082602ac2718b1d03160d5c60280d50e1a1b0c304817709f310fc12f8108896b032c34e815b096a13e406584970316124c21780c508ed125e0628b00827b011424b813d0225056e20984fb0a5e056c299853f0a83030c06e8b408a7f14cc06e8b588a67032c257c0c501ba2cfa20dc2231b4e361c20d834487db12bc273415b8a660fb436d80f909d2056c0cac0c303290fb666e8ca107da14de28c8d048a6b12fc21c453381961a741cc84930aae191c20b841f1b2d14be25a852e8a6324345ac452f89c6117e061845e8a07243459f44b5819612d227dc05109da13e602884e489ef1394276cc1f018633da272c0c50196300a26dc237193d12765ab876b19f9118e3b38715136d10be1df842f0e9d0eae0c283aa815302a44fd441384f60a4614882be85ff042c53c8a3283e3032c209415b839208f411a866c815707c40ad80ab082506562ab829f08ba14b436085451b3e06520f8c0cb02b502ae17f805102b618642ab81e902b611bc2ff81f10196030c0558c2302b6030c065845f8a3a3052219c0c3183d0f6628c8d4885ff056c120c0cb09d108de0618bf283e3063455e40ab878202ac2ab81e9047608dc6c141bf8b4e33320cac1c90732292c0ae805906520c9425382450482047422f83d90865056e0f88051093a06fc5cd8b9d031a2e3c29b82ff02b614841c8415b84c611741308b3b0a8a36c40ad8159047e07044b58635147206541d98b9485ff06345cf890103d6070417f84db02c6) (ReplayFast.packedGroup 6 0x132425d821d0696313a10ec21704961a6210bc0c5183906f60088525043a1b4410e8011037a0ad462a41bd843a147c0238243037a331c6568ccf06aa103a0dec2430a4a147c10e8a17057200441898047044611746c38217037a243449c872908fe0edc15d82a108f631220dec2611b261d746c081bd0542047c15d81c908fe2da45b18625071d06f63ae8d81168a072440781bc842f011c69682171ab5090e28f8011008e090a10ec01104f5060668c8555194905260618bf68223064c13140218b4a16a46a240118a4a004401185290022147c18c8021022204866828d19181232946708d0d0856266a088c01101d3032c0618c248043147c0238dd507c2241c1d38283055200841994023899234da008c52900223754486851f0e520edc01180bf8dc61bc2011c2b9004615a450b854d0aa22c546558bfd196203a466940238632008c05f8d031a162c741b98d08817f030c2288c108047088c6c380cb0e362c944db8ce4804311b413f40118a3e048415c80471ca604dc239847f092a123c0088a650a52008418c826b04da12240c0814901e6044453a843f08d61e8c2e1802308d202fc24d8b648303011c09b8e53002214a40c08020817f11a41b6849b19690046023813708e6125428f85691ca6004429482a9079a142c13680a109120e1418882db017e087404b44358b5a27c21eac9c51a1616746834333886a0cca154c047093e0f540a482a90bc9127e02380d305520e321afc4490bb1048615c8569008e394c09b847308fe1254247835f0a52299418c820704d609b4244851f024203cc0888a75087e11ac3d185c303020edc234849b142e362a234c7330e6a1cdc24189110a9a159c65589d31962334c2348cd68303060419643cf9a06271c66e435f808e04dc23984950a520f34135826d06be12241e78385062202fc04b851f0442087224dc421018a19421afc5290142142c1af43e78ec2088c1f38b308927075c2b1447388e60e3a244c2ab11ad114e229849e88f718cc4db879b161111be13580f501bd114e023850107aa1c7a173c2e7093613fc4f244518ec2113661181298196301a088c12905ea0442144c4fd0a0a1154144443d8d9205e2125c48904950286050832c83fb15340fe440f8f3213d20eac35703a9102e275828881f7112407d440181e6114453a42d18f42241c16882df07c50c160c2818285cf137424d850508a9018e70280630021072e0e5830480c704dc01f81b312260b1403182ab05ce025a1f7c35707921d4204ac9c1012a0faa103c1370043037c07380f30042081c22a43eb809227cc24c847287b72a6419243d1938227cc1db839308890f3609b86d302110ed637f8108873f39144db409d880e02741a4436b9b021c9c077432b933a022217fc00905fe0052117c68d0d161c4439285e8804b08bc09b804508e61c84199850707b6009217fc5bb05fe0cac4f687a886bf04dc07b828906be0f5422a435f826e279406985b501bd0d7622484a485732a9c54442838092248c168848f05be0b6c2c98311073e09d213fc47b14e909c61e48576849b25bc5eb4243874e248c483849f0a0a141c4ba824c841b0d6c14141d58f321172050c71d0691026e050809a8243011c0a4827f071903be35083c303de290c0564055818a33da01bc0550896006609081d50a460dac39183930a4e0024077805508de083400c85a507d6345c702824305720e4200cc12103aa03bc02a846f0032002401b8e050aae0cec3ae8223127e36046b88083087900de004800306d61c8c1c983e5097e0cec20082b916fe00dc04c83d08033048400481d50a460dac391839300aa00647028ca50ad62e3a106c12100120754291836b0e460e4c077805508de31046828e0519420ae45cd41d588de015415f81210012147407785f1000601140ea820d04e216a41ae835f003e07245d286791a250d7e2d2852718c50d765a3801f16c109c602a80ef0242147423782bf0be200240018045041a075428e84d90aae09840628db104e224ac5e64271968e06d459d420d889a31820eacc5b194209c46518b8f0b52063420781958a463292090c121000e03bc02a846f000606540ea835d041a03740228007076a0d7c1e6852707210f362d283990a46149c15c8d16876b2cec49f85a50a4e2d7a106c05504190d7e2ab815a86bb001c0018c3d008a2e5449f85270abd0756237805501de048424981948033015400c4195800e000c6208cdd01ba01145ac8ca117360e6429182b91a09056e1cc864682430154077846f057e065409081d50732038c0ad834d818a303a138cc5b003e32aa0eac69d02410656257812181ba31845ac8ca10242049628e8d0282430724480832e81e31a0463e40ef81de14ac34140ef80aa14ac63e405d818a2f8202ac0cb086603bc02a816f06d6002423782bf1c0a0cdc02e80f301e2084c0908099086d0486293812081df032c077412188a604ec1a680e709be09c41728125022903be02a800906d611bc15f80ef0a561c8c29385231c0a0e4c1da40ef81de149c09040ef832a03bc2378055057e0024702852b18b22e2c291807f192106562378541057d048629588da81df14ac638405581960904263857308de0654003851d00061604090835f00aa31446ad8045176e07541ae4055800e000c2ab80550b560c0c0b98045177d))) (q (ReplayFast.packedGroup 6 0x34b40fd8b3882c7032c0618c1f0196030c16c8c2b02c62d0212ac0eb0826032c061833b183e012424c89c10a4a247c1f1825509fe102a145c4991382149429482e284ff030c5be408787920af4488402f83e203ac01780c30196021c1e0833d17ea155c6088b0308c614a461440878196030c1458c1e80eb39140fd402f81d60a2c20980f90482030c065833d183e17c42ab83c10b42091413f8087053a0a6c0528d9f12aa0e0c2548b41014601d401740878aae1684122808705371afc3b3815d039207b62948b6e810f17fc2ab83c1014a367c4aa8383095200bc294808715ee2dac1fc851916d1021e0e480a302ba2cdc6d881b6805f022404381ed005d0a2e0f8828b01d60a6c4e282410186032c6088b0307de1494612429d95ee2ce403ac55500e90a6e145841301d60cf414d89f7048a27cc1c989c1076e030c0658b03053a11145b1429d8392182a14dc9f3072627041db80cb195a1114588428b81d60cec2098049094609d2141c0cb09c509d629282d0840f081c16a423199c234140488d16844f33f467b819919b505161e481ef028a1a3a105cd11081e344a103c6cd08f107ee1e489b683bb15544b041bf8b5a169c5de407592c207246e44031806201d20b1c5550b56119a089c69d19b9044601b8496821b032c2be40eb81d614ac191410b800a2d62082c3c303de058c0e0868f125a1b641c982f9097a28a2075c52b1555035e1f5891f149901a62d681be80cf1c0443e40118a560042012ca190aa233ea010c0150c6a03ac21b40118a4a14a403382b9040e00440128ca119d633dc01080a900d2337428f8015084634141df81fb1a0501a66508021015233dc68283bf0022375428f806916b2340c17f81c9055a2c72010ccf71a0a0efc2a7802119ba0c0422e8b590e2a26dc4868b1c804333dc68280111baa2d6406b8d070042301206bc0d71a090096033802509dd035e2a7824a804b019c10380d719923304666854f077e169c0128cad060211745a88715136e2434588402580ce035c66685a7040e33046648dd504ba11fc01286cc81af019c15c82070022044451080d7021602a414f86c103ba1b3422e8715053e1b043ae8727020a044c28f829d041635746ab810d121a2cca105c0f908ba1c543ae87270bfe0efc12e870f136e12a41ca83210d0a1164265848d096624345008a0307e9044e28f828a820b01145b58b6d16c60efc12e870f048a26dc23f839302ba2bdc09b81b30382044c082856483bb07240ae824513be0c04694410b81ae081c03382b9022228840088015084609d42d3855f1abe0efc332820b16de0e4c01f8a391452070411381dd04620a0c15f810b053623746f783050bf90a0e00a851f050635641ba857f06aa25c213ac011002a108c28f845d049609d4145829d8a8a259c4bd890d16610a2e69283f9121a2caa13acb6312ce2da2125c75d1b0218d4204826315820a5c0c281e10d5e060a06bc20700ce0ae408880d70d9a02a46ea83e104ea0fe428f824a822300446a48d4d0b4e044469189110a8a0a2c6a5824506da2d9c4868b2f1346307a145cd490aa2005421189670a3e351a088cd4d0b4e35246ea8b6701ae0ff46a540d7802201a436640678a4a032c15c80d714320a2c64e8cef00ce33c40888cd90852167c0f2874b07322d544868b190a3e2042088c59f1baa2d540108c0080cf035c065828b193a286410380110222336429480150846115c0f283a90726011428f8a290afe019c1a441118022032c1458c9d01ae286415c82071baa14a428f8b5508ae01a417f811119d90a2e06580d70c7a28640efc10107b1035e06582b9040e327c6748cfb0aa2035c67e859f0516336c21481de851733f42cf82611b62375424e40d7993e33ec2a8801101ae336c2948015084633fc2d281df92ce147c67c40d78022327c6ea85290a3e2d5c67f806919f20bfc0e4844901ae2c6a080c41d083e0402034c635002a01146ea8003066201a451c8a29027a089c0ef8a07060e0a944c942838c6a0a2c28986ae840f004410382b905063284675851f1a060a741548cdd06aa0a8466e8047002a108c31d823f0f2a248458e81c90a610aa622d82a18a5202a214ec5251a0a154414e8cdd043a259a14ec5251a0a116c6838dd5180a00845ac428380220a0c4fb86cc8507004426986cc84ff2d044d0836c84eb2c0c5998af700422cd2125cd5716d229f41b6424384ea164c6df423988fa180a088c11116310876211801500f1081e00884d7040d085e67085511935081e269827a832732a4653835b03260e220dec3d30a92327a090c54d0aa232aa069c4fb0a05018e26f80d2802314ac294806300221bc2010c24906d9004603184bb0a4a00440318a2d004204840628c17183630046098641053a08e2090c21700c704840318290824309ec031c52900c6004429284e714da03145fb8bfd062e2fea031c525037a00442a18045026e14a418c80631ba613b428f820708fe09742a58121053a0872103c137008a06cc08982c505560b941038002843b09746b04063826e004414482e70e42375403141bd8a52004406280cb181a30246078317180500462948010825b16b42d48d18823f16b42d48caa8023004429281bd14560ae410e8d3d196a312c69d8d370b4619041508995025a19c423f811f039224e45b2421d8a4a) (q (ReplayFast.packedGroup 6 0x7545d5427199d616ac69e41cb839632d20cac195193909761ab8b1282970d840a5870b113d095605485210415092e25a8d02848702e41df875482a70e640a9423d856a345a11cca5b017108d61e082e884630f2408341ad82d606b40b6422783a205a210dc13701bd085e177892e841b1544106421184220f1c67542118b5a168469c420f814607a405c83c31569020e3388ddb010508363ae82231b0235c4041420b9a2a167c68240fb855216b407d4207937e3412101c04505f906be0f081ae83f702e41df87151b3e25542f1834083e313c45cb41cb8a4633220d6c1c1030a06b20cbc5250f5d063e2aa8582813b142c04e411f823e282205ec0bd005d040e460802e8113021462c401986fa0062042c011005d007605181e90a2e040c6ed8671003a0224042867b0c8a08440c782dd0396065a0f6c3c11b4d041e4db80a306550416510873c81af12045f940ad8dea0de203fcdbf05be090a017c02f057101a60fd875c805f00bc1f9802f03e1017e607855517dd00be29280ad01d6017c017801302de0414083806900fe07b406e80d683f71a341b541ed8a2a031420f841d0406300a034c0ad01d60cec08388af00be01a40f68d0519ee153c3b0851f1a0507b619d88af018a300c12a8c0880d303ac19d88af00d2337203fccdb00fe3372083c105015a017c017801301d605bc08380050226035c29480c505322fbc0f1c5511811041e0ef828b05410416056820681af341465080d716b102b629280eb03da032c02f8619020e07ec28f823d0b56032c0618aa9184a0f0408283551196078c38884231b0200540568a0883f7349c2ba820b03f5041e07581ed018e18641e080cb020e28843b0851f198e355c297825c820b331c0828d5a8417041465641fb8b5a168469441ed8a4a041c017801301d605bc06180cb000a2d045fa8c2501af072406b410780be131a06bc68f028a111c36c86d706aa0be46d8827102ba056413c821a80ff0404670406999b60954670405f80d2017c03f8b9b0a520e4203fc06900be2e6c075802f00d2017c292807f17320cec5cf88af04a901fe004807512ad017e034802f0a3e0024075807f020e0264292807501ae0cec4578e0d00be077e294831883bb07240e7405f854216ec2948021072609d414b8b5900be328206bc2a101ae0aa203fc069020e00bc004807501d6149403f417d8896155c5f741639942155c67b407f804a17c436a8cfb193e01fc5ab410780d2081a012ca19004a327a077c96b02b901a601780eb01de01a406585250a3e00245c881070a5206fa083cbb90a9e0efc3ae81071b020afc7068b3d06da07742948245177e092c5dd4107976e2ee42a7875d0e4e05f46d68bbf072614a419c85bb177a108c22f8bba80d31494075802f01de032c00486cd0be2288436a85a7046a08f403487e303d901a6294806881f716ac6a740ef8d9a00bc065822d086501d60248366805f00bc1f9852501d6104c017816300ea03ec1e0810706ae077c5138ab9144e0d5c1e089b703c60e7c38884170d1a36043938d0516b2010407741df87820d5c0c9c21d03c5041e1e082ad19c103ee5908b1d0a9e077a03ac52500e902365b08555169d01d60b1802f082603ac083820b01f60d5c03a820f0a520c6422e871503f501d611381430a5201d404640fb841603ac66d8ce119ba0834145852919ce064c07d8ce4841b33841e48ce30b3e083428f8cde841703ac10b83570576083c14e852904160e4c19287031b0e07ee0fd8230841701241ab833b071a0e3c24a83e307fe158c0e082390a3e082c686420f8676005410788e885770d5c11382bb0a52023215dc3c90a9a078c5438d1c811b341468a808d1a2d089e1ab833b041e26dc3868d9307b6089a083c0eb163a0aec15e8529020d0af659083c908ba1c5438d852916490aee5908551161d0ab615d8cdc825b04b468242a999ee16a4680419399ce16a466e414382860f520b1c0eb005e104c0b182a90a4a0f0415e8529055a0c6451382c503263412162ca2705310ab61e0851f14320b141ad82ad03822a5c3bd42c59a1a041465142bd963a2c8415dc10104a909d60808274856b169468242a981d6104c0178525152a112c19d8049074e241c3d083b707c60b7c2b181c10a3e0ab40c0c4d91a0504860908180853b33ec2a68d0085372c742d48b268533117438a80c505320f2460442998e360c3206bc33b0a4a035a107c3b7138222f2083cb1d0b4a2c9206bc44b0092041c24c80d71381064e3ae86d50d1a3604393800101df03bc650416381d6058c01785290152064c6838ca10aae1b5414f800d0d8230143b58b58832714a405480eb02c60f04017825504ea0a640c9829b041e1464688429b8aae14646514299961e135459242759432138212ac54f0835064e1fc819282c700bc20980eb0676058c225804904e9058e251844a805f07c4075824102c6032c1e0802f0186095461585ab053616ac061855708ba1c5414c8d27136e2cca14cc5570a320f9c608425581d609040b1802f0186032c61585ab0186155c36a8467001a2d02017c02f0482058c06580c304a909760f78557078236b414f825d0c3a040c254829884ab14940828c2482c7090420980eb04aa032c0618163183e032c06180490a520c640868b030aaa032c06181d518210a6e488852f0e2a) (ReplayFast.packedGroup 6 0x4cc59040d783d208d2041c3ed0106014c22540838106006400e40b9818a340a041c191003a014c003823d0496020c05c8ced0422085a05cc1fb04720e640894083800e155c0418c0104221cc40f881c101ae030461f408383f60efc11c82430172020c1cd839707320d6438a8d9f132a2ffc5578aad19c61a1c1c180c50b362a92125c23d00a609540648255034908f602981ce841b08345ad423b8186112a0c8c143032108c65a883991981089e0058226841f24a407b8ac7067107d6236846b066d027e04e855b1186027c25c81f508a5082619a8df9067107f61db8348838b22742628338834f096c0eb854682e70d0c1a2837106aa190c57c82791651032602980c90aae112a064c01d00a605cc0648cd883230074003816500a6073c02981a500a60c8c0de801d02e7044c225815b0226001c225820d06360e6409fc519079d014e1f680530b5a145400e800702e60752029c05307d9019e0228e1e80a7007406180cb000e019c49f805281af01140038897027e05b40d3851311b20b2c53b40a381fa28e2029c291131e307a00ec01d038a2a5200ec3ed003a035c0e28113001e058c0e780a300a60c8c291831b041e0642029c00f02c607a402981fd0a32148412541fd863602e41e48ab483c7148418c41c5838a003c06b85ad0a2a07540b9824083ab030c033c0670521071600e84c6834b003c22580a1927e058a04ec3d71186156c04e80a08323112c0b2c98f08250456314808f0229054e0f0809e81af035c0a98075801e0fb40b1807b127e112c03a841282c7058c062827b1c0a2dca0b1c2911c0a2e6a0a9c0d7003a044a06bc01d01ae032c0618241098e003c14884a31c0a307c49f8b78824b18d400a80fd147228a40b285c108ea10e428384b70b2615ec51f411f874e229206bc241003a032c0618c11052230ac00781cd00cf38145bc401d803a019c06b811f16322c742d285271649047e2d685a7165a149c59b40d781ae019c00e811f06460fb42938523047a07ac09285a506190496092821d0411047e08f80670b4e16b406182c681af019c00e858b01ad05365b085a916b104862d4834c81af10d4138406780ce2a54141806787da007403383230a46147409080c503c6035a090cd03090a3412064cce90aae056c67540678192047c03385270196148c06182911852309452382650aa205345bc406781f2032c0618c1f0aae0e64033851d1845047e00e8aaa81fb165429a40f981961aa2064c3ed003a032419185230242035c0628d0503d6198c09240d78a4630240f586630a3a301a064caab0186148c0658c2b01fa3092049c5550aa230ba036c5550aae0aa2035c2ab11b1017e06180d6803b007402f806d01260fb406486ad06ae145407c8291018633dc1cc806b1b4a227c3bd83b708fe1c145cd81b31b0217bc19640f986ae14546028c1f052205cc44f8b790e0608ec0274093803a017c0368093019101b603683ed01f20d5c04840f9818a02ee2d68c0302a62cfa036c06d0121017e02f80bb0193138c58e40bb80be0246065849680bf0fb400e809100be155c049843302c5024e1e8829080bf0d5c18f805f0176030c1c080c116b2112c6838c4107321cec3bd8739079e34140498b9a81770d5c5a08191183d017e05d80c30182017c62040bb980a031c5e4804903a902461f6801d0122155c03684e481230d5c00e806d01960314225827b167e02441cc89c70e761dec39c8c0718122dcc049c3b70b220d240508407145101b6065827b00bf08741ab89c113e60edc1c98093136d007600e8515023e0ad415e8c051a162d6458e835700be33dc1cc8da500d6227c3bd861705da0edc38289b50e560cb202fc319058a0b2200ec31f07da007402f8d0b16b22c742aa835700da33dc1cc82ac80db2d6458e8d0b0aaa0a04024866b1a06146c68485191a0a07ac3208231173602ec1db806d136d02ee02482850719017e00e83ed00be15542be405f803a030c14e80c705322f2200ec0cb00be032c1f680f9018a2cfc5808357012200746018399138e1cec23b8c06803b2cfc5808c0f019209ec00e804916e604dc05d899f180e146c28c8c0d181211240f5843d034a097c1db810901be0bcc1c640bb94a6293c6078423082a10443348609180e1c443898a0b1b021cfc0258c0d0a3230240f5835d017607f41af8759034a09dc13382b3038a0f141dd8424809f361c6b8804f136d0a161d180a081f303e40a18251049e0ad415e8c05050a0b260608302850b047c15a82bd163a0d5c5ac83190a2a0b1467b83990ef60a144da42c58092148468281eb0a36122c1648d02857b0ad415dc5ab0af90ad62d485ad069903e607c841280bf031402f40f987da03e4129c555020e094a154c5330379041e06280cb00bd03e61f6831f01f2041c1548b5919ee2c741cc8357055b0f3c39d85368553041c061829d96822c0c60f835703230e644e3873b184614646124107853a30145ac8b1d06ae0e046838251049e0a145cd81e90146041c70483c903223414150c5191a050a7606182998092075458140f9818a0fb406580f916022cfc1ab801d16e60244128824f0509024618f8a6b0e9500761ab8a4f14a607a400e81070e2e0f240488c090a42303212ec35504b90a1670288d905f6096c000813902320a14384427987820f0c690427595f6)))) (q (q (ReplayFast.packedGroup 6 0xfcc0da806900e6060202cc2611b621174288844b039e022c02c406580ca104c03c81c100ea02cc1a38393089607f43a4407580ea2a5203cc2611b621d746c0869302b206ec0b88097152901960ee82611b621d746c0845d0a2205640ae81bb15da06240c381e7055e112c0e7809f00c9015e0148083003e015c18c80a100f2026c05a81c10e520eb449c851b0a42137c2b183e30b2e245a05ac1e9003e1d8c002829a80f3007c18c807903821ca41d6851b076e0d1c0688c0707ee0a6a03cc01f00f204b40f58763121a0a6a03cc01f11860e4c48688f10535015e0238083003e00a40a680790136103409f8056813726bc4da4079863e104c00f814d03920c6403c81bb0ec61d940c086d7053610046d885cb084d01e618c81eb0a4204b202bc8070b52344a023c09b0052020c02b804708ba151403c897b000a2a52057cb5d16b2066457a4047808e07741308db10cb203ba023c047039e02961e5831a813700a4041805704c236c422e8545003a05bc12c809b014a300c67e876d0fda0e043be8249030a0d3c58d8cf90a3229144578cfb040a07fc0f58914814b00a40418057013611742a28079082625ec06e808304c236c400f819114de36f428c8b1e813709846d8849d00f20ef40e7408b844635c43ae8d8108ba367c052871503d219641e081ed102e1b3c6f4867b0a7a2b040e381c3011612a4267835306a20b5c1398a1d14360dda02cc09f00b1015e041801f0285011e023875d1b02117428883d711860e4c0f280af0392015c04d81ba815f278c379405984c236c43ae8d8108ba367c28881c904c61e0c1cc805700b217e4204869302ba061c1dc80af01fe12ac15b86770239027e0e4839900b203340ae402982260c8c04f801d00520ae405a82d90826073c11684b1152902d600e82b9013e02d40da801f08960f040c08519063604cc20d8d0a816b007415c801f01420c6429080b5001300240b240a1803a0ae400f831901f6148418d80d70175027e1f980298132044c19180a114ca027c05c8dd5005102d605a80b99a0a2c740c5802701b22d6204fc01f028e027a050c01f0142032406b80b88053104c18d80c5039e0f840148b0081af03ec080812c8193007c67b8d05017704cc68540a1814202d405cc413018a0f8403a8b00816b007c09040a18142104c1f080751639028600f81e28133007415c40758316088c1d28dc11b0e01d204bc2230806361c6b8818502f229140f0834f0d55020e00e8a8880eb097c0d7401d81da0072029ca3f05d62472027c0070352038a016c5ad0b4e2dba00ec02d003a1864601401d82ea013c029802d18022cfc5f7801d00ea053c4978bff03820e64284847680eb00b40be8bef18022cfc603807517fe0e641aa89c70176301203ac02d180200740038bef03f630242908c0d00ea16946024055818602e2016c175005a013e01b801c807f2d642d28b5e805b08ec0618323005a015401f80c507da28bc0058097022500fe0058519018a0262016c32300aa00b406480c5009e0fb401f8b9b0226340c1e08355032500fe041800b035200fc05980a1082618bc68281f90169013e1f680c5009e2c7410b80d71a05013e2098b1d0226340c0278703043a253a050c3bf03d6155c05086d90e4a1ba44f5837e8193015400580c50182340c62083ed02c601046e983c103d2069a016c0c3064601540168a2f005a032402a83ed0016031404bcb1d06ae090c039c5190635013e6c3804f09f21822016c0c9037a01540d283ed0016025c06284131a062e6c0208355078207a42fd8365139a0e4c4a081db04be04ac0168072812f020c00581a9007e02cc06284131a0604dc1a4809706aa07c41db82210e720c6c1c981f90925069602a83ed034a085c1e081e9018a340c0d3c2e916390696005807b02c50326064811307da069409fc51b063103260898055001603141f6841302c6340c0d280dd078207a4174829a813332840fd8d0480ab030c02a809916aa33a466c80c919ea04fc64e83990106155c1d081e4827f145404c805516aa33a466c80c919ea020c00e800703520054211846108fe28fc48e82eb01c7075c4ff81a681930e640718cea8133030c22580c3027e015404c81ad01920fb20d6c01d000e08345a74099818a04fc04c808316b206b400a84230cca0efc68241ad813204fc5ac8399003a001c6508239040d04fe0628083003a001c0d4813f0c6a005428c85211106094406081a70616194c3118513188104fe02a8099035a2d641cc81bd027d06b60418b59003a001c0d48515035a18d400a851908461484230888308fe094451f8653034d06b628a8b59073214640608d0318820d540dc8da50ef60edc23f8b9b026e080c0fc832c8133044c02ac09900a6015204cc0c5018633ac0078083003a06a404c80750182145462083ed02c607ec0d6831b04a214840d38319054e00820d4c1a90d6908d614981668423030c681420b8186044a00ccceb00322c72041c08301db192400e800702c9020e04183ec8063002c4a081db076600c407641758b9a104a041c08309ed02866b88d8706820eac0ba40838142020c554800b127e075606581d48143020c46f8941051a095c166800b03b60b04105800b0141082e0a180a90c46149c2b2864b04220e4c11c820a842f03145cd41f186aa090a0c8cb271632) (q (ReplayFast.packedGroup 6 0x6c02b8649093227041f5891f026e04ec292852b07c501760628092809f094c1f640198032013a02bc01d14b2006c03e805700ba007403b405d8a46007408f809500b3025c0064057803a016200dc01d0092006c02b40218b760ebc010401b803605fc00d819b0002147c02e806301be04e40eb822b02da0b342b285610a4a1ea2031c01b00820124000805d001a004c07b8ac708e2039c09c821e80370124000805d101205ac0b4806f03ae14940c180d30036095a02ec05d033a018a02ec05d009201f600e805680eb0a3c149816a80d731ec2ab8c6c80bb0074006805d030a0674146828703560a4c46f821b00d6022c03a8557169631cc0a580a718dd01ae04889f3072627041db811f00ba0a1c149819d003a039403e844f00d6025204bc3d10df102563338060812301740ce801d07da01de2aa807680d7003422286f880bb0c3c18a8309003a250402e809104d6060c2928201012a01aa048c3ed0aa2024203bc07717d9024600b836e80bb00740318057811201742ab805681172e1c2ab8b888113288c6384025804a032c082824081070cb445c862e80c7250418a8309001a004c13585290a56060c2928201026e0424237828908aa018c3904079801618b410c822680ef031464b4051803a014203ac01d18f6007429f4039803e0ae2006c039001a01b600f8098801b00341f6404f97ee15345fe400d807201b42aa801d020e285c0068c6a8073019404280650a4a019401c804f00ea2c840658b3280eb15443ad8b0e809f1924003819f0a3e20dc3b7816b009e0e9c532807f067205542de894c809f01d40cf8007009e14a43b7851f0a561924037818303ee0bc40aa829501e6039c22a84fd054610e42ae85be80eb067c003816b106e192472980738206095a01cc0650072153c2ab852502922862037c8d300d309b40eb403980ca149401c8237004900e629280250aa200e2032c683008d01862518c8280b3010c52c4057818a2f62021c55106dd00ee007862d03ae1e3c2f582510455009e00f801d063900660628a16802f005c0628027002e1464065801d179a007c0c08c0f00320fb200bc525002e011a006c525002e2f8c6388525002e003406c8b4d0a32323c2918c87039200ec5c58043018208b461b4043961a1e1c4cc403b801a0e9c46140178132005c01d801d00a2342c02b80170085015e15080178a321bbc290803b00ae09942d3801d00a2030c00b8c2b0aaa2fd201dc5210076015e61480c31a1100ee28c803b01321bbc00f82650b4e030c60f8c2b0aa6005a01dc519003a340c630803b1a16010e00c8ca0801b003413e800d0196044a006c51900b200343778d02801b009c030801f0a420c640308027031a007c2918059001a010c02b8a1301c213a41aa8cb480af1484291800d004e01640308043003e15a402b806500320724206876502a62efa032c355031a33340328dbd026a1aea032ca9f042a06342d780650d961bf4650406586aa1c542a2865508860d0417b832709a20fa41ce80cf0881015e00f80571a79010e00f80431a7a006465a4043831a007c1aa80e100862dc400c8b5080870d540c6806500861e6435f872907ba0562032c01f1425018604c802680b30164013801d0a42018402c80270a42146400f80691ad23344065806480d303145fd801f003230d202cc5230dc6009c00e800d089201641aa82d312ee1c342118db108ca181c6de818d0b89016628c80cb0301015e00c81ca804f009c06580c50a4a2f6a023c56d18f9009e2928be30a4a030c63e4019831e0192006c5230a421464292800d003a1b7c00c802717c62f7c5f2896f17d5009e292800d003a009c29285190a42148c0068019003a1b7c0628c87192a323c3be8707094218c41238c7c8033007400c400d8052003402380c506c6015c0618a8880af148c290805700b101962aa800480b314641084057849210c43c4895f1a75011e29185210a32011c6168c191862309c5ea83550892007c54d84ad186615544e740478a46148428c804718462f446148c15031a0d544d0837a808f148c29085190852011c5e7824d17a5011e28c81290852148c29080471836257c1228c0c808f063429180cb025e0d546004029841630440658bfe801b1494006801997ba0314641400d8a4a146429085230df2003429285230df21b7c00c8027818a324a00cc5210a3214940628c950112323c2cd85e7049201dc3be400d97d22f8c5f2806f17d500263b9865f0e81001601480190a4600340048083018a009c002842d0635001659f80051601009e0148523010600340524019810600340048029022210b40628523181100260418029001a002467b85231a0a10b41e5810b163900260418009001a0984232829f1bb611742878029067600640c5842d04c6341406a82a0801b020c00f858b00510026089800d0052009c0048036804f011c0418029039e0244291818b004e0c6a023c04716b200360068e0d0825011e014833b008e006458e800919ed011e04180290316009c1974029808e00a4370404799d600a60148083008e16bc02b805900ca01a41118d7108ba143c38a800500e60244062812716e501ce58e8127173501a60e781c90cb20fca032c065121a01d420940658b5e01643ae8d81003e073c0e483cb0376054c18d405980ca104c02c80410896) (ReplayFast.packedGroup 6 0x1200ac0c700090026004806d00421a0a004c00900da008463e40098012147c00a40218a3e002200dc01d0d050026036800901e2002400ac06d0ae1002600480850516008429489f30a5627041c389f7093200dc08b862680130024042801b004a005401140258a560214294801b004e0764012804f0062095a012c52901521494012871500b100c60038e050205009e04280310042009a018c01b0012008a012c0850a5200840128027806e009a012c52902de021400d8025004202140ec8009006e00e400c8173087e039c09c822b0402060a012c009004a00c2013c027007602143b78529003600240548043008a0cec04280cb0072149402f804b1b0e01445978b310d4e205a028c04b1b0e0fbc1b48d48808b14a4042876f007602a40138009019614946918d2716560fec692404384d2097402880cb0461009e294803b0a4a02a40138d151a0e10bc67e40278a5200ec0348d93001202143b7801b004e010c0348d930096361c0228cdf010633e2022c33b01b6057c35e8ce48087337467b8d03073201ba01dc0850ede14a400d816f00120094295803199da33c45aa8cf319b233a406d859b006100e600d80090366011409b849914ee046430881d9012100de00d8513054e0a94135819d0a4a060c10080670212086c09b80f505121154058813c8043074c0cd8a80803701040ed800b1282237c3b7801b1132066c289802104ae048c53b8990804325040cd800b03b6068401040259556149c555852b0012009446d80590a8a00dc4f98393065200a201bc51d006e032c6418b0d0116323a00ac0850a3e18d400a81d303b6002407e8125145218b40eb851300a6188c248864f0ca6046c285843880630e64028402381460052010c63500f228cc31186530f51006e0428a390016237c2b28899003500260108009007100860048085008e002404286828013002400e8064801314940408529001e128c28f852b00760c1c184830b054e13cc01080a91c0a00c41028009008602dc0258063011a0be4393802307861a8423f86290c7e023c03081ef00b632ec65b85e71979010e28f800f004200f612b804e8013003c70280430a52147c007803b054e0084054852b0102128c018803d00d619c4007868f038205b43c7876f047e06140bf805d1a6634c40048d2e80bb021c21f805c8087128c26d403b8a3e003c01d80430df6215c44c807f012f18dc2ae820880ff147c03f809585c21c8a03fc00f0102147c01d80430df6215c18781c5051e14ac29483af00fe18841ef84ff027a084c05e837880ff003c294803b0a3e010c37d88571132020418781c5021e01fc08a855d1325024e0228a76812315942b084050ff101fe1048339096e1a9203ec3bf03de01fc0d8400d831601f2002c00d000900260068008811b003436a408b801a267a044c00d0811020e006815a80ff0034117407d801a05da03bc00d0ec101ce0068d8280df00344e3406b801a0a7a034c00d04c1018e006875c80c300342bc405f92b6106202ec00f01ce039409c8075041e010a02cc00d08b9015e0ea816280a3003470d404b801a088a018c6b90a52265c0188059009601441aa851f17850146006805107221d2a025c0510096003422485a50906088c13087351b0e364c2108329068a11fc1c983b70716147c1b84051884610a402b404b889216941aa804b12ee0e840284059801a00bc5de851f176e017402c80010016001c4e38275167a0e645d8405d837e2e6a02ccb9b001a147c5db83550b4e06dc49a84651b0201640c287410a7601442c389c7072628a202cc00d005e05a45c881c100de28dc0dd4031932e01645d38bbd0a3e003402e80510b3600bc0188bb70bce120c250805f17620e9c03f84c30bd9017e028859b005e0fec02f8afa80bb00bc007803b0c6a0c2c029851f00fe065c23f85bb00422ec40308b9080b3265c01780591752003c02e8051007618d418580530a3e01fc0cb847f0b7600845da8b9300c30704055405d805e00c42d7859f0a3e2f0c02e8afd00bf013c41b807280bb0fec5da84a312e5016628f86c5132e00bc007805900a200ec01082a708250166017800f0892169402c804b069e032c3e28691173101660178449001e01641a787c5066a2ecc1c9813080b301645d984a312d1016600685a508923914342404b801a1d9c2f3848304461c540258487067e1d7c2b7853880af0054028c27f1741013e0cf8a3a808705ac0b681d90455009e0578b52804b108c00a86de803f037c07386ff051e08d200dc63904ad00661358068801b00342094011808a020c112862e801b006c008808500320224065800c8033006c01c8019001a007c0138011003602140658088803f004402f800c80230fb4006801b0022148c042801900a201640658060803300342aa810c8023006c0088051010a010a008c00d0196285a006c01b0022007c006801900ba285a00cc01b0022007c00c800d8036004402782b90a4615a400f8049001a0214012818b00ae0fb42aa8063174a023429e82d90d96122c6734063801a15542588ba480af06542aa8cf4809f003400981510139009663685551901007e00680510946021463b8c6d07a2010c2918c788023006c0de8025009e007c008806a809f316c2ab8c5e804b06f401782b9003e01aa00dc01b004a149402b401b809e))) (q (ReplayFast.packedGroup 4 0x37e421d872d0055006e042851f0129006600780970aba156426085ec8023021400785eb11321bdc042878f0336065a005c0850016003c01a400b8a56021400580190edd002e1f68085014e003c13780bf0016001c02b8413009213dc046802500fa1494011400b810a09b41358227005e104a003c2831529000600080290036001c29580170a3e02fc02f802300120f2403b400980aa1132003c4130012077a000c01b05720004005800708260ed410d40018d6200040088251082609b446c800905e90046000800b04ae0b0416580930825000600886b1000e104c09b816702da05ec00082288023104c00882c3059e024a008c6b10016001c01880110825002e358800a80770024209400b84d60674294830f000e060c0f0803b0c5a093c0b3800b082500ee1f680a900e60a5c46c8412806f20dc01e4007800e067c29585250ede02fc0e0803700be00e40114037800e00d603d8056804f01d401a81a2801705840ec81d30012002c0138036807300e41f6401b857200ec00d82b880770074023402f805e002c020819d033608ac0e8812300e100e60a289bd088d00de09b80010306007c0fb81d905560462018c1f303ee096a016c6c10ce229cc1198088802b03746678015057d009e135826d04b50096016803e804703a418d4021839a) (q (ReplayFast.packedGroup 3 0x1400384e300060fb40028013000e0024026800b0042037406383f0801700ec00a80028013001401d800700120aec0354009800a00041f6802d01f1001e0658005800600141f6400380ca02140ab800180020ae400e80650a5214ac04280070f1e000c2f5825104561dbc007862d0022002c00f80e5028207d2003c0eb0382021400780170012015c0038023033e00e2004c51f002e0704042800f07da015c004802306b6111a008c033124e0f92001c085001e000c0088041082500460058085001e00446e9819f004e00da008c0850a3e002c008852b0a4a006400d83af0762009405683e4804b002c042800f0562) (ReplayFast.packedGroup 0 0x40018005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23340 : (runProg 6 (evenMask 217) (s23340,get4 s23340 0) p23340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h85 h89 h105 h114 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s23340 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4892,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1198 u85 85),(R Z6001 u105 105),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2065 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3107⟩,⟨⟨Z310,Z5189,Z310,Z310⟩,⟨(R u32 Z1431 32),(R Z6408 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2306,(R Z7587 u89 89),Z2306,Z2306⟩,Z3352⟩,⟨⟨Z628,Z5405,Z628,Z628⟩,⟨(R u32 Z1639 32),(R (R Z6753 u74 74) u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2474 112),(R Z7711 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3632⟩,⟨⟨(R u115 Z980 115),Z5689,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7075 u105 105),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u115 Z2830 115),Z3832⟩⟩,⟨⟨⟨Z178,Z5014,Z178,Z178⟩,⟨(R u96 Z1236 96),Z6088,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2104 u33 33),(R Z7271 u74 74),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z353,Z5270,Z353,Z353⟩,⟨Z1486,(R (R Z6468 u85 85) u105 105),Z1486,Z1486⟩,⟨Z2345,(R (R (R Z7636 u85 85) u89 89) u105 105),Z2345,Z2345⟩,Z3436⟩,⟨⟨Z697,Z5531,Z697,Z697⟩,⟨Z1723,(R Z6835 u89 89),Z1723,Z1723⟩,⟨(R u115 (R u113 Z2612 113) 115),Z7737,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3660⟩,⟨⟨Z1019,Z5748,Z1019,Z1019⟩,⟨Z1951,(R Z7125 u89 89),Z1951,Z1951⟩,(R u49 Z2902 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5076,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1312,Z6168,Z1312,Z1312⟩,⟨Z2191,(R (R Z7437 u89 89) u105 105),Z2191,Z2191⟩,Z3222⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5334,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1546 96),Z6548,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),(R (R Z7660 u85 85) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3496⟩,⟨⟨(R u75 Z769 75),Z5563,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6910 u74 74) u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u115 Z2662 115),Z7792,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3719⟩,⟨⟨Z1095,Z5816,Z1095,Z1095⟩,⟨Z1990,Z7159,Z1990,Z1990⟩,(R (R Z2994 u114 114) u121 121),Z4741⟩⟩,⟨⟨⟨Z282,Z5137,Z282,Z282⟩,⟨Z1362,(R Z6220 u74 74),Z1362,Z1362⟩,⟨(R u48 Z2254 48),(R (R Z7515 u89 89) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5374,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1580 32),(R Z6648 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R Z7693 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3528⟩,⟨⟨Z921,Z5585,Z921,Z921⟩,⟨Z1834,(R Z6991 u89 89),Z1834,Z1834⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7829 u105 105),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3773⟩,⟨⟨Z1148,Z5858,Z1148,Z1148⟩,⟨Z2027,(R Z7219 u74 74),Z2027,Z2027⟩,(R u115 Z3034 115),Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4903,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1203 32),Z6020,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),(R (R Z7244 u74 74) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3114⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5198,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),(R Z6424 u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2314,Z7601,Z2314,Z2314⟩,Z3380⟩,⟨⟨Z658,Z5413,Z658,Z658⟩,⟨(R u96 Z1644 96),(R Z6786 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2479 112),(R (R Z7716 u89 89) u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3639⟩,⟨⟨Z991,Z5702,Z991,Z991⟩,⟨Z1906,Z7099,Z1906,Z1906⟩,(R Z2861 u54 54),Z3849⟩⟩,⟨⟨⟨Z182,Z5029,Z182,Z182⟩,⟨(R u96 Z1244 96),Z6112,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,(R (R Z7276 u74 74) u105 105),Z2144,Z2144⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z359,Z5291,Z359,Z359⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6488 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R (R Z7641 u85 85) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3452⟩,⟨⟨(R Z723 u74 74),Z5539,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6840,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z7751 u105 105),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3668⟩,⟨⟨Z1029,Z5761,Z1029,Z1029⟩,⟨Z1957,Z7135,Z1957,Z1957⟩,(R u49 Z2910 49),Z3878⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5082,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1327,(R Z6184 u74 74),Z1327,Z1327⟩,⟨Z2203,(R Z7446 u105 105),Z2203,Z2203⟩,Z3236⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5339,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1556 96),Z6580,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,(R (R Z7669 u85 85) u105 105),Z2401,Z2401⟩,Z3503⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5570,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u115 Z1799 115),(R Z6952 u105 105),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨Z2673,(R Z7799 u105 105),Z2673,Z2673⟩,Z3756⟩,⟨⟨Z1101,Z5826,Z1101,Z1101⟩,⟨Z1996,(R (R Z7195 u74 74) u105 105),Z1996,Z1996⟩,Z2999,Z4749⟩⟩,⟨⟨⟨Z290,Z5151,Z290,Z290⟩,⟨(R Z1385 u11 11),(R Z6308 u89 89),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2261 48),(R Z7548 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z565,Z5381,Z565,Z565⟩,⟨(R u96 Z1601 96),Z6668,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R Z7697 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3569⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5652,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1847,(R Z7016 u105 105),Z1847,Z1847⟩,⟨Z2787,Z7842,Z2787,Z2787⟩,Z3799⟩,⟨⟨Z1160,Z5865,Z1160,Z1160⟩,⟨(R u48 Z2032 48),(R Z7224 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3073,Z4825⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4929,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u32 Z1212 32),Z6044,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u9 Z2087 9),(R (R Z7250 u74 74) u105 105),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3119⟩,⟨⟨Z341,Z5204,Z341,Z341⟩,⟨(R u96 Z1452 96),Z6444,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2331,(R Z7614 u105 105),Z2331,Z2331⟩,Z3390⟩,⟨⟨(R Z665 u73 73),Z5505,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1649 96),(R (R Z6822 u85 85) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2484 112),(R Z7721 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3645⟩,⟨⟨Z999,Z5707,Z999,Z999⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7111 u85 85) u105 105),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u118 Z2867 118),Z3860⟩⟩,⟨⟨⟨Z186,Z5040,Z186,Z186⟩,⟨Z1258,Z6132,Z1258,Z1258⟩,⟨Z2156,(R Z7290 u74 74),Z2156,Z2156⟩,(R Z3182 u54 54)⟩,⟨⟨Z379,Z5308,Z379,Z379⟩,⟨(R u32 Z1521 32),(R (R Z6506 u89 89) u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),(R Z7651 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3460⟩,⟨⟨(R Z747 u11 11),Z5544,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1756,(R Z6863 u105 105),Z1756,Z1756⟩,⟨Z2645,Z7773,Z2645,Z2645⟩,Z3684⟩,⟨⟨Z1037,Z5770,Z1037,Z1037⟩,⟨(R u118 Z1967 118),(R Z7145 u105 105),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z2958,Z3882⟩⟩,⟨⟨⟨Z262,Z5108,Z262,Z262⟩,⟨Z1351,(R (R Z6190 u74 74) u89 89),Z1351,Z1351⟩,⟨(R u75 Z2225 75),(R Z7468 u105 105),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3251⟩,⟨⟨Z471,Z5359,Z471,Z471⟩,⟨(R u96 Z1560 96),Z6600,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),(R Z7676 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3512⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5575,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1819,(R (R Z6975 u85 85) u105 105),Z1819,Z1819⟩,⟨(R u49 Z2694 49),Z7804,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3761⟩,⟨⟨Z1133,Z5833,Z1133,Z1133⟩,⟨Z2010,(R (R Z7208 u74 74) u105 105),Z2010,Z2010⟩,Z3009,Z4761⟩⟩,⟨⟨⟨Z294,Z5170,Z294,Z294⟩,⟨(R Z1408 u89 89),Z6336,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z7571 u85 85) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3328⟩,⟨⟨(R u75 Z599 75),Z5394,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1606 96),Z6700,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2457 48),(R Z7702 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3591⟩,⟨⟨Z941,Z5664,Z941,Z941⟩,⟨Z1859,(R Z7021 u105 105),Z1859,Z1859⟩,Z2796,Z3824⟩,⟨⟨Z1167,Z5872,Z1167,Z1167⟩,⟨(R u48 Z2044 48),(R (R Z7228 u74 74) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3078,Z4861⟩⟩⟩,⟨⟨⟨⟨Z160,Z4975,Z160,Z160⟩,⟨(R u32 Z1219 32),(R Z6056 u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2095,(R Z7262 u74 74),Z2095,Z2095⟩,Z3125⟩,⟨⟨(R Z348 u67 67),Z5234,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1477,(R (R Z6452 u85 85) u89 89),Z1477,Z1477⟩,⟨Z2341,Z7628,Z2341,Z2341⟩,Z3397⟩,⟨⟨(R Z670 u73 73),Z5524,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1656 96),(R Z6830 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z7729 u89 89),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3652⟩,⟨⟨Z1015,Z5731,Z1015,Z1015⟩,⟨Z1931,(R Z7120 u89 89),Z1931,Z1931⟩,Z2891,Z3866⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5056,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1267,Z6148,Z1267,Z1267⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z7423 u85 85) u89 89),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,(R u118 Z3193 118)⟩,⟨⟨Z401,Z5329,Z401,Z401⟩,⟨(R u32 Z1532 32),(R Z6528 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R Z7656 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3488⟩,⟨⟨(R u75 Z762 75),Z5550,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6868 u105 105),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7779 u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3710⟩,⟨⟨(R Z1064 u17 17),Z5784,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1978,(R Z7154 u105 105),Z1978,Z1978⟩,(R Z2970 u50 50),Z3886⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5130,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6200 u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2243 48),(R Z7494 u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3264⟩,⟨⟨(R u75 Z544 75),Z5363,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1575 32),Z6628,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),(R Z7688 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3519⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5580,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1826,(R (R Z6985 u89 89) u105 105),Z1826,Z1826⟩,⟨(R u118 Z2775 118),(R Z7821 u105 105),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3765⟩,⟨⟨(R u118 Z1139 118),Z5848,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2021,(R (R Z7215 u74 74) u85 85),Z2021,Z2021⟩,(R Z3020 u51 51),Z4789⟩⟩,⟨⟨⟨Z299,Z5177,Z299,Z299⟩,⟨(R u32 Z1424 32),Z6392,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2285 112),(R Z7579 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3337⟩,⟨⟨Z618,Z5399,Z618,Z618⟩,⟨(R u32 Z1629 32),Z6738,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2469 48),(R Z7706 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3617⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5680,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1869,(R (R Z7046 u74 74) u105 105),Z1869,Z1869⟩,(R Z2813 u51 51),Z3828⟩,⟨⟨Z1194,(R Z5964 u74 74),Z1194,Z1194⟩,⟨(R u48 Z2050 48),(R (R Z7235 u74 74) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3094,Z4880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z4899,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1199,(R Z6003 u105 105),Z1199,Z1199⟩,⟨(R u112 Z2067 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3108⟩,⟨⟨Z320,Z5191,Z320,Z320⟩,⟨(R u32 Z1432 32),Z6412,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2310,(R Z7590 u105 105),Z2310,Z2310⟩,Z3357⟩,⟨⟨Z634,Z5406,Z634,Z634⟩,⟨(R u32 Z1640 32),(R (R Z6757 u74 74) u105 105),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2475 112),(R (R Z7712 u89 89) u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3633⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5691,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7076,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u115 Z2832 115),Z3842⟩⟩,⟨⟨⟨Z179,Z5015,Z179,Z179⟩,⟨(R u96 Z1238 96),Z6092,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R (R Z7272 u74 74) u105 105),Z2136,Z2136⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z354,Z5273,Z354,Z354⟩,⟨Z1489,(R Z6472 u85 85),Z1489,Z1489⟩,⟨(R Z2346 u105 105),(R (R Z7637 u85 85) u89 89),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3437⟩,⟨⟨Z705,Z5534,Z705,Z705⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6836 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u115 (R u113 Z2613 113) 115),(R Z7741 u105 105),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3661⟩,⟨⟨Z1023,Z5749,Z1023,Z1023⟩,⟨(R u118 Z1953 118),(R Z7126 u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u49 Z2904 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5078,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,(R Z6176 u74 74),Z1315,Z1315⟩,⟨Z2197,(R Z7440 u89 89),Z2197,Z2197⟩,Z3223⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5336,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1547 96),Z6556,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R Z7663 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3498⟩,⟨⟨Z770,Z5564,Z770,Z770⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6914 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u115 Z2663 115),Z7793,(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3733⟩,⟨⟨Z1096,Z5819,Z1096,Z1096⟩,⟨Z1993,Z7161,Z1993,Z1993⟩,(R Z2995 u121 121),Z4743⟩⟩,⟨⟨⟨Z284,Z5147,Z284,Z284⟩,⟨Z1371,(R Z6224 u74 74),Z1371,Z1371⟩,⟨(R u48 Z2255 48),(R Z7520 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5376,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1581 32),(R Z6652 u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R Z7694 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3531⟩,⟨⟨Z923,Z5586,Z923,Z923⟩,⟨Z1843,(R Z6994 u105 105),Z1843,Z1843⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7830 u105 105),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3774⟩,⟨⟨Z1149,Z5859,Z1149,Z1149⟩,⟨Z2028,(R (R Z7220 u74 74) u105 105),Z2028,Z2028⟩,(R Z3048 u121 121),Z4798⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4914,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1206 32),Z6024,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2074 112),(R (R Z7245 u74 74) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3115⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5200,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),Z6428,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2315,(R Z7605 u105 105),Z2315,Z2315⟩,Z3384⟩,⟨⟨Z659,Z5414,Z659,Z659⟩,⟨(R u96 Z1645 96),Z6787,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),(R (R Z7717 u89 89) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3641⟩,⟨⟨Z992,Z5703,Z992,Z992⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7100 u105 105),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R Z2864 u54 54),Z3854⟩⟩,⟨⟨⟨Z183,Z5032,Z183,Z183⟩,⟨(R u96 Z1245 96),Z6120,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2145,(R (R Z7277 u74 74) u105 105),Z2145,Z2145⟩,Z3158⟩,⟨⟨Z375,Z5301,Z375,Z375⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6492 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),(R (R Z7642 u85 85) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3455⟩,⟨⟨Z724,Z5540,Z724,Z724⟩,⟨Z1749,(R Z6841 u105 105),Z1749,Z1749⟩,⟨(R u115 (R u113 Z2617 113) 115),(R Z7752 u105 105),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3670⟩,⟨⟨Z1030,Z5764,Z1030,Z1030⟩,⟨(R u118 Z1958 118),(R Z7138 u105 105),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u49 Z2911 49),Z3879⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5086,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1330,(R (R Z6185 u74 74) u85 85),Z1330,Z1330⟩,⟨(R Z2212 u11 11),(R Z7454 u105 105),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3248⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5352,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1557 96),Z6588,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),(R (R Z7670 u85 85) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3505⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5571,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u115 Z1808 115),(R Z6959 u85 85),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R Z2680 u114 114),(R Z7800 u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3758⟩,⟨⟨Z1103,Z5827,Z1103,Z1103⟩,⟨Z2001,(R (R Z7203 u74 74) u85 85),Z2001,Z2001⟩,Z3002,Z4752⟩⟩,⟨⟨⟨Z291,Z5153,Z291,Z291⟩,⟨(R u75 Z1394 75),Z6320,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2269 112),(R Z7551 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3320⟩,⟨⟨(R Z588 u11 11),Z5390,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1602 96),Z6672,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),(R (R Z7698 u89 89) u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3572⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5655,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1848,(R Z7018 u105 105),Z1848,Z1848⟩,Z2790,Z3820⟩,⟨⟨Z1161,Z5868,Z1161,Z1161⟩,⟨(R u48 Z2035 48),(R Z7225 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3074,Z4847⟩⟩⟩,⟨⟨⟨⟨Z141,Z4948,Z141,Z141⟩,⟨(R u32 Z1215 32),Z6046,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2089,(R Z7257 u74 74),Z2089,Z2089⟩,Z3120⟩,⟨⟨Z342,Z5206,Z342,Z342⟩,⟨(R u96 Z1456 96),Z6448,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2335,(R Z7615 u105 105),Z2335,Z2335⟩,Z3393⟩,⟨⟨(R Z666 u73 73),Z5508,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1651 96),(R Z6823 u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2487 112),(R Z7722 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3647⟩,⟨⟨Z1005,Z5716,Z1005,Z1005⟩,⟨Z1924,(R Z7116 u85 85),Z1924,Z1924⟩,(R u118 Z2870 118),Z3861⟩⟩,⟨⟨⟨Z187,Z5043,Z187,Z187⟩,⟨(R u9 Z1260 9),Z6136,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2159,(R Z7291 u74 74),Z2159,Z2159⟩,(R Z3184 u54 54)⟩,⟨⟨Z380,Z5309,Z380,Z380⟩,⟨(R u32 Z1523 32),(R Z6512 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),(R Z7652 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3462⟩,⟨⟨Z748,Z5547,Z748,Z748⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6865 u105 105),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2646,Z7774,Z2646,Z2646⟩,Z3697⟩,⟨⟨Z1040,Z5772,Z1040,Z1040⟩,⟨(R u118 Z1969 118),Z7146,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z2959,Z3883⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5111,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6191 u74 74) u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u75 Z2233 75),(R Z7470 u105 105),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3252⟩,⟨⟨Z472,Z5360,Z472,Z472⟩,⟨(R u96 Z1561 96),Z6608,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2407 48),(R Z7677 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3514⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5576,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1820,(R Z6982 u89 89),Z1820,Z1820⟩,⟨(R u49 Z2698 49),Z7813,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3762⟩,⟨⟨(R u118 Z1134 118),Z5834,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2016,(R Z7209 u74 74),Z2016,Z2016⟩,Z3012,Z4764⟩⟩,⟨⟨⟨Z296,Z5171,Z296,Z296⟩,⟨(R u32 Z1418 32),Z6348,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2279 112),(R Z7572 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3331⟩,⟨⟨(R u75 Z600 75),Z5395,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1607 96),Z6712,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2460 48),(R Z7703 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3613⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5668,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1860,(R (R Z7042 u74 74) u89 89),Z1860,Z1860⟩,Z2797,Z3825⟩,⟨⟨Z1180,Z5930,Z1180,Z1180⟩,⟨(R u48 Z2045 48),(R (R Z7230 u74 74) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3080,Z4862⟩⟩⟩,⟨⟨⟨⟨Z161,Z4998,Z161,Z161⟩,⟨(R u32 Z1221 32),(R Z6057 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u9 Z2096 9),(R Z7263 u74 74),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3126⟩,⟨⟨(R Z349 u67 67),Z5251,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1483,(R Z6456 u85 85),Z1483,Z1483⟩,⟨(R Z2342 u105 105),(R (R Z7633 u85 85) u89 89),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3399⟩,⟨⟨Z676,Z5525,Z676,Z676⟩,⟨(R u96 Z1657 96),(R Z6831 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z7730 u89 89),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3654⟩,⟨⟨Z1016,Z5743,Z1016,Z1016⟩,⟨Z1933,(R (R Z7121 u89 89) u105 105),Z1933,Z1933⟩,(R u49 Z2895 49),Z3868⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5065,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u9 Z1270 9),Z6156,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z7427 u85 85) u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,(R u118 Z3202 118)⟩,⟨⟨Z403,Z5330,Z403,Z403⟩,⟨(R u32 Z1533 32),(R Z6532 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),(R Z7657 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3489⟩,⟨⟨(R u75 Z763 75),Z5560,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1765,(R Z6890 u89 89),Z1765,Z1765⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7780 u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3713⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5785,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1983,(R Z7155 u105 105),Z1983,Z1983⟩,Z2988,Z4733⟩⟩,⟨⟨⟨Z276,Z5131,Z276,Z276⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z6206 u74 74) u105 105),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z7501 u85 85) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 Z545 75),Z5369,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1577 32),(R Z6632 u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),(R Z7689 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3521⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5581,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1828,(R Z6988 u89 89),Z1828,Z1828⟩,⟨(R u118 Z2776 118),(R Z7822 u105 105),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3767⟩,⟨⟨(R u118 Z1140 118),Z5849,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2024,(R (R Z7216 u74 74) u89 89),Z2024,Z2024⟩,(R Z3025 u51 51),Z4791⟩⟩,⟨⟨⟨Z300,Z5179,Z300,Z300⟩,⟨(R u32 Z1425 32),Z6396,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R Z7580 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3339⟩,⟨⟨Z621,Z5401,Z621,Z621⟩,⟨(R u32 Z1630 32),(R Z6741 u105 105),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2471 48),(R Z7708 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3618⟩,⟨⟨Z967,Z5681,Z967,Z967⟩,⟨Z1870,(R Z7049 u74 74),Z1870,Z1870⟩,(R u115 Z2818 115),Z3829⟩,⟨⟨(R Z1195 u85 85),(R Z5988 u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2058 112),(R (R Z7236 u74 74) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3101,Z4881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z4900,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1200 u85 85),Z6008,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2070 112),(R (R (R Z7241 u74 74) u89 89) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3109⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5192,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),Z6416,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2312,Z7594,Z2312,Z2312⟩,Z3359⟩,⟨⟨Z652,Z5407,Z652,Z652⟩,⟨(R u32 Z1642 32),(R Z6761 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2477 112),(R (R Z7714 u89 89) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3635⟩,⟨⟨Z989,Z5692,Z989,Z989⟩,⟨Z1899,Z7080,Z1899,Z1899⟩,(R Z2837 u117 117),Z3847⟩⟩,⟨⟨⟨Z180,Z5017,Z180,Z180⟩,⟨(R u96 Z1241 96),Z6100,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2138,(R (R Z7274 u74 74) u105 105),Z2138,Z2138⟩,(R Z3155 u117 117)⟩,⟨⟨Z356,Z5288,Z356,Z356⟩,⟨Z1502,(R Z6480 u85 85),Z1502,Z1502⟩,⟨(R Z2347 u105 105),(R (R Z7639 u85 85) u89 89),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3439⟩,⟨⟨(R Z720 u74 74),Z5537,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6837 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z7748 u105 105),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3663⟩,⟨⟨Z1025,Z5751,Z1025,Z1025⟩,⟨Z1955,(R Z7127 u89 89),Z1955,Z1955⟩,(R u49 Z2907 49),Z3876⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5080,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1316,(R Z6180 u74 74),Z1316,Z1316⟩,⟨Z2200,(R Z7442 u89 89),Z2200,Z2200⟩,Z3234⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5337,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1548 96),Z6560,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),(R Z7666 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3500⟩,⟨⟨Z774,Z5565,Z774,Z774⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6939 u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u115 Z2664 115),Z7796,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3738⟩,⟨⟨Z1098,Z5824,Z1098,Z1098⟩,⟨Z1994,Z7168,Z1994,Z1994⟩,(R (R Z2996 u114 114) u121 121),Z4744⟩⟩,⟨⟨⟨Z288,Z5149,Z288,Z288⟩,⟨Z1375,Z6300,Z1375,Z1375⟩,⟨(R u48 Z2259 48),Z7536,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5378,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1599 96),Z6660,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),(R Z7695 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3564⟩,⟨⟨Z926,Z5597,Z926,Z926⟩,⟨Z1844,(R Z7002 u105 105),Z1844,Z1844⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7831 u105 105),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3793⟩,⟨⟨Z1155,Z5861,Z1155,Z1155⟩,⟨Z2029,(R Z7221 u74 74),Z2029,Z2029⟩,Z3052,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4917,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1209 32),Z6032,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),(R (R Z7246 u74 74) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3117⟩,⟨⟨Z329,Z5201,Z329,Z329⟩,⟨(R u96 Z1450 96),Z6436,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2318,Z7610,Z2318,Z2318⟩,Z3385⟩,⟨⟨Z660,Z5416,Z660,Z660⟩,⟨(R u96 Z1647 96),(R Z6811 u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2482 112),(R Z7719 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3642⟩,⟨⟨Z993,Z5704,Z993,Z993⟩,⟨(R (R Z1920 u97 97) u117 117),Z7105,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z2865,Z3855⟩⟩,⟨⟨⟨Z184,Z5036,Z184,Z184⟩,⟨(R u96 Z1247 96),(R Z6124 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2146,(R Z7280 u74 74),Z2146,Z2146⟩,(R Z3179 u54 54)⟩,⟨⟨Z377,Z5302,Z377,Z377⟩,⟨(R Z1516 u85 85),(R Z6493 u89 89),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2359 48),(R (R Z7645 u85 85) u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3456⟩,⟨⟨(R Z745 u11 11),Z5541,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1751,(R Z6849 u105 105),Z1751,Z1751⟩,⟨(R u115 Z2626 115),(R Z7753 u105 105),(R u115 Z2626 115),(R u115 Z2626 115)⟩,Z3672⟩,⟨⟨Z1031,Z5766,Z1031,Z1031⟩,⟨(R u118 Z1960 118),Z7139,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u49 Z2913 49),Z3880⟩⟩,⟨⟨⟨Z247,Z5087,Z247,Z247⟩,⟨Z1333,(R (R Z6188 u74 74) u85 85),Z1333,Z1333⟩,⟨(R Z2214 u11 11),Z7455,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3249⟩,⟨⟨(R u9 Z465 9),Z5353,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1558 96),Z6592,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R (R Z7671 u85 85) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3506⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5573,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6964 u105 105),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u49 Z2692 49),(R Z7801 u105 105),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3759⟩,⟨⟨Z1116,Z5831,Z1116,Z1116⟩,⟨Z2002,(R (R Z7204 u74 74) u89 89),Z2002,Z2002⟩,Z3005,Z4758⟩⟩,⟨⟨⟨Z292,Z5155,Z292,Z292⟩,⟨(R u75 Z1403 75),(R Z6324 u105 105),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2273 112),(R (R Z7567 u85 85) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3322⟩,⟨⟨(R Z590 u11 11),Z5391,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1604 96),Z6692,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),(R Z7699 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3575⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5659,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1854,(R Z7019 u105 105),Z1854,Z1854⟩,Z2791,Z3821⟩,⟨⟨Z1162,Z5870,Z1162,Z1162⟩,⟨(R u48 Z2038 48),(R Z7226 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3075,Z4848⟩⟩⟩,⟨⟨⟨⟨Z158,Z4950,Z158,Z158⟩,⟨(R u32 Z1216 32),Z6048,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u9 Z2090 9),(R (R Z7258 u74 74) u105 105),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3121⟩,⟨⟨Z346,Z5225,Z346,Z346⟩,⟨(R u96 Z1458 96),(R (R Z6449 u85 85) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2336,(R Z7616 u105 105),Z2336,Z2336⟩,Z3394⟩,⟨⟨(R Z667 u73 73),Z5513,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1652 96),(R Z6828 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2499 49),(R Z7727 u89 89),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3649⟩,⟨⟨Z1010,Z5727,Z1010,Z1010⟩,⟨Z1925,(R Z7118 u89 89),Z1925,Z1925⟩,(R u118 Z2879 118),Z3862⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5052,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u9 Z1264 9),Z6140,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2176,(R Z7292 u74 74),Z2176,Z2176⟩,(R u118 Z3189 118)⟩,⟨⟨Z382,Z5312,Z382,Z382⟩,⟨(R u32 Z1530 32),(R Z6520 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2364 48),(R (R Z7653 u85 85) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3465⟩,⟨⟨(R Z749 u11 11),Z5548,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6866 u105 105),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2647,Z7775,Z2647,Z2647⟩,Z3703⟩,⟨⟨Z1041,Z5775,Z1041,Z1041⟩,⟨Z1972,Z7150,Z1972,Z1972⟩,Z2962,Z3884⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5113,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1355 u89 89),(R (R Z6192 u74 74) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2236 u105 105),(R Z7472 u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3260⟩,⟨⟨Z475,Z5361,Z475,Z475⟩,⟨Z1572,Z6616,Z1572,Z1572⟩,⟨(R u48 Z2408 48),(R Z7684 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3515⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5577,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1821,(R Z6983 u89 89),Z1821,Z1821⟩,⟨(R u49 Z2699 49),Z7814,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3763⟩,⟨⟨(R u118 Z1137 118),Z5837,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2018,(R Z7212 u74 74),Z2018,Z2018⟩,Z3015,Z4768⟩⟩,⟨⟨⟨Z297,Z5172,Z297,Z297⟩,⟨(R u32 Z1419 32),(R Z6360 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R Z7576 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3333⟩,⟨⟨(R u75 Z601 75),Z5396,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1608 96),(R Z6720 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2462 48),(R Z7704 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3615⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5669,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1865,(R Z7043 u74 74),Z1865,Z1865⟩,Z2807,Z3826⟩,⟨⟨Z1184,Z5956,Z1184,Z1184⟩,⟨(R u48 Z2047 48),(R (R (R Z7231 u74 74) u85 85) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3081,Z4864⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5001,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),(R Z6059 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u9 Z2099 9),(R Z7264 u74 74),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3131⟩,⟨⟨(R Z351 u67 67),Z5267,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1484,(R Z6460 u85 85),Z1484,Z1484⟩,⟨(R Z2343 u105 105),(R (R Z7634 u85 85) u89 89),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3433⟩,⟨⟨Z694,Z5526,Z694,Z694⟩,⟨(R u96 Z1658 96),(R (R Z6832 u89 89) u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R Z7731 u89 89),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3656⟩,⟨⟨Z1017,Z5745,Z1017,Z1017⟩,⟨Z1942,(R Z7122 u89 89),Z1942,Z1942⟩,(R u49 Z2898 49),Z3869⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5071,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u9 Z1273 9),Z6160,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R Z2188 u74 74),(R Z7434 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3207⟩,⟨⟨Z404,Z5332,Z404,Z404⟩,⟨(R u32 Z1534 32),Z6536,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R Z7658 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3491⟩,⟨⟨Z765,Z5561,Z765,Z765⟩,⟨Z1770,(R Z6894 u105 105),Z1770,Z1770⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7781 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3715⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5787,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1984,(R Z7156 u105 105),Z1984,Z1984⟩,Z2991,Z4734⟩⟩,⟨⟨⟨Z277,Z5134,Z277,Z277⟩,⟨(R Z1359 u74 74),(R (R Z6208 u74 74) u105 105),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2248 48),(R Z7513 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z548 75),Z5370,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1578 32),(R Z6640 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R (R Z7690 u89 89) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3524⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5582,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1830,(R Z6989 u89 89),Z1830,Z1830⟩,⟨(R u118 Z2780 118),(R Z7827 u105 105),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3769⟩,⟨⟨(R u118 Z1141 118),Z5852,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2025,(R Z7217 u74 74),Z2025,Z2025⟩,(R u115 Z3030 115),Z4793⟩⟩,⟨⟨⟨Z308,Z5186,Z308,Z308⟩,⟨(R u32 Z1426 32),(R Z6402 u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),(R (R Z7581 u89 89) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3341⟩,⟨⟨Z622,Z5402,Z622,Z622⟩,⟨(R u32 Z1636 32),Z6746,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2472 112),(R Z7709 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3619⟩,⟨⟨(R u115 Z969 115),Z5685,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1871,(R Z7050 u74 74),Z1871,Z1871⟩,(R u115 Z2819 115),Z3830⟩,⟨⟨(R Z1196 u85 85),Z5992,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2061 112),(R (R Z7237 u74 74) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3103,Z4885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z4902,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1201,Z6016,Z1201,Z1201⟩,⟨(R u112 Z2071 112),(R (R Z7242 u74 74) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3113⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5194,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),Z6420,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2313,(R Z7598 u105 105),Z2313,Z2313⟩,Z3378⟩,⟨⟨Z654,Z5411,Z654,Z654⟩,⟨(R u96 Z1643 96),Z6784,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2478 112),(R (R Z7715 u89 89) u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3637⟩,⟨⟨Z990,Z5694,Z990,Z990⟩,⟨Z1901,(R Z7095 u85 85),Z1901,Z1901⟩,Z2840,Z3848⟩⟩,⟨⟨⟨Z181,Z5019,Z181,Z181⟩,⟨(R u96 Z1242 96),(R Z6104 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2141,(R (R Z7275 u74 74) u105 105),Z2141,Z2141⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z357,Z5289,Z357,Z357⟩,⟨Z1508,(R Z6484 u85 85),Z1508,Z1508⟩,⟨(R u48 Z2349 48),(R (R Z7640 u85 85) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3451⟩,⟨⟨Z721,Z5538,Z721,Z721⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6838 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R Z7750 u105 105),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3665⟩,⟨⟨Z1027,Z5752,Z1027,Z1027⟩,⟨(R u118 Z1956 118),(R Z7130 u105 105),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u49 Z2908 49),Z3877⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5081,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,(R Z6182 u74 74),Z1317,Z1317⟩,⟨Z2201,(R Z7443 u89 89),Z2201,Z2201⟩,Z3235⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5338,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1549 96),Z6572,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R (R Z7667 u85 85) u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3501⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5568,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u115 Z1797 115),(R Z6948 u89 89),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2671,(R Z7797 u105 105),Z2671,Z2671⟩,Z3741⟩,⟨⟨Z1100,Z5825,Z1100,Z1100⟩,⟨Z1995,(R (R Z7191 u74 74) u89 89),Z1995,Z1995⟩,(R (R Z2997 u114 114) u121 121),Z4745⟩⟩,⟨⟨⟨Z289,Z5150,Z289,Z289⟩,⟨Z1378,(R Z6304 u85 85),Z1378,Z1378⟩,⟨(R u48 Z2260 48),(R Z7546 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5380,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1600 96),Z6664,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),(R Z7696 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3568⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5649,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1846,(R Z7009 u105 105),Z1846,Z1846⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7832 u105 105),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3794⟩,⟨⟨Z1159,Z5862,Z1159,Z1159⟩,⟨Z2030,(R Z7223 u74 74),Z2030,Z2030⟩,Z3054,Z4824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4923,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1210 32),(R Z6036 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2086,(R (R Z7247 u74 74) u89 89),Z2086,Z2086⟩,Z3118⟩,⟨⟨Z340,Z5202,Z340,Z340⟩,⟨(R u96 Z1451 96),Z6440,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2330,(R Z7612 u105 105),Z2330,Z2330⟩,Z3388⟩,⟨⟨Z664,Z5417,Z664,Z664⟩,⟨(R u96 Z1648 96),(R (R Z6818 u85 85) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2483 112),(R Z7720 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3644⟩,⟨⟨Z997,Z5706,Z997,Z997⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7107 u85 85) u89 89),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R Z2866 u54 54),Z3859⟩⟩,⟨⟨⟨Z185,Z5038,Z185,Z185⟩,⟨(R u9 Z1257 9),(R Z6128 u89 89),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2153,(R Z7289 u74 74),Z2153,Z2153⟩,Z3181⟩,⟨⟨Z378,Z5306,Z378,Z378⟩,⟨(R u32 Z1520 32),(R Z6495 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),(R Z7649 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3458⟩,⟨⟨(R Z746 u11 11),Z5543,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1753,(R Z6856 u105 105),Z1753,Z1753⟩,⟨Z2628,Z7770,Z2628,Z2628⟩,Z3680⟩,⟨⟨Z1036,Z5767,Z1036,Z1036⟩,⟨(R u118 Z1962 118),Z7143,(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z2946,Z3881⟩⟩,⟨⟨⟨Z261,Z5107,Z261,Z261⟩,⟨Z1348,(R (R Z6189 u74 74) u89 89),Z1348,Z1348⟩,⟨(R u75 Z2224 75),Z7459,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3250⟩,⟨⟨(R u9 Z469 9),Z5356,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1559 96),Z6596,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R (R Z7672 u85 85) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5574,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,(R (R Z6971 u85 85) u89 89),Z1818,Z1818⟩,⟨(R u49 Z2693 49),(R Z7802 u105 105),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3760⟩,⟨⟨(R Z1119 u54 54),Z5832,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2007,(R Z7206 u74 74),Z2007,Z2007⟩,Z3006,Z4760⟩⟩,⟨⟨⟨Z293,Z5168,Z293,Z293⟩,⟨(R u75 Z1406 75),Z6328,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2274 112),(R Z7568 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3326⟩,⟨⟨Z591,Z5393,Z591,Z591⟩,⟨(R u96 Z1605 96),Z6696,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2456 48),(R Z7701 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3579⟩,⟨⟨Z936,Z5660,Z936,Z936⟩,⟨Z1857,(R Z7020 u105 105),Z1857,Z1857⟩,Z2795,Z3823⟩,⟨⟨Z1164,Z5871,Z1164,Z1164⟩,⟨(R u48 Z2039 48),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3077,Z4860⟩⟩⟩,⟨⟨⟨⟨Z159,Z4971,Z159,Z159⟩,⟨(R u32 Z1218 32),Z6052,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u9 Z2093 9),(R Z7261 u74 74),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3124⟩,⟨⟨(R Z347 u67 67),Z5227,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1466,(R (R Z6450 u85 85) u89 89),Z1466,Z1466⟩,⟨Z2337,(R Z7617 u105 105),Z2337,Z2337⟩,Z3395⟩,⟨⟨(R Z669 u73 73),Z5521,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1654 96),(R Z6829 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7728 u89 89),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3651⟩,⟨⟨Z1014,Z5728,Z1014,Z1014⟩,⟨Z1928,(R Z7119 u89 89),Z1928,Z1928⟩,(R u118 Z2882 118),Z3863⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5053,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u9 Z1266 9),(R Z6144 u105 105),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2179,(R Z7416 u105 105),Z2179,Z2179⟩,(R u118 Z3192 118)⟩,⟨⟨Z400,Z5328,Z400,Z400⟩,⟨(R u32 Z1531 32),(R Z6524 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),(R Z7654 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3467⟩,⟨⟨(R u75 Z761 75),Z5549,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6867 u105 105),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2648,(R Z7778 u105 105),Z2648,Z2648⟩,Z3704⟩,⟨⟨Z1044,Z5776,Z1044,Z1044⟩,⟨Z1977,(R Z7152 u105 105),Z1977,Z1977⟩,(R Z2967 u50 50),Z3885⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5114,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6196 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2242,(R Z7473 u105 105),Z2242,Z2242⟩,Z3262⟩,⟨⟨Z478,Z5362,Z478,Z478⟩,⟨(R u32 Z1573 32),Z6624,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2409 48),(R Z7686 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3517⟩,⟨⟨Z883,Z5579,Z883,Z883⟩,⟨Z1822,(R Z6984 u89 89),Z1822,Z1822⟩,⟨(R u49 Z2700 49),(R Z7819 u105 105),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3764⟩,⟨⟨Z1138,Z5839,Z1138,Z1138⟩,⟨Z2019,(R Z7213 u74 74),Z2019,Z2019⟩,Z3018,Z4774⟩⟩,⟨⟨⟨Z298,Z5174,Z298,Z298⟩,⟨(R u32 Z1420 32),Z6380,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R Z7578 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3335⟩,⟨⟨(R Z617 u74 74),Z5397,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1628 32),(R Z6724 u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2465 48),(R (R Z7705 u89 89) u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3616⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5671,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1866,(R Z7044 u74 74),Z1866,Z1866⟩,(R Z2810 u51 51),Z3827⟩,⟨⟨Z1191,Z5960,Z1191,Z1191⟩,⟨(R u48 Z2048 48),(R (R Z7234 u74 74) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3092,Z4866⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5013,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z6080,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u9 Z2102 9),(R (R Z7265 u74 74) u105 105),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3147⟩,⟨⟨(R Z352 u67 67),Z5269,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1485,(R (R Z6467 u85 85) u105 105),Z1485,Z1485⟩,⟨(R Z2344 u105 105),(R (R Z7635 u85 85) u89 89),(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3434⟩,⟨⟨Z695,Z5529,Z695,Z695⟩,⟨Z1712,(R Z6833 u89 89),Z1712,Z1712⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z7732 u89 89),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3658⟩,⟨⟨Z1018,Z5746,Z1018,Z1018⟩,⟨Z1946,(R Z7124 u89 89),Z1946,Z1946⟩,(R u49 Z2901 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5072,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z6164,Z1307,Z1307⟩,⟨Z2189,(R Z7435 u89 89),Z2189,Z2189⟩,Z3211⟩,⟨⟨Z405,Z5333,Z405,Z405⟩,⟨(R u32 Z1535 32),(R Z6544 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),(R Z7659 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3495⟩,⟨⟨(R u75 Z768 75),Z5562,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6906 u74 74) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u115 Z2659 115),Z7783,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3716⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5788,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1989,(R Z7157 u105 105),Z1989,Z1989⟩,(R (R Z2993 u114 114) u121 121),Z4737⟩⟩,⟨⟨⟨Z281,Z5136,Z281,Z281⟩,⟨Z1360,(R Z6212 u74 74),Z1360,Z1360⟩,⟨(R u48 Z2253 48),(R Z7514 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5372,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1579 32),(R Z6647 u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),(R Z7691 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3525⟩,⟨⟨Z920,Z5583,Z920,Z920⟩,⟨Z1832,(R Z6990 u89 89),Z1832,Z1832⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7828 u105 105),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3771⟩,⟨⟨(R Z1142 u85 85),Z5857,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2026,(R Z7218 u74 74),Z2026,Z2026⟩,(R u115 Z3033 115),Z4795⟩⟩,⟨⟨⟨Z309,Z5188,Z309,Z309⟩,⟨(R u32 Z1430 32),(R Z6404 u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R Z7584 u89 89),Z2295,Z2295⟩,Z3351⟩,⟨⟨(R u9 Z624 9),Z5404,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1638 32),(R (R Z6752 u74 74) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2473 112),(R Z7710 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3620⟩,⟨⟨(R u115 Z971 115),Z5686,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7071 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2823,Z3831⟩,⟨⟨(R Z1197 u85 85),Z5996,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2064 112),(R (R Z7238 u74 74) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3105,Z4887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23340 ok23340)
