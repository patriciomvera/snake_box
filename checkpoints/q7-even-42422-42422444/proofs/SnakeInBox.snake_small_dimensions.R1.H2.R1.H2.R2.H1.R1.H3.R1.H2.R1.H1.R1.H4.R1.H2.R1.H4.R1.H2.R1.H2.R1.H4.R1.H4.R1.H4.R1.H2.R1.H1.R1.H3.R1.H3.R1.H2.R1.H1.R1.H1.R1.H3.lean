import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36637 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3342667) (lf 8560199059796312801302) (lf 2113540)) (node (lf 31338833174565) (lf 7379535385880762466334) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 17248092168) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 693629117190586376) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863553039) (lf 7822104113566684741648) (lf 9224137738959569895460) (lf 43433863553039)) (node (lf 25841409253391) (lf 8855355982071061905448) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465225) (lf 1157518572252381198) (lf 5436465225) (lf 5436465225)) (node (lf 8121131093) (lf 93468555034646) (lf 8121131093) (lf 8121131093))) (node (node (lf 47832447049751) (lf 7379409281792660979736) (lf 1044943972986585158) (lf 47832447049751)) (node (lf 1499287) (lf 8043708253324154880046) (lf 1499287) (lf 1499287)) (node (lf 5973286937) (lf 1157536165915082788) (lf 5973286937) (lf 5973286937)) (node (lf 139105067180221) (lf 129757942218856) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 990895282853224596) (lf 8043564128240474112028) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12819325103) (lf 9371927876426256826426) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 141301337981010) (lf 8523604047) (lf 8523604047)) (node (lf 3277083) (lf 6272568606372032331796) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 8560027925209495666714) (lf 10134560903)) (node (lf 101716168319113) (lf 8043708244528061857822) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 945830697196208136) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 7453376393276635529224) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697607) (lf 8043492064049366286352) (lf 945846089486581796) (lf 113811198697607)) (node (lf 3288719377) (lf 9298239969427482083368) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 747686058761961492) (lf 16174948553) (lf 16174948553)) (node (lf 139654621610198) (lf 129752707727386) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 963870386419851398) (lf 7896017195049270280216) (lf 1062964968163213394) (lf 963870386419851398)) (node (lf 16711622825) (lf 9298239972726016966702) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195803) (lf 1044926383820439590) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105599) (lf 6051225688587089690638) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843104910) (lf 9297996768450533867548) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564849) (lf 9298239987019668127816) (lf 1564849) (lf 1564849)) (node (lf 1056849) (lf 1157562559026380908) (lf 1056849) (lf 1056849)) (node (lf 3260711) (lf 7305676346494193844244) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 8560181047596826542106) (lf 40133852274697)) (node (lf 96218878664843) (lf 6420241649148895789096) (lf 96218878664843) (lf 96218878664843)) (node (lf 1053962173263995018) (lf 17248206870) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 132507057627309) (lf 1062924286232985608) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059465) (lf 8855220860888101011472) (lf 8560181056392919564330) (lf 114908697059465)) (node (lf 16174686353) (lf 7600977387255553949740) (lf 16174686353) (lf 16174686353)) (node (lf 14832804051) (lf 909815645481811990) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979483) (lf 115459861659686) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7969822190145161576584) (lf 8855401009271242670104) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845856923) (lf 7896107283534492270646) (lf 16845856923) (lf 16845856923)) (node (lf 120410684874907) (lf 93469293789226) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 747675611254013966) (lf 3449251) (lf 3449251))) (node (node (lf 1315079681447600132) (lf 6346436652957855711262) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13758963845) (lf 9298122896727891165262) (lf 13758963845) (lf 13758963845)) (node (lf 9445732885817342951584) (lf 127552476479496) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522861) (lf 945837293393559572) (lf 3522861) (lf 3522861)))) (node (node (node (lf 6198790635083801870468) (lf 3441021) (lf 9224434971037418749978) (lf 6198790635083801870468)) (node (lf 11068532859376786292772) (lf 8043600163634562908200) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 61028197523471) (lf 17248878696) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 137448483930126) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 9372062961325334003728) (lf 1044928579823796266) (lf 99516339658901)) (node (lf 12685058197) (lf 7600878309163263246382) (lf 12685058197) (lf 12685058197)) (node (lf 122609976631495) (lf 1157533966220705818) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663447738) (lf 127556637229126) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 120407194820747) (lf 7895918118056491204636) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058221) (lf 9150485882748046737466) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 1157562556476244038) (lf 14832853205) (lf 14832853205)) (node (lf 3490065) (lf 909805197436993550) (lf 3490065) (lf 3490065))) (node (node (lf 161631296618535) (lf 7379481342685233922078) (lf 161631296618535) (lf 161631296618535)) (node (lf 179225630408775) (lf 9372026971011221946454) (lf 179225630408775) (lf 179225630408775)) (node (lf 15503777959) (lf 7748299118475156291592) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 738672809643114518) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 9262121092) (lf 3539277) (lf 8560235088593331830806) (lf 9262121092)) (node (lf 57727112224777) (lf 7896044219945569435678) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399367) (lf 725162012505718792) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063144) (lf 7305649318299359805448) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1216014783430770703) (lf 9297843639466133225488) (lf 8707755005684329529380) (lf 1216014783430770703)) (node (lf 61026049810447) (lf 9150512894450206359592) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965261) (lf 1157536164438687758) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 127553416003606) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033116695) (lf 8043492068447412797464) (lf 108859436679238) (lf 1252047979033116695)) (node (lf 8120639541) (lf 9371873826633658515502) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 90170758955044) (lf 16711885015) (lf 16711885015)) (node (lf 1153060608667254972) (lf 15838593132) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 52228882915351) (lf 6862999529118679597084) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292319) (lf 9298276008120105762874) (lf 12819292319) (lf 12819292319)) (node (lf 17114587355) (lf 1157554862176436328) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 7305604288900155785236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 7305658335394219212826) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 9371873817837565493278) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181424653697099) (lf 1157554855733985288) (lf 181424653697099) (lf 181424653697099)) (node (lf 68726792233005) (lf 891787500795248648) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7600842263877932630150) (lf 6346436645261274316816) (lf 1125990074984333348) (lf 7600842263877932630150)) (node (lf 3288670225) (lf 9372080988917983051816) (lf 3288670225) (lf 3288670225)) (node (lf 5839167571) (lf 1157533965818052628) (lf 5839167571) (lf 5839167571)) (node (lf 139653413519542) (lf 91270471270436) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 48929945346069) (lf 8855274908481676066840) (lf 127551134351464) (lf 48929945346069)) (node (lf 67624193450011) (lf 9372080992216517935150) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072629275) (lf 141298385141798) (lf 67626072629275) (lf 67626072629275)) (node (lf 3162371) (lf 693632415725469710) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 9371864809538799108124) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 8855365009061525962828) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 141304022384750) (lf 1827025) (lf 1827025)) (node (lf 3424553) (lf 765693308298412052) (lf 3424553) (lf 3424553)))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 9224263834251578359834) (lf 84122371432583)) (node (lf 102816082649227) (lf 9297933724652820332584) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124504285802504266) (lf 17248321572) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9298240007368016167116) (lf 81373390077966) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7674638256168252850312) (lf 9150404794865009737744) (lf 7748542331546732412970) (lf 7674638256168252850312)) (node (lf 1523892) (lf 9298086849239174463532) (lf 1523892) (lf 1523892)) (node (lf 14832803989) (lf 1157552657650221078) (lf 14832803989) (lf 14832803989)) (node (lf 68727731871803) (lf 11141021734) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50029859676187) (lf 9372026936926361485336) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 9371864823832450269238) (lf 4094124077) (lf 4094124077)) (node (lf 8191345281055680184474) (lf 1157562554597195818) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3383707) (lf 7748398200965493506062) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 7379454321087469649950) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369674957) (lf 9371927887421373104206) (lf 15369674957) (lf 15369674957)) (node (lf 15705358564) (lf 137448081276936) (lf 15705358564) (lf 15705358564)) (node (lf 3522871) (lf 1125981278891311124) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7379454317793767399558) (lf 3359103) (lf 6272640672762163413028) (lf 7379454317793767399558)) (node (lf 103915460059301) (lf 7379535391378320605224) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 1319028) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279994892218925104) (lf 91269397528596) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117110136316053) (lf 6346382606463792283672) (lf 93466273890346) (lf 117110136316053)) (node (lf 31339772698647) (lf 8855274920576303972398) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1157540563290570778) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144052309766652090) (lf 137452242026566) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 981871590655615114) (lf 9297870667660967264284) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091037) (lf 8855364999165921312826) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1157552661139882058) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 8707809036785230168078) (lf 3211543) (lf 3211543))) (node (node (lf 96218610196615) (lf 8855220868584682405918) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007486189767) (lf 9298239996915272777818) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129453998121) (lf 7305586267904576503816) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342663) (lf 7453250300183650320406) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 2483200005) (lf 3424597) (lf 1062931982814380054) (lf 2483200005)) (node (lf 101716168335525) (lf 9297996769550045495326) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125705) (lf 1157516372826439688) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052578913616040) (lf 7748380183268449107976) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 96216999387271) (lf 6862891436130552741904) (lf 7748542328248197529636) (lf 96216999387271)) (node (lf 105015105904807) (lf 8043744278822639026216) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965201) (lf 1157552657113350158) (lf 7583965201) (lf 7583965201)) (node (lf 17114800343) (lf 137449020801046) (lf 17114800343) (lf 17114800343))) (node (node (lf 118209782161559) (lf 6641584554839210524696) (lf 945866979804856394) (lf 118209782161559)) (node (lf 12416639157) (lf 8855401021365870575662) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 765703206922960934) (lf 14564368537) (lf 14564368537)) (node (lf 17114816735) (lf 16778215534) (lf 17114816735) (lf 17114816735))) (node (node (lf 34636696838159) (lf 7379535384781250838556) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 9298086864632337252424) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 141302814376040) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 693635714260353044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 7305676349792728727578) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 8855419026968287068190) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 113813212455051) (lf 141296371925000) (lf 113813212455051) (lf 113813212455051)) (node (lf 132507057873069) (lf 909801899304763400) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187857) (lf 7895963147455695224848) (lf 8560054953404329705510) (lf 1187857)) (node (lf 11879702697) (lf 8043564137036567134252) (lf 11879702697) (lf 11879702697)) (node (lf 119861130461395) (lf 1062938032678469652) (lf 119861130461395) (lf 119861130461395)) (node (lf 13872528070710125068344) (lf 115459727441956) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 84628054252200188107210772) (lf 8043708241229526974488) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107371) (lf 8855364995867386429492) (lf 12685107371) (lf 12685107371)) (node (lf 138003542139091) (lf 1157533967294447658) (lf 138003542139091) (lf 138003542139091)) (node (lf 3252619) (lf 7305649321597894688782) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 8043744272225569259548) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 8855419052257054507084) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 82472499068936) (lf 1810641) (lf 1810641)) (node (lf 3162411) (lf 7748542319452104507412) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261111943) (lf 3473785) (lf 945840591928442906) (lf 110512261111943)) (node (lf 1053944579064430763) (lf 7600842277067709333544) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15906480331) (lf 17248370730) (lf 15906480331) (lf 15906480331)) (node (lf 9298226494919463764140) (lf 93468018163726) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004497941) (lf 7896107262643771342864) (lf 909820591002435626) (lf 29139004497941)) (node (lf 64325524299813) (lf 9150666019036560490540) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106488855) (lf 88520753315862) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 115460130095146) (lf 8255135803) (lf 8255135803))) (node (node (lf 1270064574955225115) (lf 6420178592157042720796) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107765) (lf 9150566945342316298294) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 1157540566243360838) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 9224137726864941989902) (lf 3326217) (lf 3326217))) (node (node (lf 1026919682631073957) (lf 9371702681051725103134) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125358554317000) (lf 9372062995410194464846) (lf 125358554317000) (lf 125358554317000)) (node (lf 1941733) (lf 7305550239107557474312) (lf 1941733) (lf 1941733)) (node (lf 3375425) (lf 693636813771980822) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624270987) (lf 3539327) (lf 9224119724561060380708) (lf 13624270987)) (node (lf 846773498580123812) (lf 9150422822457658785832) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122609439662223) (lf 725160913396727822) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011597586608) (lf 115458653700116) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 810733705035423876) (lf 8043483061248158040088) (lf 8560199086184591867974) (lf 810733705035423876)) (node (lf 1515703) (lf 7600959373956556062766) (lf 1515703) (lf 1515703)) (node (lf 14430036119) (lf 141297579884570) (lf 14430036119) (lf 14430036119)) (node (lf 68727329366109) (lf 13556891722) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 8855193845887406506012) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 8043735281518988918842) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 141300801110090) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 1044913186258354190) (lf 3375385) (lf 3375385))) (node (node (lf 100617059360903) (lf 7600869293167915466782) (lf 100617059360903) (lf 100617059360903)) (node (lf 127007083520135) (lf 9298276037806919712880) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789404873) (lf 675614718681071624) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457353) (lf 765694407810039830) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 11074183301) (lf 3318163) (lf 6272631660065350516762) (lf 11074183301)) (node (lf 128105521160359) (lf 8043681222930297585694) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638143177) (lf 909815644542287880) (lf 15638143177) (lf 15638143177)) (node (lf 16846250187) (lf 8560054936911655288840) (lf 16846250187) (lf 16846250187))) (node (node (lf 96217938911371) (lf 6862900443329807499280) (lf 9224281854147646013476) (lf 96217938911371)) (node (lf 792729753094504590) (lf 9150566937645734903848) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14027448465) (lf 141296774529038) (lf 14027448465) (lf 14027448465)) (node (lf 17114652887) (lf 108861986488346) (lf 17114652887) (lf 17114652887))) (node (node (lf 819742003801809030) (lf 6715398552731947221016) (lf 1062960570116702282) (lf 819742003801809030)) (node (lf 12416622761) (lf 9150566940944269787182) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 909818394999078950) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 666610817961197582) (lf 1056895) (lf 1056895))) (node (node (lf 87421577519247) (lf 7896044218846057807900) (lf 87421577519247) (lf 87421577519247)) (node (lf 466993) (lf 9298122893429356281928) (lf 466993) (lf 466993)) (node (lf 778321) (lf 141303082762348) (lf 778321) (lf 778321)) (node (lf 3309861) (lf 7453223277486374420500) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133315338245) (lf 3309935) (lf 765696606430642202) (lf 40133315338245)) (node (lf 163830319906859) (lf 9298239963929923944478) (lf 163830319906859) (lf 163830319906859)) (node (lf 120410416439435) (lf 17248141326) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057823949) (lf 945830696323792904) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035244966473436872712) (lf 7379481334988652527632) (lf 8560235097389424853030) (lf 10035244966473436872712)) (node (lf 11879686289) (lf 9371765739143089799212) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1157516373765963798) (lf 1744981) (lf 1744981)) (node (lf 16712016057) (lf 137449960325156) (lf 16712016057) (lf 16712016057))) (node (node (lf 101715094446217) (lf 9150539907251877609496) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325083) (lf 9150666023434607001652) (lf 12819325083) (lf 12819325083)) (node (lf 138003676356819) (lf 1157540564364312618) (lf 138003676356819) (lf 138003676356819)) (node (lf 3318163) (lf 738668411999256590) (lf 3318163) (lf 3318163))) (node (node (lf 24741763391493) (lf 9371927859933582409756) (lf 24741763391493) (lf 24741763391493)) (node (lf 2105505) (lf 9372062994310682837068) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 93467615510536) (lf 2105561) (lf 2105561)) (node (lf 3309867) (lf 9224281845351552991252) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 1044919783730774042) (lf 92919001391241)) (node (lf 1417261) (lf 9150368779262130241576) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 17248632906) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 127552879132686) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29139004465157) (lf 8855364976076177129488) (lf 945849387618811946) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 9372080991117006307372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12617996333166656798742) (lf 1157516374034399258) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 140204578791611) (lf 11409457194) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 120407194837147) (lf 7379409283991684235292) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 9372062982216054931510) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 108862456578118) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 891790798927478798) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 7600833264370896437278) (lf 1368103) (lf 1368103)) (node (lf 125358554316932) (lf 8855419057754612645974) (lf 125358554316932) (lf 125358554316932)) (node (lf 15638257863) (lf 639585921662042120) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 7305649325995941199894) (lf 3506497) (lf 3506497)))) (node (node (node (lf 909820593553129611) (lf 6346364587667236257808) (lf 8560054952304818077732) (lf 909820593553129611)) (node (lf 1062952877763674276) (lf 7896107275837910876200) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 999913480378728590) (lf 1157515273717448718) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1007733) (lf 9933062164) (lf 1007733) (lf 1007733))) (node (node (lf 1237015) (lf 6420178589958019465240) (lf 8560235114981610897478) (lf 1237015)) (node (lf 12819292311) (lf 9371846805035894243374) (lf 12819292311) (lf 12819292311)) (node (lf 5973401625) (lf 1157516374705487908) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 129756465823826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478164998020239958042) (lf 8855211860285916020764) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228243487) (lf 9371909862027747311674) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 1157552661676752978) (lf 8523604059) (lf 8523604059)) (node (lf 3490073) (lf 1125977980356378638) (lf 3490073) (lf 3490073))) (node (node (lf 1035927981128999046) (lf 6863008537417445982238) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1035941177416278150) (lf 1319041) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835899593) (lf 7748326140072920563720) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195211) (lf 8707754997987748134934) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 1106053) (lf 3391821) (lf 8707773012386257649686) (lf 1106053)) (node (lf 22542605918217) (lf 7527109338470707314718) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098593321030) (lf 725157614459142152) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 132506789159081) (lf 9224065665972369047560) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43433863667727) (lf 7895891089861657165840) (lf 7453376408669798318116) (lf 43433863667727)) (node (lf 61026049810471) (lf 9371864816135868874792) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965263) (lf 891801246435426318) (lf 7583965263) (lf 7583965263)) (node (lf 8389566549) (lf 108861718052886) (lf 8389566549) (lf 8389566549))) (node (node (lf 1252030385236410391) (lf 7526983234382605828120) (lf 9224416980828165046342) (lf 1252030385236410391)) (node (lf 12282290327) (lf 8855364992568851546158) (lf 12282290327) (lf 12282290327)) (node (lf 8120901657) (lf 1044925284308811812) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606910140) (lf 15570157672) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1302559) (lf 8855220867485170778140) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 9150666026733141884986) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 1126015366369067090) (lf 8523603999) (lf 8523603999)) (node (lf 3375389) (lf 9224047658170929299476) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 738675008666370074) (lf 11208302727)) (node (lf 128105521160357) (lf 8855364983772758523934) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033081294923) (lf 1157540562082611208) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 7748524298456525225992) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198828687) (lf 9150296708473952649232) (lf 9224317882944665042980) (lf 113811198828687)) (node (lf 7583703087) (lf 9372026945722454507560) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 1157516373631746068) (lf 14027399313) (lf 14027399313)) (node (lf 139654621610166) (lf 10335666202) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 1253401) (lf 7379517368183718068248) (lf 115456506445906) (lf 1253401)) (node (lf 16711622809) (lf 9372026949020989390894) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 1157552658723962918) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 8559982882616152113166) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843072142) (lf 9371783744745506291740) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564833) (lf 9372026963314640552008) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 10805477486) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309863) (lf 7453250299084138692628) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 8707755000186771390490) (lf 40134926016521)) (node (lf 102815948431499) (lf 8043555127638289121320) (lf 102815948431499) (lf 102815948431499)) (node (lf 1053962173398212746) (lf 10805788698) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104127590605) (lf 74774576218120) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114910844559503) (lf 9371729694952907980816) (lf 891806192090267690) (lf 114910844559503)) (node (lf 12550856885) (lf 8043699245025388494892) (lf 12550856885) (lf 12550856885)) (node (lf 121510330785941) (lf 1157536164975558678) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827377979451) (lf 127554489745446) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7969822190145161560200) (lf 9150548914451132366872) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001260044443) (lf 8855337975369133785142) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855771) (lf 141298653577258) (lf 138003407855771) (lf 138003407855771)) (node (lf 3482023) (lf 9224119712466432475150) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 6420223629252828135454) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369674953) (lf 9371909873022863589454) (lf 15369674953) (lf 15369674953)) (node (lf 1892581) (lf 129751499767816) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 9224317874148572020756) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7379382255801213173892) (lf 3473789) (lf 84670180868122) (lf 7379382255801213173892)) (node (lf 11068532865974057410602) (lf 8855256902879259574312) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 61029271330831) (lf 17248911468) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129856946281) (lf 82473304375316) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525703317) (lf 9372080975723843518480) (lf 9224416965435002257450) (lf 117108525703317)) (node (lf 12148056213) (lf 7379535394676855488558) (lf 12148056213) (lf 12148056213)) (node (lf 14967038163) (lf 909815645750247450) (lf 14967038163) (lf 14967038163)) (node (lf 1144052860663316666) (lf 129755660517446) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 120409073901723) (lf 8043492070646436053020) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 8043699252721969889338) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 945866983227408458) (lf 14832853197) (lf 14832853197)) (node (lf 3522833) (lf 909805197839646734) (lf 3522833) (lf 3522833))) (node (node (lf 161631833489447) (lf 7600842271570151194654) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167279687) (lf 9372062999808240975958) (lf 179226167279687) (lf 179226167279687)) (node (lf 1908841) (lf 666607519023661064) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 738672810045767702) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1089541) (lf 3227987) (lf 8707809041183276679190) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 8043618172535514284062) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14564270279) (lf 738678858701897736) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 7453223270889304653832) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87420906365067) (lf 9371630615761105649680) (lf 891802893555384356) (lf 87420906365067)) (node (lf 61026049777679) (lf 9298086847040151207976) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 945844441963970574) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 129752439291926) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100615985504407) (lf 8855148807692109463576) (lf 1126008766682005574) (lf 100615985504407)) (node (lf 3825541145) (lf 9150539919346505515054) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 141298250973220) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 15838642284) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870927) (lf 6863008536317934354460) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325175) (lf 9372062984415078187066) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 127554154250344) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 8559982885914686996500) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 747682207921127450) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 8043735266125826129950) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 181425459003467) (lf 88519813742600) (lf 181425459003467) (lf 181425459003467)) (node (lf 1639378441600868428) (lf 7748542312855034740744) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 7600842271574581174410) (lf 6420223621556246741008) (lf 7305676356389798494246) (lf 7600842271574581174410)) (node (lf 7583703081) (lf 6862972516317008347180) (lf 7583703081) (lf 7583703081)) (node (lf 6107619411) (lf 909815645347594260) (lf 6107619411) (lf 6107619411)) (node (lf 66528306077785) (lf 93469494558756) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 31337759301641) (lf 7896107267041817853976) (lf 1126027458379628648) (lf 31337759301641)) (node (lf 67623924883483) (lf 9371765743541136310324) (lf 67623924883483) (lf 67623924883483)) (node (lf 104575551798932480008470554) (lf 141298385190950) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3195139) (lf 9224065669270903930894) (lf 3195139) (lf 3195139))) (node (node (lf 270361) (lf 8043708243428550230044) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 9298086866831360507980) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 141304022384756) (lf 2105567) (lf 2105567)) (node (lf 3457321) (lf 7748524305053594992660) (lf 3457321) (lf 3457321)))) (node (node (node (lf 92918464454791) (lf 3408249) (lf 8560235090792355086362) (lf 92918464454791)) (node (lf 129205167055019) (lf 6715398561528040243240) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495254456089575501) (lf 11141390374) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 9298240007368016167084) (lf 84671925010446) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 936845490254913672) (lf 9371765723749927010320) (lf 8560199070791429079082) (lf 936845490254913672)) (node (lf 1523894) (lf 9371873825534146887724) (lf 1523894) (lf 1523894)) (node (lf 990910679573217428) (lf 1062938032812687382) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8523833435) (lf 137450094542886) (lf 8523833435) (lf 8523833435))) (node (node (lf 50031738724379) (lf 9372080980121890029592) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 9371900852629469298742) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 909835987185123398) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 8560054940210190172174) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499013) (lf 7600815249972386922526) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295867525) (lf 9150666037728258162766) (lf 14295867525) (lf 14295867525)) (node (lf 15906709733) (lf 5460875831733246869512) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 6051225692985136201750) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7379454317793767399556) (lf 3383707) (lf 7453232293481722200100) (lf 7379454317793767399556)) (node (lf 130303739125925) (lf 7600896320263237877800) (lf 130303739125925) (lf 130303739125925)) (node (lf 122609439695047) (lf 2105460) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057856689) (lf 93468420816916) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516339626117) (lf 6420169582758764707864) (lf 1125993373519167530) (lf 99516339626117)) (node (lf 1396149973103861782) (lf 9150422825756193669166) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 14430134423) (lf 1157552657918656538) (lf 14430134423) (lf 14430134423)) (node (lf 2072701) (lf 115462277578826) (lf 2072701) (lf 2072701))) (node (node (lf 981886983952629915) (lf 9371657643955939688476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341815) (lf 9150512904345811009594) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 1157554860163170378) (lf 16980353237) (lf 16980353237)) (node (lf 3277079) (lf 945833994456023054) (lf 3277079) (lf 3277079))) (node (node (lf 100616656707719) (lf 9297942726354516951070) (lf 100616656707719) (lf 100616656707719)) (node (lf 113812943986823) (lf 9372026973210245202010) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 7748308125674411048968) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375433) (lf 7748398205363540017174) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 10000343173) (lf 3359063) (lf 82471157612566) (lf 10000343173)) (node (lf 92919941079177) (lf 9371783745845017919518) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 765700456466169864) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 7305676339897124077576) (lf 16846266603) (lf 16846266603))) (node (node (lf 96217938927759) (lf 7600761199080276983824) (lf 8560199067492894195748) (lf 96217938927759)) (node (lf 96218744414351) (lf 8855401018067335692328) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448525) (lf 1062938032275816462) (lf 14027448525) (lf 14027448525)) (node (lf 17114800311) (lf 90170288537626) (lf 17114800311) (lf 17114800311))) (node (node (lf 100615985488007) (lf 7379454317788934766616) (lf 1044946171607187530) (lf 100615985488007)) (node (lf 12416639145) (lf 9150548926545760272430) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 1157518573862993958) (lf 16711885001) (lf 16711885001)) (node (lf 17114816703) (lf 16778215540) (lf 17114816703) (lf 17114816703))) (node (node (lf 52228882882575) (lf 7527109337371195686940) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 9371873840927309676616) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 1126027460996972648) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 9224065672569438814228) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7748398207562563272730) (lf 7305658333200028598407)) (node (lf 1400875) (lf 9150566932148176764958) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 1125988426656464904) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104127639757) (lf 8560235080896750436360) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854089) (lf 6715389541134645952528) (lf 7748524314949199642662) (lf 26939175854089)) (node (lf 11879702673) (lf 8855220876281263800364) (lf 11879702673) (lf 11879702673)) (node (lf 14363033811) (lf 141297177182228) (lf 14363033811) (lf 14363033811)) (node (lf 13872528070709319761976) (lf 129753378816036) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 84628054252200188107210760) (lf 9371873814539030609944) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107355) (lf 8043744285419708792884) (lf 12685107355) (lf 12685107355)) (node (lf 121510733439131) (lf 909820594022334506) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260675) (lf 7453223274187839537166) (lf 3260675) (lf 3260675))) (node (node (lf 1319065) (lf 8855419025868775440412) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 9298140910026889052236) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 84671522357256) (lf 2105565) (lf 2105565)) (node (lf 3195179) (lf 8560199058696801173524) (lf 3195179) (lf 3195179)))) (node (node (node (lf 84122371432581) (lf 3506553) (lf 9224317877447106904090) (lf 84122371432581)) (node (lf 1053937981860438154) (lf 7895990182247599030312) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15906513101) (lf 13288874054) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007367613317292) (lf 108861181181966) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46731190542357) (lf 9371864802941729341456) (lf 9224281857446180896810) (lf 46731190542357)) (node (lf 64324987297813) (lf 9298239971626505338924) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 141297311449110) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140411) (lf 127554758180906) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1270064576834273307) (lf 6641539521041959993372) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094009373) (lf 9371927874227233570870) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 1044943976006484038) (lf 8389369947) (lf 8389369947)) (node (lf 3211535) (lf 7748524301755060109326) (lf 3211535) (lf 3211535))) (node (node (lf 1026915284316102788) (lf 6420241643651337650206) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 116561924391044) (lf 9372081009808703979598) (lf 116561924391044) (lf 116561924391044)) (node (lf 15906676901) (lf 7453124191697502322696) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 9224065673668950442006) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11476885643) (lf 5756068777307456864272) (lf 7305676355290286866468) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 9297996775047603634216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 999913480378728646) (lf 725162012908371982) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1153054011597390000) (lf 127553281785876) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 954848893111279748) (lf 8855139800492854706200) (lf 8707773038774536716358) (lf 954848893111279748)) (node (lf 101717107859607) (lf 7896107279136445759534) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1125988427864424474) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 13556940874) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025429) (lf 6420241642551826022428) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309039) (lf 8043744288718243676218) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 1126010968322555978) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 1044913186661007374) (lf 3408153) (lf 3408153))) (node (node (lf 819750800968704134) (lf 7896017198347805163550) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211393151111) (lf 9372063014101892137072) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789404841) (lf 6051225685288554807304) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490121) (lf 9224137731262988501014) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1220741) (lf 3375457) (lf 7305649328194964455450) (lf 1220741)) (node (lf 128104447402121) (lf 7600977379558972555294) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564270217) (lf 1157536164036034568) (lf 14564270217) (lf 14564270217)) (node (lf 16846250155) (lf 765686710825992200) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 7379409277394614468624) (lf 8560235096289913225252) (lf 113810124955787)) (node (lf 855780697969082510) (lf 9298140890235679752232) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027432137) (lf 141296774578190) (lf 14027432137) (lf 14027432137)) (node (lf 17114652855) (lf 111061009776666) (lf 17114652855) (lf 17114652855))) (node (node (lf 963857191877664902) (lf 7600842268271616311320) (lf 1062960570519355466) (lf 963857191877664902)) (node (lf 12416622745) (lf 9298140893534214635566) (lf 12416622745) (lf 12416622745)) (node (lf 51133398212635) (lf 1157536166049300518) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056893) (lf 9224038647673139658766) (lf 1056893) (lf 1056893))) (node (node (lf 7010483411371519295630) (lf 8043618171436002656284) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788214909369626001440) (lf 9371909869724328706120) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 129753177555052) (lf 761945) (lf 761945)) (node (lf 3162407) (lf 738671710131486740) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209157) (lf 3342703) (lf 765696606833295386) (lf 40133852209157)) (node (lf 163831125213227) (lf 9372026940224896368670) (lf 163831125213227) (lf 163831125213227)) (node (lf 1053962173398221003) (lf 10805739540) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132507057823917) (lf 9224317867551502254088) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090458612408334) (lf 7600842263873569800208) (lf 945847188595556390) (lf 10035389090458612408334)) (node (lf 16174686381) (lf 8043618180232095678508) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632852) (lf 765700457405693974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058409375531192) (lf 93469628776486) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6789122479188201341064) (lf 9298113859841822457880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16845889723) (lf 9372026952319524274228) (lf 16845889723) (lf 16845889723)) (node (lf 122610245066907) (lf 1044928582843695146) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 9224110705267177717774) (lf 3326211) (lf 3326211))) (node (node (lf 1315079681447624741) (lf 9298239962830412316700) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 9372081008709192351820) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 108860778528776) (lf 1777825) (lf 1777825)) (node (lf 3326251) (lf 8560235087493820203028) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 9224416956638909235226) (lf 110511187435657)) (node (lf 33538124898341) (lf 9297942731852075089960) (lf 33538124898341) (lf 33538124898341)) (node (lf 43435743043599) (lf 14094180434) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438094895) (lf 129751902421006) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46731190509573) (lf 9150512881256066826256) (lf 945849388021465130) (lf 46731190509573)) (node (lf 12416622757) (lf 7600869301964008489006) (lf 12416622757) (lf 12416622757)) (node (lf 119311441748167) (lf 765700457674129434) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578660539) (lf 137450362978346) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120407060603019) (lf 7526983236581629083676) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107373) (lf 9372080996614564446262) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 141300532625478) (lf 8389369933) (lf 8389369933)) (node (lf 3408145) (lf 891790799330131982) (lf 3408145) (lf 3408145))) (node (node (lf 30239724216359) (lf 8043555122140730982430) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 9298140915524447191126) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 5534689829625983565832) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 7453223278585886048278) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1171471) (lf 6420151563962208682000) (lf 8707628904894762926116) (lf 1171471)) (node (lf 1062952877965025444) (lf 8043681228427855724584) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 999913480378695822) (lf 747686058359308302) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 958547) (lf 137448886583316) (lf 958547) (lf 958547))) (node (node (lf 30238650343447) (lf 6641539518842936737816) (lf 8707809067571555745862) (lf 30238650343447)) (node (lf 1564855) (lf 9371864819434403758126) (lf 1564855) (lf 1564855)) (node (lf 8120901717) (lf 1157518573728776228) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 14093762642) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478164998020239958036) (lf 9297933718055750565916) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8523341871) (lf 8855419042361449857082) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 1157554860700041298) (lf 6376087583) (lf 6376087583)) (node (lf 3522841) (lf 1125977980356427790) (lf 3522841) (lf 3522841))) (node (node (lf 1035927981531652230) (lf 7379517371482252951582) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575462789254) (lf 141302814277665) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835899561) (lf 8559982879317617229832) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244363) (lf 891795196973989910) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 1138821) (lf 3457357) (lf 909809595483504662) (lf 1138821)) (node (lf 57727112241189) (lf 7600896314765679738910) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 1157503178686709768) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 6125057697579801018376) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1215997190170869775) (lf 8043465042451602014224) (lf 7748524313849688014884) (lf 1215997190170869775)) (node (lf 34637770743823) (lf 8043708250025619996712) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465169) (lf 1157533965415399438) (lf 5436465169) (lf 5436465169)) (node (lf 8389566517) (lf 111060741341206) (lf 8389566517) (lf 8389566517))) (node (node (lf 1252047977422454807) (lf 7600770210677578252312) (lf 1062958371093446726) (lf 1252047977422454807)) (node (lf 3825655833) (lf 9150512897748741242926) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 1157552658589745188) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606779068) (lf 15570206824) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 17044242358287) (lf 9297942725255005323292) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 9298239979323086733370) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 1157562557281550418) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 6125012668180596998164) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 738675009069023258) (lf 13355786375)) (node (lf 128104447385737) (lf 9150512888952648220702) (lf 128104447385737) (lf 128104447385737)) (node (lf 1486237360290627659) (lf 1044923633363648520) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930605) (lf 8707754990291166740488) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6420178585566483398790) (lf 9297870661063897497616) (lf 1044925281288912932) (lf 6420178585566483398790)) (node (lf 3288702993) (lf 9298275998224501112872) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 765700457271476244) (lf 16174948497) (lf 16174948497)) (node (lf 139654621479094) (lf 10335715354) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 13745439023113) (lf 9371765728147973521432) (lf 1126015363751723090) (lf 13745439023113)) (node (lf 1531963) (lf 9298276001523035996206) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 1157554857747251238) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105593) (lf 8707556835206096961550) (lf 2105593) (lf 2105593))) (node (node (lf 1318945) (lf 8043681221830785957916) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 9372062992111659581512) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 17247928430) (lf 1827037) (lf 1827037)) (node (lf 3326247) (lf 7748398204264028389396) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 891797395997245466) (lf 40134926082057)) (node (lf 129205167038635) (lf 8855211866882985787432) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 17248239642) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1125974681821495304) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 936836693155233928) (lf 7379517363785671557136) (lf 891806192492920874) (lf 936836693155233928)) (node (lf 12483739828) (lf 9371864818334892130348) (lf 12483739828) (lf 12483739828)) (node (lf 14295916693) (lf 945838393777602582) (lf 14295916693) (lf 14295916693)) (node (lf 8389615707) (lf 129753513033766) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 9298122867041077215256) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 9150485880549023481910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407790235) (lf 93469293838378) (lf 138003407790235) (lf 138003407790235)) (node (lf 3514795) (lf 7305676343195658960910) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552453) (lf 6715371534432717832222) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295834757) (lf 8855419053356566134862) (lf 14295834757) (lf 14295834757)) (node (lf 1925349) (lf 9127706632) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 9224434967738883866644) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7379454313395251101828) (lf 3506557) (lf 1125984577426145306) (lf 7379454313395251101828)) (node (lf 11068532865974057410596) (lf 9150404808059149271080) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912858300615) (lf 1319022) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991998988336) (lf 84672327663636) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 99516071190661) (lf 5829873772398985314328) (lf 1062942977930657834) (lf 99516071190661)) (node (lf 846777897163456660) (lf 7600896323561772761134) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122609976631447) (lf 1157536165243994138) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372081034554964132026) (lf 13288456262) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120409073868939) (lf 8855148809891132719132) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091061) (lf 8855355991966666555450) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 1157540566511796298) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 9224281842053018107918) (lf 3178773) (lf 3178773))) (node (node (lf 161631833538599) (lf 7895990176750040891422) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167328839) (lf 9372081014206750490710) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642313) (lf 5682272789415183171592) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260743) (lf 9224110709665224228886) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1409359877) (lf 3277139) (lf 945838392502534166) (lf 1409359877)) (node (lf 89464347826477860678565896) (lf 8855274911780210950174) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15638012103) (lf 1157515273314795528) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 7748371176069194350600) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96216999387275) (lf 5829873768000938803216) (lf 891802893958037540) (lf 96216999387275)) (node (lf 61027123585039) (lf 9371873823335123632168) (lf 61027123585039) (lf 61027123585039)) (node (lf 7583965257) (lf 1157540562485264398) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 10067230742) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171548823) (lf 9297870665461944008728) (lf 8560235117180634153034) (lf 118208171548823)) (node (lf 8120639529) (lf 9298113871936450363438) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 1125990077601628196) (lf 14564368585) (lf 14564368585)) (node (lf 69827243663423) (lf 137454792163436) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 52228882915343) (lf 8043600157037493141532) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 8855365006862502707272) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 141302814326888) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 8707556838504631844884) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 747682208323780634) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 9371900839435329765406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 181425459019851) (lf 141296371875848) (lf 181425459019851) (lf 181425459019851)) (node (lf 1639378441399271468) (lf 8560199052099731406856) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7600842271574581174406) (lf 6715371526736136437776) (lf 7453250308979743342630) (lf 7600842271574581174406)) (node (lf 7583703057) (lf 7527055302971760164908) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157846528083) (lf 945844442366623764) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528306077753) (lf 108862657576996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48929945346057) (lf 9371864807339775852568) (lf 129750157607020) (lf 48929945346057)) (node (lf 11585104751533025091626) (lf 8043618184630142189620) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 104576584825608357357961242) (lf 1157562554328760358) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 6125057700878335901710) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 9371873816738053865500) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 9371873843126332932172) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 78074452492296) (lf 1826977) (lf 1826977)) (node (lf 3506473) (lf 891794097865015316) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110510650499207) (lf 3424633) (lf 8707809043382299934746) (lf 110510650499207)) (node (lf 129205167022219) (lf 6862972514117985091624) (lf 129205167022219) (lf 129205167022219)) (node (lf 14027432139) (lf 17248337958) (lf 14027432139) (lf 14027432139)) (node (lf 8855504637150434525356) (lf 90169483231246) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 8043618164838932889616) (lf 8707773023381373927466) (lf 1220629)) (node (lf 1482805) (lf 8855419034664868462636) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 88520753266710) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 108863060230186) (lf 8523833403) (lf 8523833403))) (node (node (lf 50031738740763) (lf 6198817663272125448220) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107771) (lf 8043744286519220420662) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 1157536168196784198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 765690009360875534) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 8043537107742221467678) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609349) (lf 9298239990318203011150) (lf 15369609349) (lf 15369609349)) (node (lf 1908965) (lf 6051171642093026263048) (lf 1908965) (lf 1908965)) (node (lf 3473723) (lf 8707556839604143472662) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10403045515) (lf 3473791) (lf 7748380198661611896868) (lf 10403045515)) (node (lf 130304007577765) (lf 8043618178033072422952) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 16778535034) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057660081) (lf 108861583835156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136348821) (lf 6862891440528599253016) (lf 1125993373519216682) (lf 117110136348821)) (node (lf 1396149973036613654) (lf 9297996778346138517550) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14967038151) (lf 1157554856941944858) (lf 14967038151) (lf 14967038151)) (node (lf 68727732084845) (lf 127556905664586) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 981886983818403978) (lf 6862945485923151052828) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228341807) (lf 9298086856935755857978) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 111061479833674) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 945833994858676238) (lf 3293463) (lf 3293463))) (node (node (lf 127005875314855) (lf 9371729702649489375262) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 9298276025712291807322) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551554600) (lf 8559964864919107715080) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408201) (lf 8560054944608236683286) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 11074084997) (lf 3424599) (lf 1125982378402889750) (lf 11074084997)) (node (lf 128104447402149) (lf 7600959365160463040542) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638077641) (lf 891801246032773128) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 7453250292487068925960) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124972175) (lf 8043483056850111528976) (lf 909817292064899108) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 9298122875837170237480) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448521) (lf 1157554856136638478) (lf 14027448521) (lf 14027448521)) (node (lf 16711999671) (lf 91269800181786) (lf 16711999671) (lf 16711999671))) (node (node (lf 118209782210711) (lf 7895963151853741735960) (lf 1044946172009840714) (lf 118209782210711)) (node (lf 12416639129) (lf 9371909855430677545006) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 891803996489564198) (lf 14564270233) (lf 14564270233)) (node (lf 1153061709118423230) (lf 6051198666989325418510) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 86441664369572614550798350) (lf 7600896313666168111132) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499769) (lf 8043744296414825070664) (lf 499769) (lf 499769)) (node (lf 778333) (lf 1157562558757945448) (lf 778333) (lf 778333)) (node (lf 3195173) (lf 6125057704176870785044) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3244399) (lf 8560054946807259938842) (lf 1122313)) (node (lf 32438747504683) (lf 9298140884738121613342) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221707) (lf 1157562552315494408) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127639725) (lf 8707809033486695284744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898505) (lf 6862963493724590800912) (lf 8707773021182350671910) (lf 44531361898505)) (node (lf 16174686383) (lf 9297942734051098345516) (lf 16174686383) (lf 16174686383)) (node (lf 14631469267) (lf 88520619098132) (lf 14631469267) (lf 14631469267)) (node (lf 113643749955257345633878072) (lf 11006754852) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107194376) (lf 7896161310237346398232) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845873339) (lf 8855419039062914973748) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139035) (lf 1157536166317735978) (lf 138003542139035) (lf 138003542139035)) (node (lf 3285391) (lf 7748371179367729233934) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 9150566931048665137180) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 9298239989218691383372) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 90169080578056) (lf 1810593) (lf 1810593)) (node (lf 3244331) (lf 909808495971876884) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92919001325701) (lf 3539321) (lf 8707908122574102265882) (lf 92919001325701)) (node (lf 1053944578930204810) (lf 8043564134837543878696) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1062970472298815690) (lf 17248600134) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826572574799) (lf 111060204470286) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46730922074117) (lf 7896134284241535614992) (lf 8560235099588448108586) (lf 46730922074117)) (node (lf 11363716799950966136868) (lf 9372026947921477763116) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 52232641372183) (lf 1157562553255018518) (lf 52232641372183) (lf 52232641372183)) (node (lf 139105067032763) (lf 129753781469226) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1270064576834289691) (lf 6715326497336932417564) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107757) (lf 9150666024534118629430) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 1157552660871446598) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 8560181040999756775438) (lf 3244303) (lf 3244303))) (node (node (lf 1026919682362613892) (lf 6715389548831227346974) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125358017413252) (lf 9372026969911710318676) (lf 125358017413252) (lf 125358017413252)) (node (lf 1876133) (lf 7748272096877392019464) (lf 1876133) (lf 1876133)) (node (lf 3440961) (lf 6125057705276382412822) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624369291) (lf 5829855753602429288464) (lf 7453250307880231714852) (lf 13624369291)) (node (lf 1062946280693907620) (lf 9371783751342576058408) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8191291231262545068174) (lf 1157507577135939598) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011328954544) (lf 129752305074196) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 954862087250813060) (lf 9150287705672744402968) (lf 909835983762571334) (lf 954862087250813060)) (node (lf 12416639143) (lf 8855337970971087274030) (lf 12416639143) (lf 12416639143)) (node (lf 5973401673) (lf 1157562553523453978) (lf 5973401673) (lf 5973401673)) (node (lf 68727329235005) (lf 137452510462026) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569877) (lf 6862963500321660567580) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228309023) (lf 8855401027962940342330) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 1157562556744679498) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 1062927584767868942) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981531660455) (lf 8043591150937750011934) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1035945575865450695) (lf 9372081028500401651824) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 128108608430249) (lf 6272586614173472079880) (lf 128108608430249) (lf 128108608430249)) (node (lf 3539273) (lf 7748524306153106620438) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1351813) (lf 3408225) (lf 7453223280784909303834) (lf 1351813)) (node (lf 97318121808009) (lf 8043699237328807100446) (lf 97318121808009) (lf 97318121808009)) (node (lf 15638012041) (lf 945830694041690120) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 765686711228645384) (lf 15772246187) (lf 15772246187))) (node (node (lf 113811198697611) (lf 7600770206279531741200) (lf 8707809048879858073636) (lf 113811198697611)) (node (lf 855780697969049742) (lf 9371927866530652176424) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 1125988427059118094) (lf 16174948557) (lf 16174948557)) (node (lf 17114521783) (lf 115459056353306) (lf 17114521783) (lf 17114521783))) (node (node (lf 963870386419859607) (lf 8043564126041450856472) (lf 111058459934794) (lf 963870386419859607)) (node (lf 16711622837) (lf 9371927869829187059758) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905947) (lf 945847192018108454) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056889) (lf 6051207674188580175886) (lf 1056889) (lf 1056889))) (node (node (lf 8191075032088930599054) (lf 8855274910680699322396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564861) (lf 8855419050058031251528) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 141303082811500) (lf 761937) (lf 761937)) (node (lf 3211559) (lf 6272640663966070390804) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134925950981) (lf 3408241) (lf 9224137733462011756570) (lf 40134925950981)) (node (lf 163831125229611) (lf 9372062969021915398174) (lf 163831125229611) (lf 163831125229611)) (node (lf 981897982156300426) (lf 17248190484) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139104396091597) (lf 1044909887723470856) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82209907429036952849072136) (lf 7895990169053459496976) (lf 7453376411968333201450) (lf 82209907429036952849072136)) (node (lf 11879653521) (lf 8855274919476792344620) (lf 11879653521) (lf 11879653521)) (node (lf 12544308438262711230484) (lf 1157518572789252118) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2056315) (lf 108862791794726) (lf 2056315) (lf 2056315))) (node (node (lf 7969714099905612644488) (lf 9371900836136794882072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550758555) (lf 9372080995515052818484) (lf 12550758555) (lf 12550758555)) (node (lf 138003676356763) (lf 1157552658992398378) (lf 138003676356763) (lf 138003676356763)) (node (lf 3350935) (lf 7305658328797149446158) (lf 3350935) (lf 3350935))) (node (node (lf 1315075283132653572) (lf 9372026939125384740892) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 14295867593) (lf 8043744299713359953998) (lf 14295867593) (lf 14295867593)) (node (lf 2105553) (lf 111059801817096) (lf 2105553) (lf 2105553)) (node (lf 3391789) (lf 8707809040083765051412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 1062934181837635610) (lf 110512261177481)) (node (lf 59926403964965) (lf 9371729708147047514152) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232104534031) (lf 17248698450) (lf 52232104534031) (lf 52232104534031)) (node (lf 1648379043718479918) (lf 9530359822) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 10182981059645284720644) (lf 9371873810140984098832) (lf 9224317886243199926314) (lf 10182981059645284720644)) (node (lf 12416622741) (lf 8043591159733843034158) (lf 12416622741) (lf 12416622741)) (node (lf 14564384979) (lf 1157518573057687578) (lf 14564384979) (lf 14564384979)) (node (lf 138004481663163) (lf 111063962566726) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 120409073885339) (lf 7600770212876601507868) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 8043681238323460374586) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 141300532674630) (lf 6241755165) (lf 6241755165)) (node (lf 3440913) (lf 9224263827654508593166) (lf 3440913) (lf 3440913))) (node (node (lf 1324087980348211239) (lf 6715398556030482104350) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 47834058006599) (lf 9371927891819419615318) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892551) (lf 6272559592575707807752) (lf 1892551) (lf 1892551)) (node (lf 3547567) (lf 7748371183765775745046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 25840603766799) (lf 6715299469142098378768) (lf 765702103988781092) (lf 25840603766799)) (node (lf 1433647) (lf 9298059825442386935848) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 1157516373229092878) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1007699) (lf 84672461881366) (lf 1007699) (lf 1007699))) (node (node (lf 47830836387863) (lf 6715326495137909162008) (lf 945864780781600838) (lf 47830836387863)) (node (lf 12282290327) (lf 7822347324439237607470) (lf 12282290327) (lf 12282290327)) (node (lf 5973385241) (lf 891802896977936420) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 14093811794) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990879889489084564) (lf 6862972507520915324956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8523341855) (lf 9150566947541339553850) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 115459526344786) (lf 8523604055) (lf 8523604055)) (node (lf 3195163) (lf 5682272796012252938260) (lf 3195163) (lf 3195163))) (node (node (lf 1384489) (lf 8043600158137004769310) (lf 1384489) (lf 1384489)) (node (lf 1035945575865442438) (lf 137449759055994) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108474212521) (lf 8707556831907562078216) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260747) (lf 891795197376643094) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 1138823) (lf 3490125) (lf 9224281846451064619030) (lf 1138823)) (node (lf 57727112241161) (lf 7822257243650597011486) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098593320968) (lf 1157506477221642248) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9150666052579048063176) (lf 6272631650169745866760) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1216014783430656015) (lf 8855121781696298680336) (lf 8560181053094384680996) (lf 1216014783430656015)) (node (lf 61027123585067) (lf 8855364989270316662824) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436448841) (lf 909815644944941070) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 115458787917846) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047979033067543) (lf 7895918115857467949080) (lf 9224434995226674561094) (lf 1252047979033067543)) (node (lf 8120639543) (lf 9298086850338686091310) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 141298250924068) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513899808129212) (lf 137454523727976) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 34636696870935) (lf 9371729701549977747484) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292335) (lf 9372026955618059157562) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 1062977066213671016) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 6272586620770541846548) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 9224110711864247484442) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 9298086841542593069086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486237360290627659) (lf 1157552656710696968) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129722466349) (lf 891787500392595464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7600770206283894702214) (lf 9371657637358869921808) (lf 1125990074984284196) (lf 7600770206283894702214)) (node (lf 7583703085) (lf 9372062974519473537064) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 891801246838079508) (lf 1728595) (lf 1728595)) (node (lf 136354878636214) (lf 137449289236506) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 31337759301653) (lf 8043618169236979400728) (lf 1062977063193772136) (lf 31337759301653)) (node (lf 34638576050203) (lf 9372062977818008420398) (lf 34638576050203) (lf 34638576050203)) (node (lf 67626072694811) (lf 91270270533670) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 693632415322816526) (lf 2105585) (lf 2105585))) (node (node (lf 270367) (lf 8043699236229295472668) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 9372081006510169096264) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 137449758998638) (lf 1827033) (lf 1827033)) (node (lf 3408169) (lf 765693307895758868) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9740205152083657170948) (lf 3539313) (lf 891797396399898650) (lf 9740205152083657170948)) (node (lf 129204227498123) (lf 9150359772062875484200) (lf 129204227498123) (lf 129204227498123)) (node (lf 1495245659191222346) (lf 11007172644) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 139104127393965) (lf 1125974681821544456) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 936845490254913678) (lf 7527091316375616405520) (lf 9224263843047671382058) (lf 936845490254913678)) (node (lf 1491124) (lf 8855364991469339918380) (lf 1491124) (lf 1491124)) (node (lf 14564368533) (lf 1044923634303172630) (lf 14564368533) (lf 14564368533)) (node (lf 8389615675) (lf 11140972582) (lf 8389615675) (lf 8389615675))) (node (node (lf 32437673631771) (lf 9371909843336049639448) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 9371846809433940754486) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 141298653626410) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 7453250295785603809294) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 6862945487022662680606) (lf 99517145063557) (lf 99517145063557)) (node (lf 15369576581) (lf 9298140911126400680014) (lf 15369576581) (lf 15369576581)) (node (lf 1925351) (lf 9127755784) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 81371645984788) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7379454317793297612932) (lf 3539325) (lf 1125984577426194458) (lf 7379454317793297612932)) (node (lf 97318390292645) (lf 9371765736944066543656) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300559) (lf 2105454) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991730552880) (lf 90169885884436) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117108257235077) (lf 6198808653873847435288) (lf 9224434979833511772202) (lf 117108257235077)) (node (lf 1499191) (lf 8043618181331607306286) (lf 1499191) (lf 1499191)) (node (lf 14430134471) (lf 945844442769276954) (lf 14430134471) (lf 14430134471)) (node (lf 1135045110511911098) (lf 13288505414) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 837756402579759242) (lf 9150296715071022415900) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091053) (lf 8043708259921224646714) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 1044946175029739594) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 8560235084195285319694) (lf 3277077) (lf 3277077))) (node (node (lf 100617059377319) (lf 8043564129339985739806) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 9150666044325327929434) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 6051207670890045292552) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 7305676347593705472022) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 2483101701) (lf 3391829) (lf 1044917584304865302) (lf 2483101701)) (node (lf 97318121824421) (lf 9150422816960100646942) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512009) (lf 747686057956655112) (lf 13490512009) (lf 13490512009)) (node (lf 9150666052579047833768) (lf 738665113061720072) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113809185431691) (lf 6715317483540607893520) (lf 9224263839749136498724) (lf 113809185431691)) (node (lf 97318524510375) (lf 8855392010868080934952) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436416017) (lf 1044923633766301710) (lf 5436416017) (lf 5436416017)) (node (lf 17114800359) (lf 10067279894) (lf 17114800359) (lf 17114800359))) (node (node (lf 118207768879239) (lf 9371657641756916432920) (lf 8707809069770579001418) (lf 118207768879239)) (node (lf 8120639513) (lf 8043744282121173909550) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 1157562554194542628) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893577273406) (lf 950382) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 52231030431771) (lf 9371765730346996776988) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 9150512912042392404040) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 127554154299496) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 693635713857699860) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 9224119719063502241818) (lf 13355901063)) (node (lf 8560118009301034123400) (lf 8043744273325080887326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410416455883) (lf 88519813791752) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057873101) (lf 909801898902110216) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7600842271574514024582) (lf 7600815242275805528080) (lf 7748398214159633039398) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 7600842279266732589100) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 1157552657516003348) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710125199416) (lf 111061680865316) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 84626873552489231146975240) (lf 7896134288639582126104) (lf 137447141703790) (lf 84626873552489231146975240)) (node (lf 11585104751533025091610) (lf 9371864822732938641460) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733439179) (lf 891806195512819754) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227907) (lf 6272631653468280750094) (lf 3227907) (lf 3227907))) (node (node (lf 1319071) (lf 8043735265026314502172) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 9371900864724097204300) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 81372987424776) (lf 1810649) (lf 1810649)) (node (lf 3522857) (lf 9224263830953043476500) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 945840591525789722) (lf 110511187370119)) (node (lf 837765199746654346) (lf 7379481348182792060968) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832738507) (lf 11409825834) (lf 14832738507) (lf 14832738507)) (node (lf 9298240007368015970476) (lf 91268994875406) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 15944596496389) (lf 7600959357463881646096) (lf 909820590599782442) (lf 15944596496389)) (node (lf 33538661720085) (lf 9298140892434703007788) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 141297311399958) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827243499579) (lf 111062083518506) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1270046982769180699) (lf 6346391615862070296604) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094074909) (lf 8855419040162426601526) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 945864784204152902) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 765690009763528718) (lf 3293449) (lf 3293449))) (node (node (lf 810742502202318980) (lf 8855193846986918133790) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15369674885) (lf 9372026966613175435342) (lf 15369674885) (lf 15369674885)) (node (lf 15638241445) (lf 6272532570977943535624) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 693636813369327638) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476787339) (lf 3506559) (lf 747687705881919524) (lf 11476787339)) (node (lf 130304812884133) (lf 8855274917277769089064) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439694991) (lf 17249026170) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011597586640) (lf 111060607123476) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 117110136283269) (lf 7895909108658213191704) (lf 7748542346939895201862) (lf 117110136283269)) (node (lf 12416639143) (lf 9371783754641110941742) (lf 12416639143) (lf 12416639143)) (node (lf 122609976533143) (lf 141297579835418) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727732084797) (lf 129755928952906) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 981886983952621706) (lf 8043537106642709839900) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341791) (lf 9371873833230728282170) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 141300801060938) (lf 16980353229) (lf 16980353229)) (node (lf 3326231) (lf 9224317870850037137422) (lf 3326231) (lf 3326231))) (node (node (lf 127004935774343) (lf 6862999530218191224862) (lf 127004935774343) (lf 127004935774343)) (node (lf 118210990497927) (lf 9372063002007264231514) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361843598065704) (lf 675614718278418440) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424585) (lf 765694407407386646) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1122437) (lf 3359067) (lf 6125057707475405668378) (lf 1122437)) (node (lf 128104984289447) (lf 7896107270340352737310) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027399305) (lf 1157533965012746248) (lf 14027399305) (lf 14027399305)) (node (lf 15906726059) (lf 7748398197666958622728) (lf 15906726059) (lf 15906726059))) (node (node (lf 113811198713999) (lf 6641539514444890226704) (lf 909817292467552292) (lf 113811198713999)) (node (lf 855780697969082534) (lf 8855419032465845207080) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16174948559) (lf 88520216395790) (lf 16174948559) (lf 16174948559)) (node (lf 16711868599) (lf 93468823470106) (lf 16711868599) (lf 16711868599))) (node (node (lf 118209782145159) (lf 8855193843688383250456) (lf 9224416983027188301898) (lf 118209782145159)) (node (lf 16711622839) (lf 8855419035764380090414) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 1157533967026012198) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 7305577264003856629774) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550765582) (lf 7822257242551085383708) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499761) (lf 8855401035659521736776) (lf 499761) (lf 499761)) (node (lf 778329) (lf 129753177505900) (lf 778329) (lf 778329)) (node (lf 3227941) (lf 6272631656766815633428) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 8707628899397204787226) (lf 13745036271621)) (node (lf 1342104577880981547) (lf 9371927861033094037534) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 129207314800843) (lf 10805690382) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 945830695921139720) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44533509398537) (lf 6715398548333900709904) (lf 909818391576526886) (lf 44533509398537)) (node (lf 11879686313) (lf 9371729710346070769708) (lf 11879686313) (lf 11879686313)) (node (lf 14631485651) (lf 141297177231380) (lf 14631485651) (lf 14631485651)) (node (lf 16712016089) (lf 11006804004) (lf 16712016089) (lf 16712016089))) (node (node (lf 84122774184073) (lf 8855392002071987912728) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325099) (lf 9371927873127721943092) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066955) (lf 945849391041364010) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 738668411596603406) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 9298140883638609985564) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 9372026965513663807564) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 91268592222216) (lf 1777873) (lf 1777873)) (node (lf 3260715) (lf 909808496374530068) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 1044919783328120858) (lf 110512261111941)) (node (lf 1053944579064422538) (lf 8855220874082240544808) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695823) (lf 13557309514) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 115458251046926) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 8043708236831480463376) (lf 8707809052178392956970) (lf 46732801155093)) (node (lf 11363716799950966136852) (lf 9372062976718496792620) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12617996333166656897046) (lf 747686059164614682) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140204578791643) (lf 11409408042) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 87421711769739) (lf 6862900449926877265948) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107741) (lf 9372026953419035902006) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1157554859894734918) (lf 8389369941) (lf 8389369941)) (node (lf 3293455) (lf 8707754993589701623822) (lf 3293455) (lf 3293455))) (node (node (lf 1026919682631049348) (lf 6862963501421172195358) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125358554284164) (lf 9372081013107238862932) (lf 125358554284164) (lf 125358554284164)) (node (lf 1908967) (lf 8559928836122088685576) (lf 1908967) (lf 1908967)) (node (lf 3473729) (lf 6272631657866327261206) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624500363) (lf 6198790635077291409424) (lf 7748398213060121411620) (lf 13624500363)) (node (lf 1062952877965025450) (lf 7600959370658021179432) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 936862535504150670) (lf 725164211931660302) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9445818463007429755056) (lf 9933013012) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 954862087519248516) (lf 6198817661073102192664) (lf 909835984165224518) (lf 954862087519248516)) (node (lf 12819292327) (lf 9150485876150976970798) (lf 12819292327) (lf 12819292327)) (node (lf 8120901719) (lf 747687708901818404) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 127557442535506) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 8043555121041219354652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 9298122885732774887482) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 1044950573076250706) (lf 6376087631) (lf 6376087631)) (node (lf 3473689) (lf 78073111101454) (lf 3473689) (lf 3473689))) (node (node (lf 1035923583082487942) (lf 9371756724247253647390) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 963883583378350214) (lf 9372081032898448162936) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 132506789388489) (lf 7305604282303086018568) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162443) (lf 8560181045397803286550) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 9597689991) (lf 3440993) (lf 7748371185964799000602) (lf 9597689991)) (node (lf 128104984289445) (lf 7896134291938117009438) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769480) (lf 945844441561317384) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1126029664986939562) (lf 9224137723566407106568) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 113810124955783) (lf 7895918111459421437968) (lf 945846089083928612) (lf 113810124955783)) (node (lf 855780147877691534) (lf 9150666016837537234984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432081) (lf 1157562552718147598) (lf 14027432081) (lf 14027432081)) (node (lf 15503909047) (lf 127553684439066) (lf 15503909047) (lf 15503909047))) (node (node (lf 963870386017198214) (lf 8855220865286147522584) (lf 8707908153360427843666) (lf 963870386017198214)) (node (lf 12416524441) (lf 9150666020136072118318) (lf 12416524441) (lf 12416524441)) (node (lf 52232909840411) (lf 1157540564095877158) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056881) (lf 8707538820807587446798) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843104918) (lf 9150422815860589019164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564857) (lf 9150566955237920948296) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 1126029660020228204) (lf 1056857) (lf 1056857)) (node (lf 3227943) (lf 747678909386244116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 7748524308352129875994) (lf 22541666230281)) (node (lf 102816082665643) (lf 9372080983420424912926) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053955576194228362) (lf 10805755926) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104396091565) (lf 9224416946743304585224) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389090458612408328) (lf 8043564121643404345360) (lf 7748524317148222898218) (lf 10035389090458612408328)) (node (lf 16174686377) (lf 9297996777246626889772) (lf 16174686377) (lf 16174686377)) (node (lf 14564368595) (lf 1157533965952270358) (lf 14564368595) (lf 14564368595)) (node (lf 8523849851) (lf 111061815083046) (lf 8523849851) (lf 8523849851))) (node (node (lf 7969822190145161576596) (lf 8043744270026546003992) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16845856939) (lf 8043618185729653817398) (lf 16845856939) (lf 16845856939)) (node (lf 138003407855819) (lf 1157554858015686698) (lf 138003407855819) (lf 138003407855819)) (node (lf 3416479) (lf 7453232281387094294542) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681179164676) (lf 9372080982320913285148) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 15369609417) (lf 8855401038958056620110) (lf 15369609417) (lf 15369609417)) (node (lf 1712289) (lf 115457848393736) (lf 1712289) (lf 1712289)) (node (lf 3506477) (lf 945837292990906388) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 1062934182240288794) (lf 110512261243017)) (node (lf 11068316686594672508964) (lf 7379517376979811090472) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 61028197556239) (lf 15570575464) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740299874350) (lf 9530408974) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10182981059645553156100) (lf 9372026932528314974224) (lf 1044928579421143082) (lf 10182981059645553156100)) (node (lf 12685058213) (lf 7379517380278345973806) (lf 12685058213) (lf 12685058213)) (node (lf 14564384967) (lf 891801247240732698) (lf 14564384967) (lf 14564384967)) (node (lf 1144052860663447770) (lf 115462009143366) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 102815008776331) (lf 7822131141761518780444) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 8855337977568157040698) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 1126008769299300422) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 7748542316153569624078) (lf 3457297) (lf 3457297))) (node (node (lf 1324087980348211239) (lf 6862972508620426952734) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 9150666042126304673878) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892519) (lf 7453151213295266594824) (lf 1892519) (lf 1892519)) (node (lf 3162439) (lf 8560027923010472411158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 43432789811215) (lf 7600743184681767469072) (lf 765702104391434276) (lf 43432789811215)) (node (lf 61026184060971) (lf 9371846801737359360040) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436465229) (lf 765700456868823054) (lf 5436465229) (lf 5436465229)) (node (lf 8389599349) (lf 91269531746326) (lf 8389599349) (lf 8389599349))) (node (node (lf 47832447000599) (lf 6862900447727854010392) (lf 8707908146763358076998) (lf 47832447000599)) (node (lf 1499303) (lf 7896134300734210031662) (lf 1499303) (lf 1499303)) (node (lf 8120901705) (lf 1157533966891794468) (lf 8120901705) (lf 8120901705)) (node (lf 139105067180253) (lf 137453047332946) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990895282853224602) (lf 7600842270470639566876) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325111) (lf 9298140900131284402234) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 141301337931858) (lf 6376054815) (lf 6376054815)) (node (lf 3244315) (lf 6124994653782087483412) (lf 3244315) (lf 3244315))) (node (node (lf 26940786663461) (lf 9150404802561591132190) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 10805641224) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 693629116787933192) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293515) (lf 7748542320551616135190) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p36637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x451c3fc51d986ae47628f4c0890f3e479e4248754a3cb187422151e387c21f8439687f90851476e30d91daa3c3139c25b51df8bba477601980088f9721ac3e551db867e095a223c423088d471e17391c6a3b31c6c2af839b02f61f4c8ebc85f0f0947561cd884110861f5a8e9c4c509691cd60aa87810e6a1ff421651d1881a0fd2418c8571061473e586842aa39b0a048e5d18923931ecc11c51c7864a0b2a8e2c5dd0d4d1e863d0876b906e1daa8e1c7270e461c845e9865717994706141828b190146fe39387230e422ca4591862315f546f60108b5494e30edc1d6801d04f529be2de83b9076e031a534c7270e4a29c453485e514dd2f7e5ef83e0a37720643f351b9a29e10b28dbd1af04791cbe3978000a36b0a0411e51b383c206fc8d8c7930f351ed639387250f691cf639e87baa35f1ee439cc0010e6f1ce439b51ad885a2c3411e51ab8e7a1e928d4c7a507ca469e39e87e8a34b06140aa80890efa468e42c8752a34313a40178120a33f00540e951558e4e1c94303860907fe07f41f081e117bf1f9c40c87a296ab005c0044add802e45423fdc7270e4a17a42f58b548f6b17a42f58bde8d0321243fd41538e461c8456e86df15ba1c8c390868102a61b8419f915510151cc63da81bd0e621e5a405c80b1afd4556192919f03b234e489a9154a33f0c9467d828322ab1c9439086a322aa08f28cec67b1b3933ee33d8d4682a716cc2d586810a922b740ec87230e420edc1d285c30dc20cfc14b81531afe34e41418d81231e35ec2eb8cfb1af1463e3938723231d054e56e87230e421b8419f8152a33707048ccc7930f61054e0a9880b8cf636920a9c3250b86146439287210cf6351c67885d70506450c3d987b50f6e1cb439887350f3a1cbc405878103ca0784000815305ce07f48c1800b0d4a075426682e3095a036c65b51938e4e1c8c8c951678002459c0e040ef81de00228cbc0210011465641b880ca32709ac3255191850608e28c7c4510c91463626686a0a3170a2c0f2468195ba1c8c390853f0dc20cfc340479390ae1e4a8c3c42b229f00043fd913f90921cba89ec04d01911a0663386810b860c9428c87270e4644f4324864b088a146419291870e621e7c3f1913f0a3211148a187b90e721ffc21582830b861c9439085dd0bae35348a781e105ce1a0c35282c7099a12bc0e583e307fe0f5a89fc325230e1cc43f181d90e4a1c8469a842b10021cf42ee8d3108b20f9426686a505ce0b0c89f51878f6a1fec8a1842b1a6944f60ec83a5076e0a5c39387250e4616f42d585dd0bae11cc89e8d351a7e34c46a38d3d08b2198c5e591738cfe2f3289ec28322861ee439c87ff22e644f46aa8d5719f635728b9cd6b1ae235a467dc66322e12c96585842c956b1c9c391917315691a0619285c918ce17343404b0d8f722c2e40c87fe8d0307641d283b7052e14648c385d519f60a0c34091828d0734041028d688d031c9439187210d062c9434086a1095e2c32341c7250e4219fc34186a1095e2c2a8b8c7270e4a1c8c8b851878ba217548c351898e5a1e740f0518783b20e941db82970e4e1c8c39083b3075a09cc1148c510506450c52b8a5b14ba29043dc86550c4a1ce46b587ff0859460e68582051b2145d639387250e422a9c54f865714b12b7639187210c26186430d8add0dc631642d985ab0a9214642e391751a7e36641419183085a1fe48c2c72d0f3a45de8bb82caa30711648bc8d56a2eb31642d985ab0a9214642e387250e4245d46a186a122f21334698918188b245fe216917d87ca45ee8b487f8a2eb31640ec83a5076e0a5c8ba8c66a2f31c9439084e70d4145d628c82cb050645d4396879d22ef0b9c0f251758f661fe411c842b22e71c9c39186270c522c8255acab50c462aca56ec61b0c32184c2e387250e421b7456e86a2a2e32c7c33f8b20a2df009c004516d837e45ae00091678f26215c3945151803e002289dc6070c1210741134add864a171c2e282e705862b7466e916722c12b76390872503b20e9435084cd05ce0edc14b913b22a2139c8aa823d1a8e34d469c852515b94556173914aa2a345548a887390f7208f289dc7210e4a1a84266916b0506366489d91550e721e8c3dc81e3047607f412c825d03a2341a89dc2830e4a369439086a109ce19ec89d516b899a351c8a884e70cf634e28a8cd430e4e1c948aa8d310e7245443d183e503c61f840fe872d0c121cac67d8001001607528b4c8590fc1459e677828319b9459642487b4a2c733bc6b785251afd45868a5823c95b71c943918adb160a1a24583515f8e5a1e740f2515d9792195c5e2515b860213ca8acc4e9096d2c6658c8d64a2af189c3148be895bb1c943918adc963319ec6b84add96322c6c3448adca2ab4554698914f1ab545563f387370b7a16cc1f183ff0002002c8a9c45507a9454622c8d35229f0a0c8a6d143229707948a4c7b3228f21643ce514588b20f928a1c283047944fe2e185c70bae44fa8a0c28303c944fe3dd87a5227e45040f281e319f60a0c6c682051a0d33ee69e820519f5450639387231a2633e411d825904ba192c692513f8f761e9439d913f1a2608ec00082590016075a89fc1e303fa00740ea513d88b210b289dc7250e4244d489cc2ff226f177c35151359afe0a0c68f5133891a0aac2f48666a2630edc1d981e70451) (ReplayFast.packedGroup 6 0xecc114822f097700548a842a780f60c140d587270e421c5c3ae87d5017a0e6c46f837301262c8a02bc7270e4a1c8c390871716b62d5c5ac898f168e123427f85e500ae2ae415386250cd220fc3a087ef2525015e46587210e4a2d643918b5b25461a2459584bb124a0c3c3938b57131e2d1c2f284ff091a015c1db83ad04f606dc0e1840714ce1fd4155820d25531d1c3d752a38e421c945ac84bb124a0c3c3938b57131e2d1c2f284ff091a1c5c35a88510e861fc4949c40711971c8425d8925131e2d1c01a8041253a232a25dcc6b252612ec02b87210e4a2d643918b5b076e0eb43448b2b01d229c490d82cb048609da949c4bb0e421c9c5ab872516b2263c5a385e500ae1c8c5ad85b907720ecc1d68ab90c4a36246ce8689165603a41728143250f173400b822503a5486e940800896a748346c84b4b8e7e200c2254b498cb236624c7c721131e2d24390872716ae1c8c5ad862300ae318a4c7c3bd0975213603a800889771c8c3908b5b0e4a4a1c5ac40e38e2e1aca02bc7210e4a015c2e186a280af4a24390872516b21c9c3918649243612ec39387232512192402b86210e421c945ac8b5b0e2e16cc2d59293019a038c343868916962cac07480ed08a224944c781ab0abe0d5c426873f0f0a21740bb86fb028a15245a98527254314a46b2484d8e421c945ac830f0e2e212c35940e380ae1884390872516b21c9c5ab872316b61c5c2de83b9076e038c4c7855f06ae4a8437e8399061a0c3c42e8a67124a1cfc41e8669091a12445a388cb00be032a071d293019a1c9c02b86210e421c945ac8b570e2e4a8c35a884b109a214c39f87410e8a217441f877901c624940d58135006a4a7446592a7855a124433440e38e461c845ad871701c603845a58b2b0aae4a961a886fca5470c3c184892501c22caa949c4bb0e4216cc1dc83ad25464a4c02b86210e421c945ac872716ae1c8c5ad87170b720ee41d9855f06ae1bf4950885d07320c34187873f14ce249441e81430cd2017c2468b46a5471c843928b590e462d6c2dc85b30d0e132c5a552a186ae157c35a86fd2537212c94bc85f10b912ee393872300ae1884390872516b22d5c5ad87170b660ee41d6929714ce0c3415584bb019a4a6c95086b51096213439f874110ba20fc334859d0dfa0d5c94952a18e4e1c8c94486490e421c945ac921b89f613fc90d8b4aa5371c8c390872516b219fc5ad44bb8e421c945ac929714ce0c34253872300ae2d6c38b84bb25354a7e0748142a53b16f41dc83b70195486e1de8b4689771a1c27d85570d6a12ec90d884aa5374a5c02b872116964a6c2628caea5371c9439385d70c114a668d881e2a52f1c843928b590e4e1c8c944864b00ae2d6c1d983ad252e2cac0e182e50b924a6434384c516954a662eb8d90a52f1c843928b590e462d6c94ac68918d5015e390872716ae1c945ac85e5168e179c53385e325120b2c16385d10e4e1c8c1db83b30c96070c118805100ae00241218d0e8ef71d1c3bd52938302263a948c05700114a3e2e385c50e4e1c9439186090c0e070c1de8652a5131c843929288a51b052c3648cf4a5170b9416352898b8e1a8a943cb4b250b1a1c6355283867a0b2a940c5b907720ecc09f8021028549fe00c8073001149f61a082caa4f7342c3938721076e0ecc1148d2b040a2a8a93ccd3f1b320a0c69252779ac211646d4527580da05ba406c001101a20dc39952738682059a3a5c001008e1ca442b874aa4e31c8c39086df0a86054a8d3c7a5234e0f8a937c3b7074a00c40158294a4db184c935cda924d319e46d2526780da0022932c67d1afd498e39387230c2e1922930c7210b26170292fc56702b605fa0afc38302be068292ec6010d75496e92d834d069225ea92dc97506aa268292cc71d09ee15d42d15257a44205ea92ac3a50b560682929c31b058d190e32185c89037168c3878869103549460d8817ea49f0d8c913c1b10ada489a926c1e7053948163929204a4970c6c18a82c6a49317540ea5247810201fc47c5245855e09da921c50d099548ae24a8587247a48ac2e0842f0a1a0f62920c5ab0b5a0eea91fc5f50bfa172233bc7270ced48f62b0856307b148ee2178474a473241403e891aa46f0a040ee52358fa60e6a919c6630cb91eee3dd91a707c148c614081e0a457125491585c093c348c4040807f13c148c650a807d15e1484e3879213073548be0f4829ca45b070c11851dfa3be1a8a915c40b08e948a61f58008a44f03b40c052258e8e209a911c741109948862d1878510be207290fc85f0f79487618c8313058d485e0d89216a437217c40748238e8a208c2d1521986aa485290bc57102fd48562ad862904ca112c3df8807904a201a909c7d110d321ac434477d8efa1da642c8768a42308bc018841ea41f212c358477f90921dfa906c5cd07ad482e1488256a41317842e4520786760bdc16552058c0a1aea901c6130c99480615b8361038647fe6248c470775343e15b8361038609c2686cd0d1a1e0eea8fec1b323de16e41dd51fb8c3617228fcc5cb0b9104ee0d9813a833706bc0cd51f78c2617228fac45b07c132866508ca3077547266888d1307751cb639691c88f6f1e0441b87b6a3e70b8c0784b0d88522c3411d51f185fe07ea8f7c1b3028147b60d7838303351d4e3a988590ff1477e2ef91dea3d7)) (q (ReplayFast.packedGroup 6 0x434088810f1476015c18383750736483c951813701d2032c5ea88df09f60aa415286b515462b54960c5e316b1483e390872701662cec3928bf30b720ee41d98143241e4b0446f805925864b161538c60a5831c9c39082a9054a0a845518ad51646015468782410011483e393872100b6017c46f82a9154502ce3c787730e461c843938bf503521c945f985bd07720edc34492c11292483c2cb84f717c2334c08681111476015c1ba819700f6031c46f87210e4e1c945f9920f09fe2e8c27b8be10b2e1dcc960894906121f4c3c7872317ea0d5c0d48717188204340888a3b00ae0dd41cd8197055202cc551805f18014b0e02c805b14fd483e39087270e4a2fcc184872317ea1a2438b920ea5830c240d4850301a204c295fc1ab0abe03445d751398e4a1c8489c47ab8eee210c3d54afb83562bea95ec84f0ee91f563ea839aa5772e1c3648beaa573173430352b78e4e1c841db83a500f60a0414a8b22a56b0b0c59d52ab8f7a217c3ad5229800e000c39387210e4a16ac1dc83b707660e94017802b0062068c1178227147617642e792ab0c0e2f8491480fd179e01fc63a52b3835604d405f92b18eea213c3ae52af97aa03b459d52ad8b7a16e41db83b3045e107c51652ab8e4e1c842de83b9076e0fcc01283ef179e03245d188df008201fc60252a58b9e181a951c7230e421c9c5fa872517e61a1c3448bd501d22cea94fc2891a511f1e43587c6a44306a40a4857b244205e2949cd5d19a61c9c39085b90b563604279928f89a62f82916c8250ef1484668b8d310506356a8dfc0710ca530c639287210d452f8e6aa8d6908b236325ddcaf916120f7458a4bb98e4e1c943908bf3174a2f445f18b2707ba19646ad4bb7822247ba5d7c35702f512263938721091211fc5e74bad8d124a9255cc60700a2182253fc7270e4229fc2f28ab894ff1c9c3908a7f17452d661db83b324592d5e2d18775109e207a5a3c7430ebd1e36435878c965f01dc0044b2b80360f6257dc1350c9e05ea56cc3b903f6046404c8ad881370ee41fe811b01362b660ab9254950704dc08f49f78e4e1c8c39089f715062fd2562c07704ed2ae62f58aa294ff179c53f4a838c4e2b624fbc7270e4227da51ec3b707660eb41d28023005a47f2516c7270e4a0a9c3908bf312922a8c5d185eb008a309a4fbc6230c522b524d4c29d04ad24b618186a491c310741ea47478e4e1c942ed821b0c111bbe0379150851b1d1c3b14097851a025c1db83ad04f61bba453c2031a451bbe04b87210e462eec39388a7176d0a3614686ef0e421c9c5db80971b3a198c6d248d38b7a16e41db83b300a248423d3c031045d1bbe390872517721c9c5db828d0bce2a0c04b872317761a244708b2e851b27dc390872517721c8c5dd867f05191abe370834302a50a3637787270e4a1c845dc8a83061a0a9c37a86af165e06dc17187210e462eec1d685b3077206044d483570abe06a42dc83b3145a234c1468035007e050c496428d8e4e1c845db849105561c8c5dd8717076e0e9410687a70f521cfc3a0885d0eba1f5441f86fd017a0e6c333807b051a0a748df4a2d8e4e1c845db82ab0e4a2ee438b85bd07720edc065803500b6083449687ab0a061d0c42886b493ef1c843578b2f012e1c8c5dd8727176e23860e188a789022b1237ac5cf0e4e1c942ed82150c111abe390872317761c945dc830906a21a240db871705aa1f0c39f884b0d5d1bbe390872317761c945dc84838cfe364204bc7230e4e183c1db83ad18d6025c13885d124c5025e390872517721c8c5dd8687175e1bd4393860f0c422edc38b83b7074a06dc0e1826b039a2a0c324830d0556179c309928f1a7a2fec6c68d950dde229c01a820d0f521d043ea883f073619a4143848309222bec5d688d3012e0a6a453c6f50e4e1c8c30781cd0c924a3c392872117722edc0e18a830bce16f42dc83b9076e0ecc0658c2711a600fc94f892c8deb1c8c390872517722eec94a8b2e8ca700a4004464f8f0a217c3b946118e862102307c6530b8a193a296c3b7075a09ea240c62518c50a9e30885c30c1d035e2038851012b210c3f8409181f2015c07d809301fe03342d583b9074a024406b80950345035e1ff80cd0e4e1c94391872107660eb451f8a3b147a28b42f2868701ae36746188d9113ee172c308822505c902561d285ab01f20ee40cf806d00ae033407d80ff012602441ff83b3075a0b1c172801d0012007c61485d307ad024e39387210b560ee41d2848d091e120451d88df179e02540d140918b7216cc26583050e4e1c842de85ab07720edc1d282a70122068c51d82ad018e229a048c7270e4216f41dc83b7012628ec15182ad13da229c048808d0012038e00b80ca81271c9c39287210b560ee41d2819f00da299c20387f10e8621440718bf305460ab4593809311c10a9e2d583b9074a14b415381a28a5b1c9c39287210e2e28ec51e85e5080e19a43f7884f107d0a9e03d84a7060a06ac39387250e461c8438b85ab07720e940cf814500da299c20387eb0fde1fc43a487410e86205c3ae883f10a202f433488df17ea2fcc5f082a7012a1ad425786ef0dea2f3c5f585770a59299e3938721076e0ecc2f18ab90bca17ac5338aa29573178c39387250e420edc1d98bf30bd22a9c533c8cb005200244c7c01d124b005c11848cb876e) (q (ReplayFast.packedGroup 6 0xeb40a38b87048e039c5ea84891292034c05986bd068a01dc04c809c89131c9c39080e717aa0e942d5805501f20ee40cf8a3b028e2e1c2dc83b3075a47bc09f8013019a122405980770d7a0d12073c7210e4e0e942d5805501f20ee40cf8a3b028e2e1c2dc83b300ae252409f87210e4e0e942d5805501f20ee40cf8a3b028e2e1c02b8949030a4a8c073848900e2326a244c7210e4e0e942d5805501f20ee40cf8a3b028e2e1c123809d813a002202bc7210e4e0e942d5805501f20ee40cf8a3b0e462fd43928bf30e2e16cc281830f01fa03ec5f08057095e152c35e80b70d124ad205bc3570abe1be494d86b081671c8c390872717ea0d5c2af81a90e4a2fcc38b86870df221943a2878b175d02663908727074a16ac02a80f90772067c51d8189030e12245ea80b3002e0262059c7210e4a1c9c5f984fb00aa03e43918bf506ae157c0d487170b7a0ee41db83b3075a0e940668013019647f405988df12921cfc18787730fa6207409a839b016e168a244c01b0e421c9c1d285ab01f20ee40cf8a3b0b7216cc1d9813f129203f45f084af0995026604c8c3c816b1c9c390801b002e0f041e58ba317aa026405a43738e4e1c8c04b825f8c1e097a123c3ad074a187430c8344813b1c8439383a50b56015407c83b9033e28ec04e8055030a30e407c83b707660eb41d2801f005600a48fe92ad0487173c086c5d70b9102763908727074a16ac02a80f90772067c51d8147170e1c8439383a50b56015407c83b9033e28ec3918bf50e4a2fcc04e9295167502761d983ad05ca000c07c87210e4e16e41d982c300ae03ec4a491ef01d24a8c0278a3d241a49ec5a940558e461c843938bf50abe06a402a873f0f0a0ecc08687170e4a2fcc42e8243048e043402a873f0f0a1c9c39085bd0b660edc1d983ad074a09ec22a8ad518c631048ff825d18a201dc8de80b3013a2f541de8ba2848f04341db83ad012e091c13d825f93ee318a123c10d00aa1cfc42e87850e461c843938bf50abe06a43928bf30e2e0ecc121c3ad0c422eb459d82e5019a2eba086c0550e7e200c39187210e4e2fd42af85bd0b56043412f82430c42174c12380970c921854207830788e6122422542478e4e1c843918bf50e4a2fcc1ab80550e7e21742af87170486188437e868717aa0ef412f424384be043400a80550e7e203c39187210e4e2fd42af872517e616f42dc85b307720edc1d983ad048611541de85d517aa1a1c27d84bd019a034c4a4813f00be46f456281d28487043404b80150e4e1c843918bf5076e0eb46358c4118c6008437689f7001231bc13b824704861b8216cc5d507ad0b5622a89f7012d097e0db80550e7e1f0c39187210e4e2fd41ab872517e60b6412f8b3b0d120c2416a42d98e4e1c843928bf314fe4b1212fc10d002a06dc02a873f10ba1ef439087270392070c109822515aa097c1ea82d91195097e39187210e4e2fd41ab85bd07720edc06388df054a313412f8c3904664ada16cc7230e421c9c5fa83570abe1c5c2de85b30b560eb41d2806f00da01c422a86210c961bec309854d068a4aea120c4eb06021a92087c68906120b62086c0550e7e1e1439187210e4e2fd42af81a90e4a2fcc086868916762ebc393872101662f542de83b70772032c46f88030f0a1c8c5fa855f0b720ecc066810f028625241de809709160904225410d8e4e1c8402a873f01662f542de83b70772032c46f885d0f0a1c8c5fa83570abe1c5c2dc83b30dfa043406681431292034459d810f077a025c120c9f71802070c01f8aa2821f1c84393809d1745043639087270e462fd42af81a9175d02d639087270b7a0edc1dc80cb11be16e41d98143180e01044a440b38e421c9c3c2872317ea157c0d48baf01331c9c39085b907720ecc06680d30131027639087270b7a0edc1dc80cb11be1c8c5fa83570abe06a42dc83b302f6300406680410133050c4a440558e461c843938bf506ae06a43928bf30b7a0ee41db877301662cec02a89490a060c3c0998131006a033406980cb17aa237c01f804115462e8c04c81b703862b5415283bd012e122c90a409987660eb417240558b720ee41d98055027e4a8c669405590961c84392872717e61c5c2de83b9076e04345f084f700aa237c06592c300b22a8c18686b280ab1c84392872717e604345f084f701662cec425881d0f1e1c8c5fa855f03521c5c087809907220c341838aa300ae01540858137147615fc2d18197016a300204cc84b0e421c9c0598b3b0e4a2fcc0868be109ee1c5c04c92a30d6102663e981a90e461c843938bf506ae1c5c425872517e613dc087839b103a16e41dc83b3075a050c02a8099002a0b9204cd28107720ecc2dc81430162019490d87210e4a1c9c5f984f70e462fd42af81a90e2e16f42d58099147615fc1bc85a31646122c2428097179e0274218840f08e9026639387210b560ee4085805706d60dcc5c38b230132057a02ac3b9076616e40a1803525021c84392872717e613dc40e875b0e462fd42af81a90e2e017c02a8ba3091e168c92c80bd0afe2fac03d8a3b24aa0584004410f8e4e1c842dc83b907660e6415482a505422a8c56a8b231a1e0904087814300aa486a087c7210e4a1c9c5f98717254604dc96086b4821b1c8439380b31676212c3e9872317ea0d5c0d4872517e61c5c2de83b9076e) (ReplayFast.packedGroup 6 0x1d43de40498e461c843928bf700aa0ee42de85ab074a01345d385e50f1600d40128021034628fc0258c9101ae252c02488e300fe1f1623d8bd281af1c8c390872517ee13fc02a85e5091a1c5c18780d70d65012e39187210b560e943c58023004a16f41db804b11c61f0e23d829d0f091e2e3918721009a2e9c1dc85bd0b7216ac1db83b3074a0324471878b006200bc0a081a3129628fc0208c0500fa1e3e14e8b288f171e3c3c547bd9ad211d422d8bd28f1f1c8439185bd076e0ee406488e3009a1c9c39285ab074a0a9c23d922f0f0b1c8c3908bd300aa2ca432c87848f171c8439180550e4a2fdc0268783974e07c62f28c60809b0134390872307d6238c1db83a517a607c43c1802d053a1e16391872117a62ca40408c988f071c8c3908bd303e20fac47183b90b560e940d18a3f00fe32623a4c8250ec10fae1dc85bd076e44f20f8c003000e1c8c39080550e4a0edc1d2865916520a740f8802d0046477a026c5bd0b560fac23d404b8e4e1c941dc85bd076e0324026804b054d1d16156849101751d0e1dc85bd076e032c00f80c68e831c9439085d70d41111e2a884468e7f33242698d788dcb134c5f245fd8b7a16ac23c45f584ba3412295c017081e0f5227bc8250f1512f62078066860f18742e442d78e4e1c8c2e185c70bc217643258d291a46198c692410f821e26e44d1814d12d5043e0878a1302922e0216accef0cc633aa12fc14d19e9015e391872100ad091e39187210b6616ac2a686130dc105de8ea866882c3015439287211716179c53a410f8296051c51b40b580aa1c84331865919da36846b585291791024e3908093130d02ce6968cd91a260266195823a81271c8c3908b29163a4a345774091829633d202bc6130dc9015663583ad0b660ee4390872700aa26f40c0872317ea1c945f986870d124aba02ac7230e421c9c5fa872517e616f41dc83b707660eb41d2805501f2015c06591fd11be252404880971802010401f8ba3154631ac3448b3b04be0edc1d68b590386343c2fe926304f5024639087250e4e2fcc1db83a5075a0ecc02a80f900ae47f44a485bd0772032c46f872317ea31ac3438bd5077a2e8c0208c0080af06a439187210e4e2fd42af8357016a2f5402b81790e421c9c01a80b517aa043c4a4872317ea157c1ab80570e4a2fcc281830f0166034459d80cd0132015407c87170b7a16e42d985ab07720e943c2878b0e7e1d143f68865099605dc04b83bd08aa2e8c31080910df60b0c35e8b870d922fac2a684af17c203f451d809303460584533840682ef1c8c390872717ea157c1ab8035016a2f5402b810f12921c945f98503061e02cc066817701a22cec1d983ad05ca175400b87890e86201404c844507aa103c12385bd0b560c1a123c7210e4e1c8c5fa855f06ae00d405a8bd500ae043c4a4872517e6140c18780b3019a16e42d983ad09960edc31086ed13ee311413b8c6f0c360cf42a186e482ef1e1439f884b0e421c9c05a8bd5021e25243928bf30a060c3c38b86b0816706a4059410f80ae026402a80f90e461c843938bf506ae157c0d4872517e61c5c2de85b90b660ee41db83b3075a04fc95180e9019a2cec0bb87870f161d043a287c510ca043c37e81b70c4209ec16a405780aa03e439387210b7216ac1dc83b3074a05140cf8a3b028e05245c38beb00ae252409f92a318d502d639087250e4e2fcc391928517e902ce09a864f02ed026605a80990e4e1c840598beb0a8201d402a80f90e4e1c842dc85ab07720ecc1d280170012007c01281a309e628ec5f080fd129204fc9519292816b1c9c3908099028a091c05a8bd4848f1c84392872717e60edc1d283ad0766015407c91fd1292140c3918bf506ae157c0d4868701a605dc3c38741102212f205ac7210e4e0edc1d283ad0766015407c91fd129216f41dc80cb11be02640598beb0a8201d42dc85ab048e002416b8c01007e2a8c46992290bea13cc05a8be101fa28ea16bc7210e4e0edc1d283ad076603e48fe89490b7a0ee406588df0b7216ac5d18a2d008248a461184f3251e305a123c7210e4e0edc1d283ad0766015407c91fd129216f41dc80cb11be02640598beb0a8215141e28ba3008230d433e8c228167026403a805501f21c8c390872717ea0d5c0b8872517e61c5c2d583b9076e0ecc1d683a50a3202cc2cb85770af62f3c51d81a3013e11b40b680092272005c8fe8949255a0c3c2f185d70d661a8c42582c30e7e2cec3e1868901a20b5a059c519013201d40b8816d0a32015407c87270e4216e41dc83b3048e04fc61e894901a22cec161928901651226138864a848f146404c807502e205a40a2842100aa1c8c390872717ea0d5c2af81a9019a05dc3c18749102e14ac25380b30b8e02d4073c01b001102d62d580f9074a0ee40d187250e4216e401584f30d4102ce2d5805501f20e941dc809900ea05c40b481a30882110c04f80b50011027630a84510881026602a80f90e4e1c842d583b9074a067c51d809917d60524622409980aa03e439087270b720ee41d98099013a252409f92a319e1027604c87210e4e0e942d5805501f20ee40cf8a3b0e462fd43928bf30b6603f45f080b3013a2f54257854b0c321b82059c7210e4e1c945f980990e462fd402b8bd5013b1a1c67840998e421c9c1d285ab00aa03e41dc819f1476)))) (q (q (ReplayFast.packedGroup 6 0x2fdc02a83b70766012c024805b016232442f285e7174e2aa4207823081631c9c39285d9081a4ae202dc04b00b6103402487230e421c945fb8055076e0ecc058810b0bce035c55440b180b61c8c390872517ee015405885e7155201241db83b304621c84391805d11c6033402c87af006a1c943fa8bf6816301243918721076e0ecc68280b1184e08c489c88a7155102c602d840f0095016e024804b07b61c8c390872517ee01545d3848d0bca13fc05884050fe2210c3bb805b17f6042c06680e112960c3c09a40e18e421c8c0ba8b3d009201543928bf7174e1794058805b02162fec613848d09fe012c1ed84050fde213c40f8717077216ac1d2813701d203840d18cc917ae26fc51f81930ab2168a0bac0b100aa1c8c390872517ee2e9c2f2805b184e012408580cd17f63644682848d09fe012c1ed84050fe2210c3bb87f3104a1f6438b83b90b7a16ac1db83a506120b4409a894b026e068c6648a3f0322031c1cd82ad11c5042e6c88d050e461c841d983ad0f15016e392804b0e4e016a058c7230e422e9c024804b0e4a1c9c1dc85bd076e0ecc01a80c911c6010c554823100b7176495c404980961c8c390872517ee01540248ba702ea07c2024c049081a012a024c0490e461c841db805b0e4a2fdc02a83b3045e2aa404dc5e718c1012604d872109b2012c39280b107ce012408586a48093012426c8303024102c602585e109b2012427883fc8137012439187210162006426c80090f1e16f41db83b900b60324471804b1296010401f8ba7155215fc2f0821501360f9c3c281e715b21dc204dc09b0ee303cc07883bd16b20dca2bfc7210e4616f41db83b900b6032447181ad0162033426c80f90e4a2fdc281830f02621dd4427875d0ef22094422878f007e2aa402a8491055a1c5c1d983a5045e178c3338745053a2ca41458c4c89b31e3c39087230b7a0edc1dc805b0192238c0d680b10032033402583db009216e42d583b3074a05040d1894b147e010401f8ba7155213641f38bd30f0a01fc63a80fb16b6079c17182950012092416444d98e461c843928bf70a060c3c5f280fd0afe04c43b8886b102613623c7c05b00961c8c390872517ee0ee42dc83b30f5605044a58503061e1e3a3d5c7ab081a05d23d5c7230e421c945fb8055076e0ecc61385e7155208bc278892c8f1f015439087230b7a0edc1dc805b0192238c24882ad0162033495942ab8c2e1f4a02dc0b1019a06dc39187210e4a2fdc02a80350f1e0164155805d00b62aa44a585e7061a1f140d585030f5604d2155c78f0f5e016401a80b1019a1c8c390872517ee015447182ab0bce2aa43fac05f12960c3c3f6c50325651f4e2e991928f8b0c3410642ab80961e3c2098c910162006402487230e420ee42d583b7074a0aac10985e103ee018414d81370346332451f818524fe33aa155cd8d19221c8c39083b7074a0aaa3c7c0350162006402583db00921c8c390872517ee015438b83b7074a2e9c24685e509fe10143f98825108a05d46488a6f11c6019415682130cce0aae691828b0f1d05d6393872502e902c63918721077216f41db80b1055505d62ec92a48163012c0ba840f0e461c840ba801500aa02c4024872517ee2e9c03285e5044a31823e1c5dd22f11d8e1db83b3227208ba0bac7210e460ee41d985b90286252c0db85b3075a060461e89bf01a603445eb8b3d0e461c843928bf700aa0ecc1d28c0102ea00fc5d38aa9077a48041b9404b876e0e9439087230b7a0ee402580c911c616ac23d878505362f4c3b18049001201cc0d08a3f00fe30e23b1c01b0e421c8c1dc804b0b720ecc0a1894b003a013461e41758a06124415681ad0bca010405f84070ec61f743fa404b8e461c843928bf700aa00d402585e50bce2e9c554805900be01744a588e303560c3c2818491017e4acc3b087630ebe20943ee88430fb2209c3bb81330e461c842d583a5077203e40d18a3f019a1c5c2d983ad187206040c88193137e0e6c0ba85a28f7b0edc1d980d7a27208a2026c7230e420ee42d983b3075a03340c082e5137e034459e404b809a01643d787210e4629bc47181ad006a012c4128761017d012e390872314de238c026804b00b200d43928bf70f5a035c0ec821b15520c3410547af8e461c8402a83b90b7a0edc3d7404b809a016402a87230e421c5c1dc85bd076e32446aa87bd0096199c3d7c4910557031c471404b809a005c6c88059006a1c8c390872517ee0ecc1d68841108e210c3ee87af0556252c02f8aa9061a08340db804b026e1e2e65782e505a62cf2155c8510e461c843928bf70e2e0c3c28186b280b30154391872105560ab4554805d11c5013601a87230e421c945fb80550e2e2e9c24684ff009a252c3c58c911aaa101c3f98825108a1ef43339133055a2aa402c88e28f7b1c8c39085bd0b5611843e2478b8e421c8c026894b0e4a1c9c153821b00b2238c06bc5bd0b560edc1d287c2809b1c8c390872517ee1c5c1878ba709fe00d402680f9035604cc3bc882510a61aca026c7210e4601344a58ba7006a035a026c7230e4216ac1d283b9034628fc02487270e4a16e41d9813f0026012c153821b00b2238c0048c390e461c842de85ab076e0e9403f807d17a62ca423a80770529012e39187210b560e941dc81a3147e01242de8c911aaa33240c28ceb0012) (ReplayFast.packedGroup 6 0x153442e88a715ca2d9c1448816914f10842d985ab0a9a0ee403d925508be205c505808315cd217621085b30b5615341dc807b24aa1c8c39088110512117c3d58b09160e2c0412fc6c304bd212e2de85ab0bc211ca32ccc3900e216f432c88138b561774239465b865621743608abe80af115c1248c510b8e170c39387230b7a16ac21085fd00da11cc2f080570c96196c0a98c4c80af092462884210b8e170c3938723076e0eb412c82770c92111421487ff10321ee411d8239064a015c409465b884216cc1d681750b560e941a2854d0cb6212c4538c450a5231ba453c7270e46229a32dc4210b6616ac2a68723188a31bc294885c8cb3196c61c807100da19640a985df1a3519660388d6f00da16cc1d683b902fe092462883b7074a0d144358ce51aea0cac2d985ab0a9a1c8c32c85df1a360a0c3f8cae70d822bb232cc72100aa024c32c8b6e8cb7092462885c70b861c9c39187210b7a16cc21087f10c9630e422a88bf0dc21b7c19285191186025c21587ff10321ee411e8c670cb6195c5d448c3849231441db83a518ce230c13e8297235a178446fc45918a9230e2e185c70e4e1c8c3258c670842092462888c311be238455a8c6291c3196c8e1862918c5237e2e185c70e4e1c8c325824902e9230e393823b0f7220643ff842d1186195432d8ab291871c8402a89f716922ada45fc3ad00da092462883a5068a10842d985ab0a9a1c9c3908c6f188a0cac2948b6716f62e0432a8c66914f2dec2408b7e90bb2aec3618ace8fe309641248c510b8e170c39387230e420edc1d682770c9211143f8885d0dc21b7c1928519239e08ea42ec3b704920e9442e886b8bbe0a5a42ec5b300da0eb412483a5068a0ee40bf87270b861c8c2e383b704ee1924222825918a221043ff88190f7208ec425cc45065631ba420c4210b6616ac2a6842b0852205c048c0911073196c32c805481231c9c049865515d2260c3678090902f33bc2948da8902702cc141881199de0cac6d447f1993220443f884289023092462887ff10321ee411c91c10bbe31f2124c7210b8e1c8c12487af867e1b82124c0770b6601cc2d5854d077201bc92a83ad02fe0edc2de80c7074a11e41248ce5191235bc3d787f58bbe0a723d7c7270e421ebc2ef8d1b0516230445d865511851ebe39387210f5e01fc04089e90caa27b2124c0770b6601cc2d5854d077201bc92a83b70b7a031c1d282490fea117c22d8cef1b52356c29485e1053a203e40788a1010622fa407c07f0102279a3facc990fe311642ee8c84849301dc2d5806f0b7a11e463380770b6601cc2d5854d049231ba3d7c7ab00fa25fc0a48b008f571c9c3908a291446195c4f1424980e609242948c4484931c9c3918721178a2f1c5e486570d862c041248b668f1f171c39187210dc2059436f478b97662ec43128ac28f0b025c393872317521954560862517551e0e5788b930cae2e323bcc5e1052d1dde4f088ce8eab0614035c089000244fc3aa406980d6000c034477580820a9495947718572031a3b1c65d08521d8658588388ebf124c91d46e58936158c2e046678e3e199a345c56b0e0906060d881808aff08fc92244d9857209da246c3570df5044600b85cd11c1016e088831500b512262e883d485a317441ec42a38b4a16a422a42a18a0e163424a85c0848f009c05241f1875616d41dc86d50e0d064e0c988c30546237a0c9c2ad05422c8a0c8c1ad0aba05ea085c1a906a605ea02dc50b027d01660098008809b36341418d228093012403d87230e42015439387250e2e0ee42de85b3076e0eb402685e300b60164036806f00e205fc4df81a90216032c47181750c424a9c42288250ec21d120bac5bd0b660edc1d6827708aa0dca085c5cd083a0a9c1ea8607044a11542e3848880b71c8c390872517ee0ee42de85b90b660edc1d983ad002e007400d818101960b940a189bf11c62cf44a580d1196e301c345804117ae0f145d340598012016c390872307720ecc02480270b72007c0a0894b0052013405885cd0e4e1c9402c82e70bae1824303874103fa0ffc266810b02ea038465c8125182105d665f8125182d042e6518ca901c3469c0f1405b87720ecc02480270b72007c0a08029009a02c42e687270e4a16ac1db85d70c121d0411384f305c6131407a4059809a1c9439085d70d45013639187210e4a2fdc02a85bd0b72016c02680590bca179c5d38aa9083e01449484059809a016c02c8caf0036002402487230e420ee42de85b9076e0ecc00f8029004e309c20f822f02822e9c55480451295016602c804d00b601242de85b9019a042c00e82d90012007c20f4059809a0124391872100b203840858caf003a002400f80272502309c66481251295038602d80591aaa013402487230e4216e42d5801b098a00246bc8027199213cc3724059809a016c39187210e4a2fdc02a85bd0b7217942f38ba71552107c1e280510011013602d804900f61c8c390872517ee01541dc85bd0b7216cc1d6806d02fe26fc0d48c610bca179c5d38aa9083e017401a805900be238c4a58491061e140c05e875f10861ddc09a80d301a201345eb8b3d077a070c1b940d787a60f5c2e8845480b71c8c390872517ee015402d878280af091c02b405b881e1c84391872517ee015463085e70ec62aa2025c2fd058d012639187210e4a)) (q (ReplayFast.packedGroup 6 0xb5c3f8884080a7015c00483b90b720ecc163811901ca014c0a140b3816632242ef8d6f00ae1c9c39283b7074a0a5c68d82830bae17746b488cb05ae12ec5278a570bca2962059c0b300ae0ee42de85b90b560edc1d983a50bae177c2ee829708e6097c3bc898311960b5c425898717c6238c22c8d1710260c9411e87b310b21e740f281e105ce081410382c719fe21ac60b48138bba1c9c39182cb0d3e204c32a8ae90d862c82471c5d70bba0b5c02b85df1196356c69488e3064a08f43d988590f3a07940f082e7117e0b1a4c3c7230e422c2458386c30d8246b24c1c5d70bbe177412f80570e4e1c94026885d11960b5c93488390fe31fc44a5c657150e2f2c2f58b8c92932a1c54485e514ed24b6392872114fe2a9a471c5df1a52175c2ee82d700ae232c39182c905961a7c40988bf14d21b0c545883307ba29f245fc3b90b720ecc10282071a0e30b4435c2e3003e005409f806690bb36a41418d2c84bf0edc1d282970e4e1c8c3908c9f1932324463e8c85238211645848b0716061b0c331825f1929212e6ca927710831c9c3928b051606179457848338e462a543da8b98902729fc5dc47f18e4a1c8453f8bd08f1f2f0c32b8bbe8ef3009c0cc80ae8ec71fe432f872d90b220ca341c4570859196e8d481e48cb32f6c3618bdc897735a402b8683040e12ec60d4481802a002221cc4cd07c910d65f88aa10bd62e8216bc0570b7a16e456e841e84bf171c2e187270e461924325844504b22c32124c6cf0d9201220bfc6cd0d8e0122059c5b30b560eb41d283450a9a02cc0bf8d491a6a337429485dd1a8634d439187210b7a16ac698847308b20dcc5e482358d862f1a0bfc5b30b5615341d683a5068a1c8c0bf8d7519ca0cac11a87f104bd08d61db83a510d505fe1d683a5068a171c2e187270e460edc11a817f0c92192c222921704b208e43dc88190ffe10a42158841102e14a414b84590bc233820bfc5dd046a16cc2d5854d075a0e941a285bd08e605fc12442d59b3211646ab42498e420edc1d285df052e2b9c3658aee82ff20441958ced19c211640bf85d705a908d61d683a5068a171c2e187270e460edc11a8da10c92192c222921704b208e43dc88190ffe10a4420877924ed08d62ee8da90b7a16ac239927702fe198c2eb8d9482ff1c9c391865d0ec62f3441986290e5902ce2d985ab0a9a0eb41d283450166352469a8cdd0a52350c41c823502fe2d9a11ac5bd102505fe41c872123861b0c5e440b384fa0eb41d283450b8e170c3938723046a05fc324864b088a485c12c88410ffe20643dc823b10220a0c2ef80b2846b16cc2d5854d1aea33946b7832b050620e468d884b06e505fe2d985ab0a9a0eb41d283450e4e16f40bf8249046a10d4141883906e611cc42582d719b214a45bd44358e4e1c8c6cc881715762dec3128b7e86e71c8c3908b6716de1b045b642358e4e204411a832b050633b466c85db0bc2212c16a8ce108b22b1a124cda90506177c696417f875a0edc13b40918d7e2dfa02bc5c70b861c9c3918721077216f42d583b7075a0e941248c510cb201ec14d80910dc21b7c0af8057087210d4063864904ee0dcc24080910f1e054c45f405781221e3c0a987210b8e1c8c3708325076e196403d83a504920a6c02b8c510e4e1c942fe8d6f1a360a242ed85e1047a35a46a687b308c221645818b050fc217941f0409180ae05fc048425f8e42012458e86c915dd05fe03a81759aea024e33c8d7081230edc32c807b074a092414d8c510b8e170c39387230b7a16ac1d6834504be192c4a5809108f610c421c85e106e6319c0ba828910ba19641248c510b5616f403d825f0b86171c39387230c96252c048847b0bc20edc1d2829b086210e41d6834506e605d46268c670512115c16582e70cb6462a048c5b3075a0ee40bf807b076e0e941a2829b0e4e1c8c471843518ce0a240488093114e2b944a48c6e91c70ee403d83b70b7a031c1d2925505361c9c391837318ce120614488a711822c0c2408b0691831954460807f13d1229e5598655155d097e32c807b0492171c2e187270e460edc1d6825f0bfa10c4471425f925a0eb412483a5068a0ee432c807b24aa0edc14d8c510e4616cc0bf88a70126260c04887ab160e2c0412f8ae493071c8c6d488110fe1024604987270122195458b48a7849219644538c509297092432c807b00f124b612485c70b861c9c39185b30b560edc1d6854d086a238e324827690bb2ba42408aec8cb71e8c40c87570112196c0a686cf19e9196e3938723162e120458d4175877201ec92a817505022ab455889d315562ad40a68cec82eb1c8c696865b19b1015e32c807b049231443918721076e0e9402b829b10ba1e3c0ba88e318ce0a246378b09160e1b0458048c38e4224b456541758cb201ec1db885d0f1e0e9412484210536015c62885c70b861c9c39181651186192c0ba88e3125a319c637894905122b924a4c2350d862c1a496c727158e2abc32b8c6691c71964470c45f18cd230e28c82490cb231442e385c30e4e1c8c1db83ad04b209dc324844508561ffc40c87b90472229e1448281117d217632c824900ae31442e387230e4221740a986e10dbe0c9428c88a7085a1ffc40c87b9047a0a2445fc5df1a51229e22f845b1a5217846ad485d876e01ec1d2829b084216cc2d583ad068a) (q (ReplayFast.packedGroup 6 0x1a9449482e70cae195432d40e38bae0b5c02b88cb0b7216ac1b984cd0d3e13cc16380270012002c07180e510962f8c42e926508b219546b28ce50a4e252a072c057004e00241dc85b90766479405191bd023203940a1473f8d961afc5e340e38016015c0718659a3ca115c42540e380ae0ee42de85ab076e11cc07180a886e7175c16b80571196171c39287210d4a0b9c180837323ca110422b87b504ae196413e89830e7e29741ee89bf0492179452947b58e421c94352830105ce175c2e385c30e4e1c8c16187b51306295c39f89bb04fa08fc0f2864b0f4a1f3c41d865d0cc619f46bd49bb874a16ac1dc819f075a22fc90b87250e4226ec51c8657009221745f78a2d166d28e639387250e462fa44a58b3517ce28b63448d90937720cc42e8ceb0a4e35e2419c7270e46195c3608435147226ec0a48cea8f6b1c8439286a505ce175c2e385c30e4e1c8c52f87b5106609f411f864b0cb6348c6928663125120ce3938721145a33ac6bc8527161e2f7432b8bd88f6b35fc6778d8d0a4e1ed45484373874a16ac1dc819f0b7a11cc419898314ae299c13e837303ca1e943e7883b0f4620643ff872514ba28fc32e85e50bd22a22533c5bd0b5611cc53247838e4e1c843c148338b7a16ac2398a5f14ce2f8c419885d0f6a1b045484a678e461c845e08bc30d822ef2532c05714c702bc055801f2539297e391872117362e543608b9894bb2f7c0f246598e461c8432c824916f21b045bb4a5b9b0a19ec6d5437388b235942698cc2846b1c8c32f8373049208d252bcd7f09a6333a52ac8491069294e2f48a98812f188c04b4a4da4ee212a51fcceb1ad228f6294842c9347268c64f4a3b8bd62f2a4d1c6791935196639187210cb22dca4a5c7270e4a2e745f385eb152d1f26393872513451e3e0bf83dc8e6f07942c0c0010e6e1e8a1eec0570e4a232c16b8a69137e17a42f38b6086ef2f44582865717950bb639387210f1e2bfa029c05305da177c39085c70e461b841db83b3075a0e9405991c885db1c842e3872300a61b841db83a50bbe0a5c1a0815318fa175c2ef85dd12961c842e387230dc20d040a98d291a2e348c17682e706021a7c4c183dc85db175c2ee82d70bbe348c02b88cb10ba345c39086bd0e4a1c5c2dc85ab0d4a1de426684f306ee03e401382ed00121f2400587dd10e21c3c2c0884a92971c842e387230dc20d040a98d291a2e348c36f8519064a015c39387250b7a16ac29f84731a36232c16b845910ba252c8d64a2d90ba1fc432b89298e4e24a24fbcd6917c646b24f4c4d31095037e69480b38682054a029c0b301be32042ee8d491a861c9439083b707660eb41d28d310bae177c69e82972392014c35282e7060232f44f48d3909a60f7602b872705ae232c1ee885d0cae24a24f4c057075a0e9447182d711960d1442e89bf0caa195c45f49bf90ba1c9c39284350d8629a45c185eb16bd10d639387250e4610d2029c5df0bae015c2e387250b7216ac1d683a5099a1a7c165834500a613cc16b88cb0a8221743bc844308ae0f943f18849106a24b44dec1410eca1972496c7270e46076c32b8aa10d822a5a06fc5df01bd24a654987b5172d2176392872100aa29fc49685e9174910e600982e481bf17741db83a5052e10e405980570bae24a446582d701be0b9c180869f11c62174637926518c20f744dcc67d1aa10f763f887270e42260c45f845707ba2eec32a8af4930732e42698d1e917f07943d187a510321f3c3f3883b07c219742f285e922e91fc639387250fe1217642e867d2269037e2eb82d700ae232c1db83a5052e171c39387250e4216e42d586a5058e014c26684f30a82110c22084b518de037c0a08c610eca260c58f47658bce17a457b41719a5222fc6c641418e461c8452e8a5b0d82295206fc4b908ae0b3402b83b707660eb41d2804d2422050414183e50fbe215c3b283cb0012027c00f8169182205c40768ca1001a037a0a0d21105ae015c46583b90b720ecc6948ccf117e0f2c004809f003e05a40a08c2d01da100465981251225268e58f8a57130717ac57a492980ae171c2de85ab193e11ec22185410cfa3232471c541096d014e02b8199004e014c12347fb885e192221cc5df08711fc65898a530bce2c4221cc4390bc60eb41d2834500ae1c9c39283b707660a5c3f8817f0ff62bac57485e70bca29345718481845208bc02884808ff710e42ee87f1075a0e941a282cb02fe16ac1dc8301033e1a7c05987270b720ecc90888e305061fec65c865716ea283426980fd1a3e24a4259813f01d20b22471cc991a52178c02b88cb05ae0b2445f8a688ff701543fd866308a249e2435c8390e4e1c845b4865716dd1fc61db83a5052e0eb41a285c70b861c9c3918da91a5a217416582e703ca1e7442c87b3047209643258da10cc645c46d544398bbe0eb41d283450e4e1c9439083b7052e175c2ee8d951b1a33ac0268d231aaa0cac11e87f115de2ba43d982e70caa216435287e10871212e1f2881380021f8442c872a8ff7015402485c70b861c9c3918649012e188c93c47798e4e1c943bc87fb1686179c5a247f19b2a33ac19591608ef31c9c3928a6314ca179452f44bb80ae16f42dc91bd083d097e00a9196816702cc64085df1a8634d402b87270e4a16f42d583b7074a0a5c2eb85dd1a7a34c423984591196) (ReplayFast.packedGroup 6 0x61437689ea906b014c03d85bd0b7216ac52185d708f634a41b98835083e005c02b85c704ae014c03d83b9067a465c92a8cd9197206143d54a4380a60a2c04d85c724e249aa51dc2d7147315042214a2d8136171c4f2c7230e4214fc36f409b8bba026a4dec7270e4a294458285e7160526ee02a8bd10bce2a324dcc54502a5260e114822f002a0094004409b8bbe026a4a4c023001122f66aa84611b191f2639287c8906b01ec1d283b7053a16ac2de847b0e4e1c946948d2306e61e0c42e83dd0cae28ea1eec7270e4a2522176c5450dbd08d653585e716d5076e39289b88137014c2dc85ab0bae076c11a869f09e60b2c12f809b06e60f2c1a082ec86e7345c2308d2885db0dcc02984611afe19f46d4409b80a6261403d83a5076e0a742d585bd08f61c9c3928b03160a026c528423580a6076c4c2807b074a0edc14e85ab0b7a11ec2eb85c70e4a1c8c39083b90d4a0b9c18081a3046a0bb40f2879d10b21ecc1ee86e1117a20d41b948bd8e4e1c94391872116062c245828b0715ca1b0c6b08d950bca29721eec0530bae16ac2de807b08f60ee41d287210e4a1a9418081a3046a0c9416183dd15b620d48da8d30906b118452b43dda36a351a1e5c3ad074a054c1a242ed9306345a11ac07b0e4e1c9439083b90b7a0edc57f8b11162a2c4c4f2865500fe363445e87f10bca032402e8af283b7014c03d83a5076e0a742d585bd08f6175c02b85c70b7216cc3ff8257067a152c8f282d705da1a7c279825f03b608d2176c0530b5616f403d847b00ae16cc3ff85c7074a0edc14e8257067a152c8f282d70e4a1c8435282ed06020b0c1ee8b0115b60f2c6d543dd87ba356c1458d1687bb260c1458a5685af20d41ee8d5a846b16ac2d9854b0e4e1c945818b05160229441e585e71b29076e2d585b30a9616f403d847b0e4e1c840ed8d171a52347c696846105ae45720edc5ab0b7a01ec23d828b1ab636348b18d6f046a116c0ed8a8485db16ac2de807b08f61c9439086a5060226ec41a82ec93770ee403d925519de458c6678185145d1f263e4876514b2179452749b992962a642f28a7a93471c9c3918b030c4a2c1a4c2c98505020a2c6a14985a53e344a12fc057076e0ecc114825f045d24b61f28929a2d21eca45fc3b7075a09c241ac45f08c235323ffc5c70f4b1c8c39087ae884b1bb46ae43dd88b635ba029c5df0bba014a1e5c2d7254233a216bc5270a46339211ac7270e4a2d445a785e714c105c6392872100aa2fbc2f38a9c81cb17a45cf40e38e4e1c8c02a8be90d862dea051c7270e4601543608bcc80a7014c2e387230e421ebc02980570b8e1c8c2de85ab1346175c071833d04ae232c16b80e51ab635846aa885d07ba26fc3618655117e11cc051883502dd039602989a301c60cf4165869f06020b9c02b85c704ae09f42eb82d7119609542e182351a5a36546d48cd503ca03943d184d3103236143ff88e3096e35d428c927702e108d602989a301c60cf4165869f05ce015c2e3825704fa175c16b92690796348c0f287a30f4a20643e787ff107608d4471867d1af108d602b85c704ae09f412a85c30b7a16ac2398be31ad208d428c8171884a1114931817087970cf4165869f0bae0b5c02b88cb0b8e095c39185bd0b5621741ee89bf0d86195445f847301460f2c0b748bf951617a45c840e381c621264198d60906b0b5c02b88cb1aaa217468b85c70b861c9c39183dd137e1b0c32a86631aae19243e9842f19fe081454548338cf23572071c0e318dd1e3e1f2865d0ef329543f141418d0e2a3a071c0531346038c2eb83b90b6616ac1d281410a9a49a43bc869f09d60b2c0cf878f0e7e0b5c02b88cb0ff720cc42e478f80ae171c2e187270e461924325842f047e298a3bcc7250e420ee42d583a50d4a0c040cf83cb0bae1cfa1e5c5d705ae015c465877907961e3c2e385c30e4e1c8c11f8d2b0c96349433186ed08691e3e16b80571196171c2e189bf0cc6463c69243cb8bae0b5c02b88cb10ba171c2e187270e4634ac1e587c90caa198c42087fb1a490f2e16b8057119621742e385c30e4e1c8c32b84350dda34941e586488ef3175c16b8057119621742e385c30e4e1c8c3bc878f047e192c419c6590cc61ed633c8d9c8ef3217439087250d4a0b9c3bc87c90caa22fa3bcc85d0cae196635f8434879710bc53241718b8629c41ea41418bae038c16b80571196171c25b84b5099a1a7c275817123ca11040a080a1079600220a0c0570b8e11048f28457074a16ac1dc819f0bae1c941d6921718ce050469183e50fc6212441a89bd10ba195c419894a82830eb402b85c70882485c8f284570e4a1c8c1f287e3109220d432c81410cbe19743b28ceb0ef21afc58d47798d8226140a489ea8cb3196439fc6791b21196642e892d0ef105c607184b70d3e0b1c16584eb099a175c16b80571196171c2e187270e4616f42d584730cb209f411f864b02e21cfc5f1885d0caa252c36084348e7f1c8c1f287e3109220d439f865e82e31c9c3918d6f02e2366440b8a971536189452146598b7a16ac23983a50772038c25b84eb033e2992071c0e306e726e46b040e38b5616cc2a585d700ae1c9439088cb01c634b46c28373099a134c352830119a90dce6d485d71b2a0b5c02b85b90b56039427980270012002c52686591ae9039642e87250e42))))) (q (q (q (ReplayFast.packedGroup 6 0x1c94390805517a217945c943b9a2f610b2072c7330001024e149802903f5015e39187210126171402b80e50d5e3582072c0570126171402987250e420edc1d983ad074a1a8c35082e7099a0d0c6d48d9501ca21643ca83b900ee0f2c1648255059a073412c8d0d07d708140dd43cb877201dc02b80930b8a0d0c392872100a61a8c6d481d91b2a1c9c16183cb03da115c230843f193e0efc465885d1b56195421a867f0d0a2ce21e5c057012617141a187250e42014c35086a305ce13346d48d95076e0ecc1d683a510720f943f388190f46078c10285d51a190ee60ec809300ae17141a18da903b636542de85b30b5611cc6ba927703da09f41458c9f00de232c12b83dd067a0f0c2a684b483b71c9439080530d421a8c2dc85ab22b5015e41980570e7d03963f0879d07ca20e40f240578e4a024c02987210d461a8426682e700ae01dc2e281d924d203940ed83e508c219e464d88cb0ba21fea0edc7e710321e8c0f1867903fa460c3e987fa81cb1c9439080530d42133435182e707fe03842ea86792305015e41980930e4a1c8402986a1099a1a8c17385c503b20394039833d04ae0b2413e805703da07945f187a310321f9c1f183ff02fe26fc2f48a6881cb16e404987250e42014c35085ab0d460c0427984cd0b7a11cc35e81d90b66153425a83c307720b5c5f180e508b2322403788cb10ba195432c40e58b6616ac2a687251ade205c64c806f1196076c4a585e701c90ee60ec83e50fc21f9c42c88190ff21e8c51f83dd03fa015c1b9c1e305ce0b1a1a1c15305db0d0c39187210dc1024e02987270e4a1c8c2de85ab0b92186c30b861d08e6024c6ba8da91b2a368493b866317962f3411ac67f1b55024e0498832816b0154393872305d9024e02985ab0b92319c2de861d08e6185c0498be31b1207b41b991c28127014c2d585c9016a0cf4633861d0b7a11cc04987250e42014c35084cd0d460b9c393872507ca1f9c40c87a303c605fc0fe823516d102d62de85ab00a6172430e84730c2e186c39385b30a9a49a405a8d5519c2353445e8529178a038c41c824b162d02d62d585bd08e6024c0f680b5238636241b9c6ed1b21024e22c8092816b16cc2d5854d0e4e07b48e180b50cae1b045e242ed96d21b0c5e6425f8cf23602120c0530b9107be391872105d907b602987250e421a8c35081c985ce133432d41c5a3d2079204dc8190ead0206009919680af0edc1d981c90451014e1208057076e0ecc1d680530bb607bc0f68009058e071c21c823080a7090402b83b70766014c2ec898280a7026c029807b00ae171c2de85ab08f602040e282d706e628b451c83cb05960b9c4f641c580a602044c285ab0b7a01ec23d83a5076e0a7404d824100ae171c1d981c514720fb42f18481108107160298081130a16ac2de807b08f61c8c1d283b7053a2c1c3908b090b8e170c39383ad038a0d14572825f0d86192c55789a31b41097e1d68081074a014c4c281c5068a0b2412081c3117d071604d85c70e461c8437086df24e228b41f840818bae015c029807b074a0edc14e85c7038a29bc0408257067a1ffc120825f11810716040805300f6015c2e383a5076e0a7412985ab0b7a11ec2eb805300f60e941db829d0482015c1d98229045e070c0e28adb00123644028884081030ee4029807b00ae171c1d283b7053a095c19e925504a60904392872307660fac0408083107229bc45288a30bae08a40e18da50d12225a1f5c3b900a601ec02b85c7074a0edc14e8257067a495412985ab0b7a11ec12087270e4a0ecc2eb8229045e0714063800907d601443d58d23051636323d5c7ab00fa233c2f288d88f57288c2f28a14897728a403e88dc87d7289403e88da8483177c2ee82410976026c029807b00ae171c2de85ab08f60fac51c83ed8b5616f4029807b08f61c841db83a5052a261416b8b090e462c1c2eb87ab1a450fae02984bb130a01ec1db83a5052a0fb451683ea93db014c4c2837303ca1e7442c87b313da35842308da893db28ec1d683a5068a27b4408832b08c2338251dcd3108c2350a4f6c985076e0e9403d82950e4e1c845748aef0caa08f46a143ed80a612ec4c2809b0b8e1c8c39082d707da1b8436f927107e30c9428c8d13235a346a1f6c0530976261403d83b7074a0a541f54241876e0e9425d805300f60a5404d8057048226141f6424181360edc1d284bb00a601ec14a80570b8e16f42d5824108f6261451d89bc8483178c1db83a50976014c03d82950b7a16ac23d8985048226f451682d687db1f241f883ed001227ae1e284b2917b356c3318d568977177c25d483580462d5225dc05300f60e941db829d09750f7639383dd106a17ac2f38b8c906b1c9c3928bcb0bd22e3a25dc5dd00a601ec2de85ab106a12ec2eb847b06e626f469147ab80a60b5c04d85c724e21c943908d551b1a36546b486c1085a1fe442c87e10f3a0f948c584cd05ce1a9225dc09b0b8e49c441a805704ae0cf41f5c5d7048316ac2de805300f611ec1dc925501361c9439083eb0f92363445e8ceb0f5606141208cc887d716ac2de805300f611ec1dc925500ae16e420f84bb002e00241f588c1137a278c6758185199123061dc805300f649542e385c30e4e1c8416b918f13d611844608ce1197e06144f649eb877201ec92a87231b5233bc6678da51b32) (ReplayFast.packedGroup 6 0x1afc38bc7250e421c5c2d983ad00aa2f4446e8933035a124405e830f0a061d743a492bd073604d41ab80cd030226b2420c5bd0b7216ac3e9847307961e0c20f801700ae21044de88d315b631bc3918b070e422c241d683a50d861b045728b0102cb0d140b2800895b716f42d587d308e6174402b87270e46184c55b864b1a8e343c56d48418b7a16ac3e984730ba2015c58d43cb8ba21f4c2de85ab08e6015c1ff8b1708b20f2c4208b1b9a7a261c55b8d948797015c1e58d3d227201321e5c5bd0b561f4c23987db162e11641ff83cb16361afc6374b1b8ba2014c8fb4b1787fe17442de85ab0fa611cc6aa8b17108244e43ee4b178f521c9c39188391626179402a8b21156e1afc6b04b15a2ca08f255bc7270e46184c324864b088a096455b8238962720e439387250e422c7c32a8b26956f1c8c39087b9161610ac28c86de8d8b1b143658048914f2b2c4538ab6959720e43938721158e195c5654af9804607da57ac7c910720f723c1c7270e421e0c41c8af50caa2be2588c02911951f4e2e887d2961f174c2e44b0d985a36341038d288e1b1c34613820518211c3610182091a451bf617282c88d5b185421f41a9855a12441ab855f0352219442286fb0dfa19940d586ad0e1a0e6a159c2b3018d03160038005018e031415e806681eb05f4928836301e92bde2b0854c95e701c40044af1803a0f52577c03103f52bb6286850507e92bae2a184b495d3204c1f04ae387fe182a56cc2c9058e0c94173914c95ab116421441238246019a562c59308e52b0694b9234957f46bc11d4ab385c60b22556c543096d28a612c8a2895530d8415783ba954f1ba4370856515112a8e62e8c5b07752a768d7823895330b7c4df4a97857619ca54ac6f30aa61d5a452c40f114929a653488008c4f10a4313865c9527170c1fc4a918e7a20ea52fc41d14bd2a3e25a84b309b629da546d16b03792a2e37486df06be1c22544c3650e11213e22d884e950b1e5c8b2823a9507005c22283d2909f213c1f04a7f8b9a10341ea44c3898612d253ec519099a12da53dc3ff07a929de29885390b810bce2ed821905e607e253ac00d01c929c633185ec94df026c3dc4a6b80622932534c73d0471299e00b840f07ad299620483f894c7176420683f891b3080c46c4a61851208e252fc0172419297624983d4949b17645264a59801e1ce23c8c7910735295e28c842c94a70a040f24a4fa29608e2526c40d07f5290e8cc8238947f04dc009806694770ffc25c83d694730a0411c4a2d88020f8a514c1fd03a5285622d917d0851041e092800d020e1dac07249ed801a1cea4dfc335059115ce2ea885886d315cc1b4818093070e240d1494b801a1ce246dc25d0412236600781bc919f0b9c93e48c18e5e00048b28793117f08ec0e0882b864a20aa45ec3670e111cc60fd81f904fa07f439848a588ae0fe2398c7310471228e17e81fa912f0bf4165485f8baa00741ec485d86820b2242cc01d03ad215e036916e909f10a4424c3ff088a0f52421c72b106f45a41f14833881e0094031482b859a0b22414c45b07c9209e30887fa904b06a492b4775891e1dd205bc71b016d20862aa9220903f491c91c481d8352476240cc05322a91fce03a8a38897b005c25e448d8e3612323eec05724211c3e392925c8d6b1c7435a46b38e3a1aca0bcc1a902f105ee0d4817a8def1c6438740b9835a02e2358c71d0d6119a638d86f6817f06b405f40bb835a02ea0d5c71f0cd104d60d58134826306ac098412f835604ba099c1ab02651be638d86f88dfb1c6c37e46fb8e361bea332c71f0cc91f063ee87c08f9f20943f94791904a1e4239dc7cf0e751dbe3e7876e8ea31f3c3a8476d90321db23a7c8190e9d20164218804902b213c40a47ef909e1fba401c85f10051e0641b87808ecf20dc3b3481790b220aa3a6c8590e991ffe42b88288b47209c2d147fb9042168a3ecc81f0b451f5e40e85a287371f641cd47298fae0e6a000c72900011cee39d80008e571cac0004195834e065205ec1ad0179065e0d381968687186c1a1475f8b0e1d7a345c7230d151dc60da877085b3007416c457f86b615fa3a2c1ad0e891f9e38f92a68fc306c492f415f835e057a3edc8392385032e0da80ca818b06d406240c9836a0322063c1b5018d05f60d8817c834706bc0d1419f835e067a33ac7270ce919ce39386728ce31c9c338466f8e4e19ba0a1c1b3028504f60d9813c827f06cc09f47d38c2a463a384c7230e111aee39286ba833b06bc0ce41a1835e068238ac7210e291c1e39187068e0b1c8c38247038e461c0a02dc1b300b51f460298c308f5701dc8f247a980ae34c23d2c02115051e7642787a88eaf0e6c2d192250fb51cfe3e8839a88fb0e6c3ee87da88ef066493a443985160a24855429f88fa16a423b429985320e8414f405787da212489c872500a61c8435182e700ae1d0426687270e7e1714303860907fe07f407084388e7f014c02b87338b9a1722212c5cb084a355a357c18513c510e621c8d2c890345a43ca40a38e461c8436f40578146015c89c8d168147015c2de85ab0902186c30b861d08e61c9c2d985ab227234a46918d2d1a4a346c3318459016a028c19e854d178912063d2805722721204696465980e60cf412b448180ae10e633c8d2a87e3014c39287210d410fb630d87a48797)) (q (ReplayFast.packedGroup 6 0x44e468d81e501bf0a0c6b740b385da08d402b80b300a61c9439187210b7a16ac1db83a503b611cc89c86a116720a5c371837701bd076e11a81da8f4f1c8c39085b30b5629a2176ca9b046b0bb411a88a68f0700c41fd42358f86202c05982350f862a1c89c86630e4e1c941db83a5052e2c7c3c18283166d1e0e68f867b1a551d962f187a707b9108e4c28c98846b44e405983ff00a647ec02f8d2502a6178c39283b7074a0a5c6cc9279046a1d948ba878300da232a11ac05f0e4e1c941db83a5052e49e458f40b3a272108c11a82ed114e146439187210dc602cc3e1834102a633642928d1e816702cc68d4a8780a647ea4c7c05f076e0ecc1d683a51b42343412e8d488c57318c624825d18a117ae00d83d488472b5c21185bd0b5611cc2f585e507fe178c02f87270b6635c46ae8da508b22a1c22a898e884716f42d5823508e617943158d4d164e2c84393872308462cd2315c5bd0b5608d423980570bd617941ff85e300be16cc2008b3108aa18aa598c05f0e4e1c8c1db83ad164e2cec2118bcd150e1a243148b31163a2b1a59dc727131e2a02593c05f0b7a16cc22a4b218e4e1c8c8b94a9b85da0ffc02f85bd0b6635842008c35002e454a315c3ff1642306a11ac5e505da0ffc02987270e4a1c8c39086a10c562c9c54d823517d118ae02987210e4a1a8431585e50e4e1c8c0ed913916721b8c5f483410cfe054c6954b3987fe12bc593462b8c562c663e18b18966f33ec69c4b358cfe2ed2315c3ff164e014c39087250d4213343e185e5166a0ffc25c8b3700360f54222842b0fee1ff441891950c5619fc2568d80966f1f0c2dc85b309952cd602f8ad716471f0c8ce8d7a95af017c2de85b31aae115459147a780a60edc1d983f9004a1e9a176c2ed00aa1afc56b4b2980560fe2593c05f0b7a16cc22a83d095af0bb435e87270e4616cc2d58b270a8e2b5a593c2ed0bc60ffc21a87230e4e2c9c0bf8b84964f1c9402987210d461f0c02b805f076e0ecc1d69139058608a4117801504ee075a56bc6c517d1210635f805485db017c2f282ed10822b5c3da4b2387fe017c2008c291643005c1ea4ad78bca189402f87250e420edc1d686bf04ee2b5a420c0530e4a1c84420862502fe1afc2e48b8b048a2b5a420c05700be19f43e18d7a85db17941ff82ed0e4a1c8c35e85e300a61c8442086c517da2a6c350498f931e0f5258ec1c304e5263e1db83b3131d2a963e180568bd31c8c39085e891bf08140f047d385fa04622f4c6df0dc2146419291ac85db0ffc3928723086a17a42f28aa48557007400440a385a606fa02fc72500a61c8439385d10146182402f83b70162015c1d28b1c847f19f46ca41718fc60f82051c0a318c1038e6c887c311bd028e3e9805f00a61c9439085e302e2015c30b82ab05da028c11f8b210d4644c407188d2964305c411f86170fa60bb405182ab0bc6017c02987250e4236ac351913101c508fe0b8861700be1c9c391823f0ba2192a176c0570f8616cc2d5854705da152258ec29703ce1a8a58dd139052d2a6e2d985ab095e151a0b8d13902e120be8d5882e94e70b9c16682c694d31b8436f83410a910586534842881c7038c0b041719612017a0b0c161049205c2071c7270e4a1c8c07182490d822e145c485e714e5038e39180e31636179c54d86c314d92c6e392872317da1b0c5be4b178c2e1722589c617161d2c261db83a5052d2b9e0c2808895cb0edc1d2802b00620a7256dd13923912ade89c8d1e937b08140f149bb851607824d6c02507f524ce0128058924b17442e448df8cf635e246ec7c30a91234e33d87c31b09229e3e18a5a90db2c943dc437796261c9c392872106ed1e0e58987250b7a16ac23c87831609017e02f85d100a6172430987c310da36ac33e8d8090db19e433d8d8490d7195459048418b7a16cc1db83b305b2249406b4783876e0ecc1d683a5238212ec8e441758062089a02fc05300be172c2e4817524d91c5e2c081e28797015c16b871682eb017c2e5872700a61c9430383ff00ae1c8c1db83ad02ea0f2c37a82710c1e111462a845923c50f2e02b83cb189a0a0c62843cb8796017c2e5872700a61c9430481750fa6237c02b85bd0b5611cc1db83b3075a0e9440c91c9130e2b6c69643cb80be172c39380530e4a18240ba87d311be16f42d584730fba2b6c1e5475188be11646424717930a206225dc289050631f21e5c7a90fba261c6b041eb83d61a8a143c3e104ff1d443f44193925208e20bac7d318b105963938721114d017e02985d10b921f4c02f861302e9017e02f8c66816b1844436405f8fa616f42d584730b720f2c3c1841f002e017c22f883908b2321400f80090f521f4c02b85b30b560eb41d2806d19c202d493b854d068a14a41958ae6816b1ea42e88ab680bf174402991f7108216f42dc85ab0fa611cc1e58783083e005c02b80530e4a1c8413f8d3d1a92017c57c89851902007c05a89ba80bf35243c180530e4216ac1d288d300ba017c05a816500f6261425d81fb05fa068a0b2c7270e42064c3ed8035075a0e9464080a90e2e01b41b6834510d502d63ed8727075a0e9432b86c1016a05945e2427f90820a0c2de85ab0fa611cc3ed85b907961e0c20f80530e4a1c8413f8af9009a34b435f89ba84ff0a2413f82870b7a16ac3e984730fb600d402e805f18de) (q (ReplayFast.packedGroup 6 0x32e4608810719410bb66948165846a038417387d0812b08cc04a926f0bfa059463340c98466012402987270e4a0324176809518f200c4937802502ea33e46068609050234141038a4085db012402987270e4a0edc1d980290056007c0ed82270c123412064c04900a61c9c3928723076e0ecc06480290056007c0ed82270c121c345248483148d0326119804900a61c9c39285bd0b560edc1d28095006200bc937802502ea068c06486090e1a27044548a4100fa31f460281ef91b207b6007916a812b08cc2de85ab08ea0edc1d280950536326416b88c281bf012458c80df03b635a43a38c1b0dea3404007872700a61c9430481fd00be35ac02b8d3504ba2a3206fcd1b03da2c6402b80df1a6907b668d804900a61c9c3928b191a9a076c6b486090c0e07f41ff81e10f4646ec1f184cd0e8105fe5bf8147136d050612e88c081c7132c1e940af8e4e1c8c3c540a385da31aa04bc079001102562de85ab076e0e9423c829b02c901262e685d50f7a012202ac011014501262f480490bea198c0bf85cd01c5012602a804902fe0f6c02987270e4a1c8c3908bf1179a2a8418686a107ce2e8421a84ff0d66214404a80af012e2ed2057c4870805025e0578b2680ab05fc0578b19012e015402485e90baa171439187210282342c35f8dab0dbe1b8428c832507da351c12e886d047505062f4817f0dda1d0c46940978b9a05fc2f485f50cc6038a024c17f0bd217d4029845703da117c2e680490282198c04b8c91077e2ca20a0c0490b9a115c0bf85e90baa014c0a0802b07f20efc207842500be1c9c54086290a5a29120a0c0490b9a17d40f6845f08ae05fc2ea87270e4a31e46488c9b046e0f0c2078141180901262e685f51072115c0bf85d500a61c9c391804903de19545728aa107f2103c212cc611892082460043dda4461f620a0c20902822a7a11bc05307f22b9457a40978caa025a0f6c0af163205fe39087230b8a05fc37083250bea0f7441c805f015e1b142f485d5084a097411b86df0a321ee45858785075a0edc02b827303da1c9c39285cd17c635c433188ca8f0b0eb41db805f00ae09cc05784250d8a09740f684590856188c4c28d5c8d8b015c69a84590f511096680845919fd0f762ea83ad076e017c02b8273015e16f42d584730bd217d4393872307ba2b245e686630b9a1b121eec5d5075a0edc02f805704e602bc2de85ab08e617a42fa84250c521e141df85cd07ba1b162dc8d3c884b1c8439185c502fe1b8419286df0a3217541d683b700be015c13980af0b7a16ac23985e90bea1c9c5658ac70cc617344fb8d3c82ff17541d683b700be015c13980af0b7a16ac23985e90bea0e940bf8d011a6a097458d816483db1c9c391842482ff17541d683b700be015c13985e90bea1c9c391817f08b249dc3d48cff04ba07b4212c0490caa2b4a0f6c0af0bd217d4212884117c505fe2ea83ad076e017c02b8273015e16f42d584730bd217d40bf8acb0fb6263c31486ed0f0a0f341df83c907ba2d4a0bfc5d5075a0edc02f805704e602bc2de85ab08e617a4393872302fe263c6a48ac9158e188c0b0417f80ae0edc1d983ad074a1b140bf91ad0f5207b456d45e980be02bc2fa85c50b7a16ac1db83a51ad61e9c02b847305aa34fc3da85e91b422c6c4c347b580be34fc029827d051249e464a802903ed1e9e02f8b228e87171405787c30f4d17d62e28da50cf619e46bf8da9227249c46944175876e0ecc01281748b73017c2fa8d8883df0124393872310d62c1a057c743015e097c33e80af8e421c8c2e280af0dbe07ba057c0af03df1d0c52d40af8e4a014c39086a305ce1a8426685190e86171439185b90b560e9437089b903de0c943da84f3033e0fb489c8b0919b232e43be8c7d08da01c401580ae8efb06140aa877d02111ed602987250e420c0435141ef8b8a07ba3a1c05f0e8617144f287b51b411e3e00f92668e87319c3a186630b8a279456b86630cf217346c84743954a1d0c2e289e5075a0e945098345150e10bc55e817f0e8617144f28aa518ce2aac3e1845700a61c943908d610d4244e42668d2d05061e3a55ec05f0e4e1c8c1db83ad170a2d943148abd0baa09ca543c7c3096a17143a185bd0b5611ec03883c90881284e2e2854114262a1a56bc5cd1b2921063318840839b07341644a8780ea15042204a13879212d245aca6f011120463608a128e8717144f283ad074a1fcc3a18aa506891d0e54385ab074a17143f9819f13ca017c2de83b707660eb42ea827b15a218ac16482e500361d0c00480710536031c4084743950e0e941d683b7076616cc2e287f324a217544f2805f04f62b4431582c905ca006c26280f323fa16ac0cf80230e86007c5848811916a05944088aaa95a301dc12a4aab82fe352254dc07704ad22d64eb8165155622d403e8c98950f13ac1f84a69868a0b2a4c2c7a900ae017c39387250e460edc1d6827319fe097456988cb8cfe2b42405c05f076e0eb413b88c31346319c1448c5085db19e463741db98d60bb40ed85bd0b5611cc62a8c670e4e1c94331845916422f2a1bbc66308b22e32176c0b3046a015c02f8d5700a61c9439086a305ce0f8c3f491ab2272349493c81e4846b014c39287212319076e6a680b303b6014c39287210d4213341f141db80ae34d402987250e421fa48d586a305ce) (ReplayFast.packedGroup 6 0x68427287b48f7b0e2408a81a10f6b162c25b450d8a1a14141fd426f84de09b402647a986ca1a2a3d3c07108da10fa3c5c5df0b9119be24b866e838f000c0e381f68f0b094c002800703ee170c0e9476f8b9e175c8fd47658a26143c16c47538c3a0e1c1bf8a9a8ea3161405185070a0a0b6211ac58504691d1e13e82528ae315c40c047438ada06023a0c01504420752250c4a10ce91c9e2b480a28e4b074c1b081d48e4713c408f4721842a176c0e9800303f11c3601883fc8deb01dc21f46e586b2075a362c49308f11afe35186a90a121aea356c5930e291a56228827a8c9f1784577464b824a011a315c58d096d18a629f84b686b7095c1ad82528c130a3c15f82bb03ee001c12945fd894a0b0406342358a0e08d22fbc45f08590c5e18b86ba8beb095c15b8252822b0e2408a8591034517a622f85c1885a1d4c04445bd8c3a2b4215bc2b706b60132149c0290525084e0da81b30046084a2d9cc4b0b6630fa109c015042516e60928c3a8b6706bc0d987d28b5706bc0d8833d02cd084e1098060803300640d881b323e50a4e14980a48adf06bc0d99169228e0f940f180ff020223da296c01b01e5145e0d881b301e513fe0da81af036624bc441807f120d12ee325864d06ca15bc38242b5892e0ad433a4483a37620b221ac5c70b8619443258425893a19d2211c0130ba2131459583d7096612d420d85850469100e250866e87e704241f2876f0fd10fc628283ef8b1a028a1f6c6db05950f2e29f8440877701c430c844087730c5c35d869504810ede27584b287670c8490243ad8abe4a5c8eb921f0df605e41958262815302b40548591022a0e24036819e874b114435640cb8582032a1a1c343074a17242f88674874b18c433943438c7617dc33b42ed8c9e04c20afc59102bd0b5e28b86ba85ab14fc25a42a18ada12d212fc5630ad212d2124c0f701e60c6c8f742418c2647e2024c049155108fe0248a8e846f012453b423580921b920f5c04905410596024922a814701242e0404d8776012602680a30c320124120415382fe28d208bc1491341037e3c981bc8163160c1be881a80bf1dac081404d809a007400580b100be31bc1f68c51189218ac46040958b060df43ab404d809a0252057c96101f623ba029c9a7143a051c5b1404d82ca013403683ed076e16f42d583a508f20a6c61c811701be2384405404d8b66013439187210b56014c46e86e280a70fb40a9804900a6172436e83b7075a017c13b81170b7a16cc22a80af009a037c62285250f862ada0f4c94f13b6052c4eb41db8c4625e20b2c0b1114e013204ac0950011045e02f8b23009902be3938723015e2b0c5678623159902be12c87270e46455c05740c9803a074a058c04d0f8619f412f404d8092076c0268c6080af0cac11e404d809a015c029805f0c3e1cca02ec5290771013602681eb02ca054c03681d90092076c02b80950b7a16ac1db83a508e60a5c054805d1a7a16e4064405d8092014c3938725076e0ecc304860700ba089a026c16503b2015c06f80490b7a16ac23a804d03d202c43d483cb190102c602b81d9076e0e9414a804900be1c9c391811710322c0c5838d570c4a02c20f4c0df0ea20b5c64c404d80ae05940ec83b7074a0a542de85ab08ea01240ed80df00be34f46c48be3009a268c0f441eb82ca054c0368095055507a66c6805f1b1234f41db83a519220a6c14481ea82cb44e462640b3801e1cc204ac0df0092017c02987270e4a0edc1d983ad074a02540b280b300ae076c3d48d3f239234f401486090bfa32040f4845b101502ce0b2804900a61c9c392803107e20fcc1f786070166348a0b2c04900a61c9c39282350c0e08dc024872700a61c9411a860707fe18240fe809502ca1ea211ac095009208d402b81db1a7908d611a823787de0fc211ac0950f8608d469e8d79068608fa11ac1d907e20fcc02480b381661d941db83b3004a08bc01585ab074a00bc0d18ae5046e1f245868c99010627220bac3ff07c1025611983b7075a017c13b8094819305d406f804903b6032402987270e4a1c8c39085bd0b5611cc0f5804d0fba182430381fd07fe05941f087e322ca1a0411d842d064a146412486e31a5907ae393872301622c1a0bac04903b6037c02987270e4a2f8c304860703fa0ffc0ba8d170fba472a0bac45905d9032602f8d891aae0b54024805f1a4a08cc93c8818816305843118b02812b000c024805f0b7a16ac04a8403016200c40ed84750192074c37a81e91922362416b8d8d0512268a064c049016200c40ed809500a61c9c39287210b7207ac30440b1846a02c420180950092014c393872502ea076c0648ab90b7105d611983b7074a0a5401281750192045c3e483ef0fe1045e11984bb084502c61db800300920ecc0e98117004a02c411741178092000c0e9823308060edc1d2829501be017c0ed8117044a32446c48d55009a2ad450a411780a61c9439086a1080600cc08b87d08807025400180070092014c39387250e4200a40158027003e076c06481d303ae07f458882350c0e0ffc35182e305ce100a064c04900a61c9c39283b7076616e41138608812b025400f802b00921c9c0298725000e000c06481d31622181c1ff8027005207f40eb87210d461a8417182e7099a100e20180e1197e305c0838ca888070edc1d983ad074a)))) (q (q (ReplayFast.packedGroup 6 0x62c146874481631f5413981b3124e06c44cd81b5119a06bc50580910b7606941d585b50cd20c2c1828a6d167e1e443498b7b021e124438483b302fe2d742af850101611f5613981af141606c41d585b50e3627d2334c273146a28cc33481b3124e06c44cd81b5119a06bc50580910b760ec40d283ab0b6a0ed41cd92350faa205494b879d16ba26dc536803f0e121aec0bf85e30bfe157c246820d16f606dc312827b157526de1398a35146619a44db4a35835e282c0d8837d06ea043c3498b3e946706c4139899b035e282c1d585b506ae27d6384817e936f06cc49381b5119a16ec0d2839b102a0ecc5ae48158e921f0a334c1b5119a0aa41568a6d0f222dea139c091036a06bc0d281b1159219a40a3834b114209cc2cb859f09f214042818a2f143228cc1968691021e1f144da847d05520ab44e68815146126d62dd81af06160ecc4e647c590e21bda196c1af03620dac1b889fd0d26043a139c1af0cd2051c0da88a106962b241d881a503620eac13989cd007e0aa4185832d021e1be4518871f092221bc1b589fd0d2628cc2f392b3017e0334068875d13ea1e743e281b705c921be18582a9007e0e6c378c749017d0cb6564830b036a06bc0a388a1055200fc1a581a50b7e0ed438c837107361d2405f8491065909ce0d78669028e06d44508ac9012206940d883ab0b6a1bc41398391060a0c3c4fe8a330f2228c42488693021e1a5c517857d0dee21bc4118709159509ce3348147035e02440d8827306d60dc44fe810f10aa28d40d78693146619fc05b47cb8b5a0ed41d187ca90ab0eac2da87088f971c5414b861b0dcd1be62df83b50ce509ce3348147036a06bc45085bf076a09cc156832d8ce628c2139c669028e1bc40da81af11420d2c56485bb034a0e6c3a487c3143209cc1d98a3284e719a40a381af159206d445081a50de20d2c1cd87490f86286440a8a310e7e1f2c23e8867075616d438486690696051c04881af03620eac1da8acb146a123437c86890c4a27d40f481c304e608cc19648158b7e0ed430186768f87010424780be8de306bc38f871d14621e4451946eb8c321722334c1b1075616d43348709136d19a60d781b112c60dbc0da8895159216fc1a686eb136a19a42f188150a060c3c38d81a508fa215433f86b48cd30c3c281871b036206d444a81a50b7e0ed433b89b3055a11f442a86b310ce06c41da85bf0cee26cc04881af0bca269437886690df61a1c2ad89af077a014a378c86710aa0244378867f0df11bc628186f10f85205615282ad12ee2a5c4d947c785961a7425b46eb8dd62b242dd83b10f8e1b8c35d80911b3e06c40da8895102a26cc312897715ae30cc020803f134a18144b74ad7883a06d41d583b5036601a4112827a902b06c40da889503661e442ff896f00d200fc61947c7869a1c6c0d781b112c60dbc0da8895159206942df83b50d26263407d83050ce626cc156873f05d71f1c17547d9855a12443ab44d78fb2205426b4ad3835e06c40a6814b0d9225a2568c1b5035e22641568a0c959f06bc0d88a0f0292267a08bc1af0362045a476c1af036206cc476814911fd024635e85ad07461c540484acd936a051c5194acb828e157c51a4ac9835e06c40d98909028e23c21eec71d061e140c1ee86b28f2316fc1da86010ced02460d781b1021e16d41d586bd0e0e2b1c5618090832f03ec1828791032d2b1e0d781b10d9e1b0c0a94ac3835e06c43608117822e284255ec5ad0b7e01bc03b847895730bfc16547f5871a1fd2157c2af04f52ade19982c8956b0c6c0748aab8a22050a554c2890cb913ee27d86870d6105660ac8aa58ace494237ac61d0de92a3e18e86ba8b83117c14585c0951b0fec24a83fc9517466c11d4a87830a040a540c6130dd122d645a823c94ef1104249844294b71c141af8a4985be0b22523c01707a529162b18454902f205c3ca4497892e19d24d6c40f1359290622f91b8942b200421649f7867a16f24f2c0150ddd276e16489d786220b2a4e4c6191515017622c805d22890fc6249825f096e0fc425a49c1897e48324dcc33b13470bec165498f874a161c22049878bae1cca4c2c67d1abd25e633d8c68925f19f46364913836a06bc1da83a30156029c01482968fa706bc0d9802d0fa523de33c8c6c91c3244c07e89c891bb307c2008d7691a706d40d9801700c1232e0da81af118700ac23680a691530ffc03148a7a36206f2435c4e7096521061d883b50462008c11442ed871e0e44176817a832b160c1be8194907321a437b482d86ae1be240cc3b107564a2a372c1b5036607f401f806917fd16ce36c871484d3005c5ff83a3076a0ec41d5801d23fe16cc0fe820304d2312a2d9c01717fe006c61d86e5024a16ca3a5c07d186d16ce00181b3035e30fc08c82e700161c5c2d946e5802e2ffc005874a84d30e8c1da83b1075600748ff801b03b2000c134820918be176c17f81f884d330ec0d98913024a16ca110c319062207e2056c5c70b86088402682690dca0952055c0ab000e02b223bc06d033211dc405c1670ace06023f8c413004a0fe23b8c06100ce128c3b847dd858e09e61ac82ca84eb09d41d482788fb7116c42541cf875e0e9c18881d5039e174c13b47d1861e140c09992b101791f2618982b103ce08ba3e1c30f0d611ef601081208f6b1ef416591ed0706) (ReplayFast.packedGroup 6 0xec41d582e5036e0ef41328b5d102a1efa0bfc1b5119a05ec55d82a502fe2dec38d81730366249c13985bb0762069435d8a350e1e17fc5368b5d061620541cd418f836a23340bd8abb054a05fc5bd81b3124e16ec1d88b63031e1f5435d870f0bfe1b94536418f836a2334245817b15760a940b981b3124e06bc505827307620eac3448503061e2cb40c780cd05ca06dc90c418f8abe1c6c40e818f104905ee0b981b5119a06cc49381af141609cc04885bb07620eac1ca81530e36157c0c8839905520ab45368b7b0e1e19043ea8b630d12140c2458b2d03860b94066817b104a1e1c0c492bd026106461ca81530abe06d446681af1416024431085ad0b7e05fc5bd864116c6122c0c88b47100a02ec224807b00fe0d3a0c8c1b5119a02441ca815302fe2dec3208b630c7605cc0d9892707620eac2df83b50f12064495f80cd165a0b940e5834307a905fe2af871b02e606d446681b3124e06bc5058273012218842dd83b1034a06c40bf84910faa1aec51a85e30fce211442386110e9211f4416830514da1f0c1d9869316ba043c28085830ff50e560b981b3124e02441d585b50c7e18d4323870516f62d8c2ae83950f1205ec06680d316e216d42dd84cb0f8e1ba21cac1b5119a124415680910c4216b42df8b47100a18443a284490cca01ec22f834f884211e45b3417384e602441ca839706a60d3c0b9835715762cb45bf863f16f6262c0da88cd092206cc49380910c4216ec05f92b30e92140c42287d50356178c547498b9576024431a8b2d036a23340d9892707620ed401a803f008229b45ae81c3247e08c20bbc2ad092205da46bc1b1036a22544cd827301220a9415689770c7e2152413c491104e1f9a42ac1af036226cc0a38a30905b00fc05f47d584e61f545be415384e606bc0d8815290370ed41d1825504a201bc14e481184d609423eac1af03622b323e1c273035e06c459f89f90292262a3cec0910c261b9c2ef86438c26190a379c27d01551b260da81af1442235c03e8b008cd3453c214416188be0a240b044fd89fa1b243618a3689fb20445054091812209ce0d781b102d6310a0d4c02b014902c608e896112aa03fc6668ccb0cc6331a048c273036202c40d4814d036a06bc0a5888d0df22594248871f0366239404883ab0b6a1c244b485530cd2043c37183711b3e188c4ad868d09fa14044af86b1877a2562346c1a5103519a60d880b1035205340d7814b0b6a0eac3848969069a154c13981b5111a1be44b284910e3e02442d681a50b7e0e8c38a86550dce1f5c30c92970df6188c22a895a8cab06c40d781b311ca13e428189610d22259a139c0b1035205340d881af029616b41d585b5074615d42bc851f0a3a15dc4b0810f0d1a25720d4c1b5035e16fc1da8273113206a42488673141906a62df83b50ce602c44768655159e140c0d281af036209cc4ab85550cd21ac408785791046214c18786b3035e06d41398899016223b40d889570caa2b3c28186690aaa0694358810f0af228344118091075616d438481af0362043c08b86e30352198c6d346b1816223b432a8acf0a060c3c33481af036209cc4ab8555034a0eac2da86f31046214c35887090cfe045a3c8c28d017d1bce05881af04e615d428f851d0aee282450285ad075616d41d1868d8e2a1a3435ac5ad0b7e11cc2738d628d1b186438486e68cab19a40d78273016206c437986550d1a15d42bc8a090d22043a334c1af04e60eac2da871b0cd119560d78273036202c447685bb076213e42808a0914021a4408786bb0d6a2b440d78a0d0de606d444c85ad075616fc1da83a30bc618144e3803f061602fc3ae87490f3a2114105820d0cce07640db86570caa277c502829707ce11cc13d85bc8d6b16fc1da86b48de706bc0da88990b7e0ed4248848f141a280435ac5ff0ced1a3605881af036209cc4ab8555036a226447681a50b7e0ed441185a310ca1eb4146868d141a19dc3c885ff138e280415487c28d1b02c40d781b104e6255c2aa81b5113223b404885bb07620eac2da82ad0d6a1c2435d81170bc612343118625140607a43468a070f860ef4500468d835e06d444c83ab076a1a344f7827b036e070c4e3803f0616083235ac1af0362255c1d585b5105a19a63848a1084e70eac2da8709036a06c4058814911221be44ce8491055a06bc334810f0e3209cc2bd88ed0122069408b86e30aa6367c6d386250cc625d46c987d5159e0c3c281875710461bcc42986b48fab06d40d8889115ae30cc020803f132218144b64669836202c40a485bf076a19a4339899c8cd309cc05881490b5a06c41d585b507461c543ea8acf0cd202c44768503061e06d40d8814911221244156871f04e615ec0d283ab0b6a0ed41ee87570bce25b438481170dce496c1a8861b163a26223eac1b5036205244488491055a1c7c2bd88ed035e06941d585b503661a4c348898b023a266407d8305199613e43848cd1152a045a334c5530e122682139c1b5036202c40a4889111da06bc1c9837d0316061c1bc8375021e25f44c586f90d26267456784910fa200fc4b6885503ce1f2a058c2730b7e0ed4058867316f502c60d98273124e02c45be87d50362266c0da88cd035e282c0d283ab0b6a27d40bfc2ad061e0d5c0bf818f031a0e6c3a4874482ff0d5c2af8491055a140c18787570b46)) (q (ReplayFast.packedGroup 6 0x188405c83b3031a06d40d888ed112226740a98990831b0ec42dd80530d76178c13980910c4206d40d781b10366053444688e512ca25640a9c2ad028f12443f3804102631bc442240d3835e06c4567814d12cd02e62dd83b1036202e4387899e8173014c13985bb076206bc0d8814d0e1e259a029c2730b760ec40da81b10172266c44a805305520ab44b7885501a61c3c3ea40d3812202e402982730362266c0da8895055a21540a382a512ee18ec3188399035e258c0d988f10a06034c09980fb01fa263409889b081a702e402988d702a606c40da8895054a25dc048827313360ab442a8641134e156c1cb86210ee64a5c06986fa82ff06140c68b570265051e0d881b5112a0aa44b781b311e216fc1da8041031e2692029c091036202e4029814700f606bc4b181b5112a01f44c0807f135605fc0c8c5ad0b7e0ed41d187f50e2a0a6c23c86430c262af4220414780a60eac2da81470d7a1c120a3c1b3036202e44788053036a22540a3803f12de01044d28035012216ec1d885bf076a05cc309923f0313107c11782310bc22c3a0b9c3ab0b6a1c120a3c1b1036a02e444a8147017a1d644348749133606bc4b1836f036623c413981730faa1f4407d80fd031226344d886f70d3a043a0b9c053036202e44cd81af12c60dbc04881a502e6065c1cd834912ee18d4322819102fd065e0d880b9133609cc04881af0e3e1c645fe8855021e184c31b81918d1e17220b9c1b3036202e44788305131a1a4c0bf4053828e06c405c899b04e606bc4b1836f036a22540a981730b2a156c2ab8053135e034c0cb810f05da064405e88390eb106460d981b111e206d40c8889485db06c405c81af12c606d444a807d130201ec1398197021e05cc06985951336054c1a6871b06de06cc47881a5076a0e8c37b887108fa0c2c182896f249a26320cbc1b1035e09cc0a981730ab6014c05c8963036a22542d683a3032e01f44c087cb0f3a1c520cbc0b90362054c0b98557135e06bc139855b00a616544cd834d0e36051c4b1836f036623c40da8895034a065c4c686930faa0c3c3948b47017a064602083bd134905ce0a9817301a71af42d683a3035e06c413981530172034c4cd4173836202e44cd834d0e3606bc4b1836f036623c413980910c42069437d885b10ce21a423e8305061e26343ea8693021e160c37b4147836202e44cd81af12c60dbc0d988f1036a225413980910c4216ec0d285a10b3a122c248805310aa190431e815324b6051c37d886708fa0c2c182830f12de26343ea8601062d051e13985ad035e06c41d186bd01a71b0c05dc715021d02e613980910c4206d40d780d31592051c450819117f205cc1c8832906da0cb43ea85030176054c565848d10c2218c43392bd168e0bb409a87910266033c242875501710bb613980d3028e06bc0da88a1159206445fc81730122188419480bb1596054c2468865102a2864431861106da279c1b589fd006a00fc4e687c90bc6180c3f38854817709cc0698ac9028e06445fc8173065a1f5428181af03620dc4087836d13ce0dac4fe8327036a22841a580910c4216b40d285bf05da2154248834303d2191c3228a1d0aba0e544228749100e208c05d844908ba01ec210847914410e560da81af114212442d683b5074606ac2f389cd069f1c540f3869b23f60a5a1a1c49104c61efc90f8749107a02fc0d58035007e178c3e489cc85db16b42df83b5074618dc33a87150bae47ec6274191836a06bc13980d3028e228404885ad03620e8c15282ad03d22154318863f0322072e3738714832306d40d7827301a6051c45082ad10aa02440d882a503d218fc0a986e309fa31b20b9c1af04e6034c0a3834b159206940d883ab0b6a05cc2cb84f90a06140451787d514321a444da810f08fa1f1435e8705158d05ce0d7827301a6051c56480910c4206c40b98305061e27f43ea8693021e05fc0a98acb158e123442d88690dee15f434b8a2e82ff02441d585b502f72a043824173836a06bc13980d3028e22841a58ac9034a06c43949235073620143088815143205ec437817302fe1d5c2ae855900a60ef4515417f84e6034c0a381af139a286404886210b7e0ed40bf866510aa063e301867482ff165403d81af04e6034c0a380910c4216b40d885bf0746118c510847908f6108430a83e707d228bc2be810f0e2a1b9c3218449143905ce0d280d3069648d40bd81b5035e09cc0a38173114105ee0da81af04e6034c0a388a10696024431081b10916124402988550c7a19040a983ad03d105ce3948b470175042e2eb824081a731a40d98927012216ec1d585b502fe2dfc38280d3060a0c3c3e183b90fa9034e04883ab0b6a05fc5bf87050c2606cc49385bb021603340698b710996174416584b702631a7c2e4410b836a23340bd8abb054a05cc0d9892704e60694098859f0b36140c08587d509ee28d41cd4131836a23340bd8abb0366249c13981af03621dd45ae81310aba156402983bd16e104c60da88cd0366249c0bd8abb0eea2d741528173035e282c13985bb034a042c57d878709ee00fc95e8a6d02620ecc0c387d50e3a0e6a0bfc1b5119a05ec55d82a50366249c0d78a0b04e6157c0bf87d50a060c3c0c780cd103a061c176418f82fe1f543438b710d122cb40d98927031e06d4466817b15760a940b980910c42) (q (ReplayFast.packedGroup 6 0xc3c0da888d0e3a02440d280d30aa2256c31e864712ca07a415683492425034e048827300a602540a5814d01760dc42bc86cf017206bc0d981b111ca140c38e868c817706c40da81af111a122c248895b0c7a259204ac0b904e6014c476830f0a061c7404881b5034a06c4069857b0292224409a899d055a124404a89750176051c2a98551022e191c4c940bb8362014c13980d3029202544ba81b5112204d44ce857b017223b4281871d012218842dd83b1034a16fc1da8035007e01044b689910176045c31a86471326154441385e3031102ee029827301a605240d888ed036a224401f896d006a02544ba8135133a1244156857b01720c3c281871d012218841d881a5076a154c41385a30176178c23e823106a2070c4c440958362014c13980d3029223b404a85510a9e265c0bf809104e6014c04a8553022e034c0a481b10aa2264c31983ab0b6a1c142a78997036a224409a899d017218840bd807b00fa01fc4be899503221ba20bfc1b102fe264a0bdc1b50362224424882ad017a1d2442287e70bca05ea0bfc1b503622244020817b877a264204ac1b50362014c13980d30292224409a899d09220ab42bd80b911da0c3c281871d012218842dd83b1034a0eac2df85b5076a05ec41385a312da178c2f2828d1322025408b87050c2605fc01a818882ff05fc05e40bb817209cc02988ed0a0606d40d880d30292224409a899d09221c742bd81a50b460a340488621104e178c187817b12da0ab40c5837906ea02f44be87c3006a1f2204ac0b90a060694029857b0e3a208c432830f04e6024431085ad035e06c41d183550df6025435e80ba826b06c4029827301a605242bd80b911da140c38e80910c4216b40d781a50746063409a87fb10462014432844b132618f40c78187022d063e0c686210362190431e925b0df6045a09ac05304e6034c0a481b1026a25b40da8891091e26443018130826b02441398053029206340da81b1112215ec05c88ed061e140c38e85ad035e06941d1817b0916264c31e8117026a061e35e86c1017504d60a481b1036a22440d288ed0af606340bd848b132618f408b864124b600fc1548621026a1bec0c38861257a04ca0c6c1b10aa6154408b863d132505ee01f82a9028f05fc2d1828d017904d60da81b1112218840d2859d0916264c320863d24b6045c23e88670df5034e1398053012206d40d781b11132034c087817b031a122c2488a03141a18f43718c6c81a706bc06989c7036a226405c805304e602442d683a3026a122c2488a03141a1c54317863d0dcd04d647681af036a226401f82a90362255c2aa85030e3a18840d283ab0b6a1e4443388470b46148424681170e0a04bc506810b026104be2f387e681a706bc0da889904e602440d885bf076a034c56882a503d21904501848b02f604bc33a40d380a606bc0d889570aaa06d444c80b904e623b418785030e3a024431081a501a6043c2bc81351402051c0c6817b091612442428a03141a2814320863d056a07a408b89df06a61bec1bd8ac082f709cc02981af0362043c0c6857912ae155405c88ed0a061c740488621034a0eac2da882310ca12340bd8116831b0eac2da86bd0e0a2b0a0a3c1af036a22640d285e30c06051a09ac041091e1e442d140d380a606bc0d889570aaa06d444c80b904e623b4281871d012218840d280d3026a178c0978147904e2832097c5ad074604ba09ac1af036a22642df83b5026a19d450641358b5a0ec40d283b5074612442d187910e2a00d4309822f0462177c58740d3835e09cc02980b9012216b41d883b50746147c28e85770aea281450480d30e2a1ad434e86990c261b9c5878643045221041dd819103f504c62df83b50ce9034e0d785990c4216b41d185e301a606ac506812f8be6090438a40d38bc623b41878503107e488c35940b980a609cc04886210b760ec40da81af036602e40a4814b113223fc50780d307661aec3878a010bc62834568814681a7014c13980b9029206bc0a589c704e6014c05c814b036606bc0a488ff036a226401f82a9141e024431085bb07621aec06980bf035e06d444c83b10b761aec06985e3036623fc01f82a90eba1d243f78845035628342ff81351401034e248848f141a17fc50040b980a609cc04886210b760ec40da81b101a61aec05c813111da2244097818d0922123c4ce85ff132106360da81b1112225b401f82a9031a02f2097c1b5036222444b6803f05520c2c0d78957076216ec35d85e30c4206941d5807b030a01f403f818b12fa26540c7899d0e3e1f9c0bb8845108e48b4954812f041a03340db82cf05ca26220c7c5d70b5a06d42df83b5074606cc2ff8069053a11ec60484f10f0506360da81b1112225b401f82a9076216ec35d85e30eba1d243f78845035626742ff8991026b14042034131876216ec02986bb0bc609cc0da81af03620eac0d9814d111a23944a6830b055200fc09889650bfe01a44ac8c2b185e140424781530f5a083410581b7031a02f43ae92bd026a033416982e512a506360ec81af03620ed41d1807b05160a744a84153836206d40d7888d091e06cc47285010b5a16fc3a487cf017a101403d83db08c211ec4ae4131835e06cc0d8827300a6053447281b5111a00fc15480910c42124409887e6817309cc02980d3076216ec35d85e30122) (ReplayFast.packedGroup 6 0xd7e36a835e872b136c28684b286bf0d7c3824393888629dc1f7438f871e27cc07d892087230c5409f438f820203fc47d437b836606c40784379871a1c521b7c52508550db619086ba86d717e4353435585fe0b1a1a8c28311bd0d3e1959142869b15842b4844086970cfc164434984b21d1a149c53f05260d1e1f8844286871584051432d94ae12da194c02508260fea193c525230d0c8e19e82c8863f13c401783fa861708d422141ad85062b62056c015015905de0d6817685e714043ba40e38926038a0e7c313039d0bb6228898e85af11fc223422d8c2e20420afc5d102bd08ae11683af04550b3e20c89c0855301c446142938c320f2a139c5cf0e41098e0378292841b009425e41738c3a05ca08bc02d022d02561c280948417143c54741e980e2232a0e5c5d90fe106ae2f08782832f01cc2d541918a260eca0c7c32305ad032e25280ca831b187454d41898baa2bc20c3c02d05e505fe0e9800504a905ee18f813e82e701dc220415f88a214aa0a9c2c7028f0b2c1ac82e481c716c42db849501c504d6230828b0cb504ce00381370f4a057c08c41318516462c32f812f94aa1e7a08bc5df1145043e18082c681a7159438240b18b8e170c22683d5092a10fa04ac6db0b121c52048c70904821c1201ac053035e06c44b18095035e06c432a8091016225a438d8553036a22344ae8485034a15dc2d1877b006a259c2df83b501a6043c3398964821f06bc0d88655016225a438d81b5111a257424281a50b460a3415680be81a706bc0d981b111ca0c3c04880b112d21c6c2a98655036a223424281a50aee1f5c401882310a601044ac84fb12be0ef4223895a817b16ec1d885bf076a08bc386841e806b19540d781b3036223940da888d0b760ec42df83b50d261a444aa8961060a03fc0998035007e01044a689590c0a107c11780bb8bba1c32058c3ab0b6a1b4c3834095836206d40d7888d00a6258c04886f912ca12440d988e50b5a06941d187150db21b4c4b48553012a172434786990d36259c4b08955023a15d407f8ccd07ba198c6654095835e06c44b180530b5a0e8c38a86d312d2154c36c80910df2259432a81b311ca0254058896701a6361c05e86230176256c1df895881a706bc0d8805312c6024437c89650b5a0e8c38a86d90da625a42a980950162259c0da888d09221c7c32a81a50b7e17944ac80d310a6208c2ba896107ce11ec5628071077e1102069c1af036606c4472830f09f60f0c4af40b1835e06cc0d888e50d261a440584095836206d40d7888d09220ab432a81b311ca178c04a8959008202ec05e89670d261a442fd8955023a258403480ff181102f618786b2817706c40da81af111a06cc472804109220ab442888530c22054c33340958bc606bc0d981b111ca06d444685ad034a16fc91f85f9129a259c185803f07ba1acc2ba885112c22d1c1f380bd00f611ea048c1af036206d4446809109161244247895b12ca256431c862f026217c42e44091835e06c42d683a30e2a1b4c4b485530e36184c32a81a5012a211441185750122258204ac1af036216b41d187150da625a42a9871b0c261af43108655034a02544b085751046219437d835506a2253c4a980bb12ca18ec0868130817706c40da81af111a16ec1d881a5076a209c2f186bb12ce04bc4a681c3058608a405cc5df0d4d025630980918d322492029c5ad035e06c41d1809104e6034c08780530e2a184c3734053835e06c413980d3021e014c04a814d0296024408b80bb0aea258434c851f0b32165405c81b311ca0c3c0da888d0e3a18840d281730c26190c2e4895b0c8a07a462b84490b7a202462783270269045e1d585b50d7a1c1456940bb835e06c413980d3021e02e40298095029606cc0a688e50a0606d4446871d012218842d681a50746045c1c7836b12aa051c05d89690df62194411848b0922256c4b2862f039502ee04880b90e3a09cc0298095029605340d781b3036223942818117071e034c087836b12aa0db44a8814702f61f041938393036a223431085ad034a0ed41d180bb0ff6184413181e90c7e19144b2812f069e25320a3c1af0362154c2a8896912b616b41d187150d36190a08bc1af036209cc05c8053012a052c0d9814d11ca0c3c28181b5111a1c740488621034a045c0a381e9069205ec2a985510a9e25a44ad895f0c7a25940bb85e50d6105ee4338621035e06940d885a30df602ec4b44147836206d40d7888d034a051c2d1848b0922256c3208964828f06bc0d88146822f02e41398053012a052c0d781b303620534472830f036a223438e8091034a04d40f48117028f154c2a889690c8e256a08bc273036206bc0298095029a069405c871d029606d444681b311ca0c3c09a81e90a06024431083b1076a045c4b480bb0ff6184431a863f0c8a25941568827025e1d5c2f1894d068e254c0e185c90bbe08a209ac349054a11f208bc0b904e6014c04a814b035e06cc0d8814d11ca0c3c28181b5111a1c740488621034a0d3437d847d10ca0ab4152882312ca07a4245864112b5034e05c827300a602540a581af036606c40a688e5061e140c0da888d0e3a024431081a50d9e15e41b880d312d2154c1a686fb10ca219c411847d09161244152895b12ca19040f440d3812a0dc402985790d9e02e4139814b035e06cc0d8814d11ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3423140bd876a0eac2ee80bd12ae184c13b40bd8bba16b42df807b08f2254c0d781b10b6a0e8c38a896709ce0fd41fe86a90d4212dc0038003004a15344ab81670b8a0b0c0ea86050179259e1d185ad0e2a254c2df807b08f217741da83b1035e06c41d585b50a8e014c1a2827702d2174c002800707f2259c16188cd03a9259e2d685bf00f611e42ee83f912a62394351496584ee25663098b0e92af254c1d583b5161e09da4aac5ad0b6a15241a0854692a30ec41d583b5074625424a9c3ab076a09c24a8c28905164722407c1b50366246c45d803f14a11b260da81af101e1b224a7c45908be320a436c86d04711a561d583b50d29253623083e4924f0ec41d583b5074647fa492ccf30cfa339a47fc5d70c1523ee104820719ed1dde0da81af0eed23c62ee85c89173347469b871d1af91dde4f087771172020c44d4777836a06bc3bb48ed814a02ac01584728993131c26480a28e4700bc39147fb8b9e1fea472c76503221034547883291b3007c57948d7870a0d12466c40f081a08ba465c5690995230e16d82c68573175400e821d057201a2453c5cf043e0ae209fc83d027d09e617f827906a90f2e2ef83ca8e07177c17f88a28ad71c0c38485310ad612d2451c1f9056207ea41ec50b0a2212ca284c51110790e2689b868b033b1424547411f8712047c0ce48a186ca1c1244cc021023122562e981d282af055c0d048918b86171c32446458c8a1c22437c5d503a5219e037833d0cb20b24024825490cb1c54350486384ce08740e942b98572074a076c2c3096e12d4076816b02da01b408a486182d6216e1b1874290a70c544294855850607821d6c3110a3a0eb48ed42dd85e20b7416348538a162eda428c10714ea0b9c3b382c7059a0372423c5cd082a182a422c5610b12028a41fc00f040646ca41ec0e9027d20e630e8077066e482a419c01d24910e4e27184b683e70bdc0f9434d869a0e4a416c0770c3a094a413c3010d511f361db84eb0602043c3de8ab502391e163208a96838f0a3c0e3468b85fe177c35446118c221f320e3c20f04ce1a2c2e385c5038d1a2e133828f0f090376092800d01b91106326864906ce1a2a1a3c5c7068e11021c9c505072520962008ae8904715842828585014508d61eb83d9046a12d240ec58701451c9e1eb83d50a0a1c9a293c52709bd205e33e8f7a902b19ec7bb481184ba3b5a406c67b1e1d0d2610188d90692078238fc1830111027e04f816e81d703ac2b840ad843a02b20bbc71f02ed192e006864a8527186414940938bbe024a208c5dd0821147630d851c85db18541764809802e20ca358c0750d61167603a859c86531764194431f8bba0c7a403c02b15e520161418f7683a3001c21f41c783a2071c0e947fb844a00540ea47c580de0952185c07108da00ac18547bf8f7e1f123bcd2330ef20f823fac4590a291f168b4914707c21f140f046b18c321ac22cec6190b391fc633d90e08fab12743ea47ef8c1a1f5615f86728afb1e643d1857c8fa3175c18347cf88be14523e5d1890e551f1e292842c84cb4aac13247c583fa2b8a3e1c06700c61f0615e82288f7f198432e47ad84b219322c0c58123151e762c08a5282ab06140aa46238a3a476c12c827d0c451e4633d90d08afb08142be478985061bc23c3c58f0e291e0e0c287758eea03923bdc2e702390c2e1fc830b07f9137e0c284df01c91a1e34386a08eeb1dac084474785061ce43d187b90e8d0c2e0f4846d06161e9a3b9c67b1cbd1d7633e867b1f911d5e33d8fc68e930a0c3a3c239145207823a2c67d214d12962528fc2891b12348924729a1ba19e486d472188be1b4a38ed1af22851c6e10286c08e1f170c27886a68e1b0a2c04447078ff209f48af46fb899a042237cc28911691bc612e82388da70a243aa46cf902e29c2361c28904791b062c089ba88e311c423480a28d6b082453846b388be43f2358c54508811a4633d903a8d1f19ec7b1468d84ba1a261448a9c89bf1e040aa441189be10441fd46878d4e0e2c356466789be0fea332c20703c119562a7901e8c8f116c8dc46438cf6445218bc6a9062e1a8231fc45b22fd18f6331812e8c77133441446398516278a304c5c50b861824338463790022b5231ac5d50ba23aca319c5cb1e0918c62e68f048c5f173477b4623840a229c46f46018cf63a3a2ffc67b1e0917e633d8e788b57174474545a388c2168614587548b3f11841448185116916762a284428b37097454545998e721ee451c459788c2212a2cac25d147115f60de834911bd15ee16991668aef07f403045758cf641ba0fbc1f703f60c4c118448387c2120c53845598cf63ff22abc67b1c51155633d908c8aa719ec87b454f8cf64092290c67b212d0a1e200828708fd147619f82548a2b14948dc45038cf637c227ec67b1c0113ee33d8e3089f319ec7f1417b82f6019225ec4d3108504ee09d8060825f197409788de894b19e47e0448d8cf2448a049c2ff0125121617f86a688ff004420082090c9511f626983e488c70a0c54e445d901a12b2225c4d307c5112679c867b1e6904ee09d813f0a2a0192223c04d248216ec27944058602047a1f8c5c5066e0b2c1c3825687df110c21f85850ac6152a1eec31b0a1647ba1e5c2ff03e90ee6172833f13ad0ece180927c875b0e1c024439989da11e21cbc5c30729) (ReplayFast.packedGroup 6 0x74c8fd826b08aa0a9c322c4f3095e1a644e442a7836a06cc44184d30c5223720e6c61b10fa2ffc0da81af04c60ec41d585b5076a089c11782a712460cfc28e86450d260bcc13587090dc21a6c0e685c88d2706bc0d988e08c8b06d40d988d1125600fc53c42a78c360eac2da880f0d3e1a7419f851d23f6191437042278c36261a048c5d70c3621f40da81af04c60ec41d585bf0b6a0ed419f876f0482089c04886730dc21a4c153487d8b7616fc4c3841e901f0cfc16547d397fe06d40d782631a2a476c13e87d30f46078410382031aa61dbc67e47d392962964653801919f91dee222818888670b9c38b411d835e1f341d883ab076a0e8c5518301023a0b2c19f892e848f469c0f2416188be1f1a08ec7d3048e0474029832503660c040b08723004e30dc6298c4b18ae10cc62746e5835e06c44b24501801a1d1a219c45b050246d43bd87b285e70bcc47d8d20848f0584003811d00a60e8c1d581af036205a41a28619005e16fc12384430b5a11ea187cd1512fe303a186c1b5035e0bcc1868193115601fc4e1419392a2064a186c1b5035e203c457807d13950bce10182071a05091e0da81af076a0e8c03882470fa60a5a08ec1b5035e0ed41d187d3131e04740388297048d04760d781b305e61334180811c85e70bcc001816085e71f4c62581b3035e0bcc1738899023a13c461b82cb064a0c346098c15061e254c1f2430f8fc645948da430d836606bc17982e7023a13c4629898f05e630dc18683e507c611841ff84010866362a186c2e705960c943f19165236a313a179c7d3131e06bc0d98301021e1c8c44c8c37076a0e8c14a85bb0b7e0bcc20f8987086e0c32179c3b507460a541d88433045e0bcc1ea842f061b0c344a881931a4d0c360da81af116d0bce46285bb076206c41d583b5036617442ea82770d760b9406680f307920c3417989190dca292a186c1b5036206cc45988c7111e21f446488ad06a615740228501061e2bea179c1af036601f44e289d511fa27fc18682f28867175c2e6843307a923160da81af118a2b7c03e89fa886710cc399498f8b5a16d44c785490766151a4cac7f91002451c4c9c73d1323294c8e391b4931f06bc3e6497592ea46d2328c5d10ca114b60d881b3098a14b24c6c0111095109e22d882922f6109a4c5c451091126262ed873292ff1004690497b801e080c8b6495392a6300a4b6cc030802323a4a9c461185522a6206920c8c0b01d40b34175836a06cc00b806100c610740ba41db899a210a0d4c1db12f505860d781b312d902f64bf80bd12a616b42df83b5074611cc0d4829b02c208541e541619316000c1da83a30b5a16fc4bf847303520a6c4a980bd042609642dd841f131a26242ea83d5088a22a40b08604915330644548d4a931b16fc4bf85ad08e606a461b498b876a0e8c2d685bf12fe11cc0d4829b017a177c8f846059ab230ac3028d8a93130ed41d185ad0b7e25fc23981a90536254c05e8213182634bc3028d3a86ef16fc1da86750b76107c2d68473190e300c6478c971926320c2008376835302f42ef8953036a06bc1d583b5005206a4053497f817a00c42ef895305fe07e40e18354924706bc0d9897f12462404080892a92ff25fc5a080fd13f525fe07f80fb142d25f6036927292cb01b40b4491b9832049465548d58b5a16fc23a81b5035e0ed41d1829b1312287c46a807d15fd22ee6398c03020e31c2454c6051acd1dde10a85db03e918162dd85ad0b7e0f6c2008475083e1dda231c473052e02aa0d4c06d12ca06a205ec953003202f21b9c1fd03860dca0bac3b1036a0ed40d981fd045e22a407041198682150c02940bd82ea02f412c811883270a046a04119800e118c0d781b30c0a046c08c84cd1a3234446938d15105225440c94605836a06bc2d685bf08e60ed41d182970156001c231898912fa25fc3028007000a06d40d781b30472246c45d89e30f6645a41f083e507fe010407e8063181125fe1da83a3052e06c40d98d590872329c4bf891b019e1a224c4c9811a96253c6ac498188b611846b6497d876a0e8c14b85ad0b7e11cc0d781b1036634cc6a08d2f1976329422d895112fe246c4f180cf01fa212a08cc1af0366046408d82e7099a25dc6a081351a5d25de51c8975a292294a231c1b5035e16b42df8473076a0e8c14b80ab18f6325c2318c7e92df325c63f81ad18f525b6180811892cf0eac2da86d50e091dee0d781b322d2451c1f281e5099a1dea302c281189505d662785ad0b7e02f42398913076a0e8c14b82590c0a31944a78c37076a0e8c14b81b50366254411c891b11761ecc8b491471896314c0f081750dc918162d685bf08e635b40da81af036206cc6a58d19190e1184145859912fe246c45d89e3149e033c01b80fb195630640408cc0817b0eac1da80bd04ed15de33d8d44817b254c05e8605035316b41d585b50746259a05ec577017a06a24abc4cb07b122de57088b700fe27720d4c1b5035e0ed41d18297192e01b40d4457792a616b41d585b5076a0e8c4ab857700da09dc2ee8b0f0c26259e1a2854d00a5181630985dd161d15de12c80bd12a60064302857692af096405e8953003218141da83a3052e06d40d780a50aef31fc63d846398e20a0c11c87b3228e1ee40da81b31296118c42a8c03001615da302c0250056300c63f8c7b18e2)) (q (ReplayFast.packedGroup 6 0x2a8454f812b025a02da0a7ca7b07c104060da81af015601c448c80a5085e000c43e83d481b710ac6a540d98b5a06d40d785bf11d902be04883b1035e0eac1da83a31a32335c8e48d2708be061414489e280a30ec41da85dd09ce23341fd403788be10a201ac035006e0ec41d583b50746311c0088c3b0a5a245201bc037036a06cc20e822500d100ee00f88d311b2118a01ac051006a314c0d981b5101200de5ff800d0bdd00d602881b7116e317c01a8051036e002c04885bf076a00345ff8213006e03f408086750076065c62181850dde30da01dcc65189606d40d883b5074606cc62782970506247c43d88eb149e1244156866306a6099405f403780a200345ff8213189600dc1da83b100a200d40068bff0426312c62f81b7012216ec0da81b10b7e06cc17380fb058e1aec33a8c65007623cc43988f50bce124415686630bca239c05f83e303861d6c3f488e9243e46ac42a8260807716fc1da8051001a2ffc1098091189619d408e83db07620e8c1d580350076111c1738c690b761aec16582e906ea03ec62f8bf9036a06942da81b301b602bc257851d012a24ec4408939127a24dc1ab855f0d56160c3ec40af80a200345ff8213012200d41738c69059603ec47b8c4b076a0e8c0d98341067e310c6328c4f052e0524141891c8077033404885bb0b5a06bc0d885b5074606cc01d82e7015e03ec06d80d9126a0e3c10584cb0d4a12dc0a782ca807700345ff8213189600de0ba801f186e04d4632403580a2002c0da81b3006a00dc5ff88090426018c00f8c371896314c2d681af0b7e0ed41d18c6508f60a742308638806f06bc0d9803b006e00e448040d58baa16fc2da86eb12b2115201ac051036e00d406a83bd116e2fe42668091036a06bc0d281b1075616d40d9800d17fe202462984d309aa134462d8c69060a31b4382855d111a256c4b4848b0ab615e22aec1b5035e06940d980cf120621d4486848b0aba15e63768b4b0fad0c160d981b5001a2ffc4048c530b5a06bc0d885bf0c52315c2398c6508b22574067890485af16b41d182cb0d4a053e36d871481ab133404881b5036617bc0068bff1012314c26984b318b500d6028830517f20ffc0058091023a16ec2d681b5035e06940d885bf036617bc0068bff101213cc62983e30fc61f943bf876b0212041417380cf02520354446895f05960ef4257832512b600d44b1814f091625ac2bc855118861f5c1bd878f100611e416b895c8bdf06dc45b4305836e06bc0d881b312c2241c06788b680a3002c048811d0b7616b41d881b5035e0eac1da83a30366249c008800f18be30ec5ff852d101224ac55184f318a60ffc269844b0fbe1f943ff876b00a2227c0848907060a17bc0fe820500c2008c62545ef8bda17bc24882ad0fd901460d981b5124e003c5ff880918a60e8c1d883ab076a004461d852d1546317c048800b12560ffc22587e923561f948ca84d30b7616b408e84f300a221349338c4307460ec41d583b50a5a2a8c00581b1036603cc46c84b912a2315a426c3a307620eac1da852d1546024462984d30b7616b408e84f3001630dc0c28c43109a002403988d480a306d40288023003e312c61b820511be01f445849518a4a12b2495c1b5036601a442080629247172c30a810c923306d40d7801f01490fb638e82830e560c948c240858d160bfc1f6403f807e021248ac979154523f619291b691f70b341a548e18d761a82464c5db0481149e46e80910a4e358c4648d828a4f024426f85270a4a35ca46ecc9d0cfa322a468c529230d232629484de82e716b41d585b5074618142a58172918f08c41e548c5836a06bc39d91b7100209f42168457015522de61d8019188d22ce39c87b9047a0a2463248af851246da456d19b147122ae1da83a303d20a7244dcc7f0b02350244accdb14a631da302c0530b5a06bc0d885b50a9618142a3488f835e06c40b448338b5a16d425385230a8e1b223e9c013129105ce0b983448de70c9454544638b5a0ec40da81af0b7e0ed41d181b3045e2024377846286f706bc0d8837a8dab116c574456f835e06c42b746238a821b922b7c06d02cd010603780408a3b1b5452d437b8a8201d40b442a780360dea131c3ab076a174413d41cd867e2ae201dc1b5035e06cc44d803b10e903be1358894808303bc02081b5003e06bc13183b1076a234c4f2822881df0eac1da85d70ede09040e64041808203bc2ec91fb0482173c1d583b5039b09ec28e40ef836a06bc020802b014a029c22b81e917fe098c07781cd19ee003c0da81af04c607a468c833f00a61cec28c8a14839b06d40d7826317fe010401581e9014a029c22b80ef18be186c623800f0c4503be2df83b5076208bc2da8091039a115462580ef07fe06220e6c26b0ba60322077c27d18be081c0f087a30f3e1d3c52a864b01de48cc63240ef8b7e16d400e88330baa074c1358cb108aa03bc42f4091823a30fa020c11d187e0104048880e80832ffc3e981cd080206d40d7826307620ed4117830f054e0104681800f0e5606d40d791470ade078422b86f28d27131425940418c3621f40da85bf0b6a06cc16c8189003a17540e991fb04d61154322862911ba134c45880411229191608e85bb0b5a16d432242a787620ed4117861b10fa04742dd85ad0b7e16d4021804505e60b640c4801d0baa) (q (ReplayFast.packedGroup 6 0xb1c1aa834b05ce0a5c39c80ab0f4625bc3c18895015d010601d85ad0b7e11ca01dc5ad0b7e14fc30c8629096a139c01d843b077611ea01dc3c908a219143754019988605d405080b90c32261c35e81b5035e0ed41d1803b025a010414b801903d201c408080a51232175442080b68033028405c803b025a0ed41d18041052e024428c8619130e1af401a85bb0b5a0ec42df81d10dd6177423d8245083e08bc00c8c5309a612f4425830f12da0c344a940198b7616d400c84cb05b1091601a80e5232a024400b8c5309a612f451d84ac83a306d42d683b10b7e0ed40d985d50452091440480171256234c23d83bf03a109161d883b50baa08a405b412d8c32261c08e85bb0b5a0ec41da83a30bbe0bfc3c585d504c61aec35386a309e602540f4864f0b7a0a6a020c619076a0e8c020833f00ee26a201dc0a1017218644c381b50d7a0ec41da81b300a60cfc12286eb0baa00ec4048231016f19ec05b403b930e16ec1d886bb048a04741d583b50746111c242857700a60c9401d812c848b014c1928035012206d40d783b50746177c2ee8297025a00ec6888d2f09a6212c2d18457015631fa096c035012206d40d98d8b1ab2134c25e884b07fe100422b8c2b088604ae00b800700c500ee01a80910e3a345425e859f061e31ec00b803a8173024405085ad036a06bc2df85b5076a0e8c2a48053064a0cfc05c85df0bba0a5c23980ab0256321c6998d6d0b3e352a05cc053067e0c9401a811d0b7616b40968d331ada1c7468c82ff017213cc327827d236d04b6292812d0427115c01a91b8825b014c19f811d0b7616b41d881b5035e16d41da83a3036604ac48980ab000a001c14b82ff03f202e4279880914c608c42ea801901aa255a05cc2ff0b760ec405c868b0db2262435d412b8122014c19280350a4a137c08e83b107560ed41d1829b18fe325c38e8c7b05fe193c223894f1906134c5de40a1806a16b41d585bf074602840958605064a0d1409685c9060e092c12680d908f2149c6798ce719c620cc63b412d825618142ef85dd0bae24941d183ab068a16b42da854b025905d61d883ab076a0e8c551412d806a0244096872b0e7645a440081751a3a35dc6be8d830b46322c0e18d630f56115c4128c1f03b7005c37741c388b228f20bac09108fa134c22b867d0f56369c8a28d72825b26146a7412b814200d42d683b1075616fc1d1852d0256014c25b8345099a139c38a812d02ea175c34f82c705ca00740e186ef08f6314c3d5884b130230da0e1c01d07460eac02983450b760ec42df85b5076a08bc20f80ef031211543d58457006a212c629417580a612d409684b709ce13342968035012216fc1da85c9060e2c5c122824b049a0364339817505ce0b0c34b88590386076c1bb87831885076e01a801712560ffc4218c5283870ec41da913a82eb04741d883ab0d460b1c10582e5250e00748ee412d8a5a0ec41d585df05fe0d542e482e50712092c3bb412b814216b41d585b50746153409585df05fe0c1c534412b814216b42da854d036a16ec1d881af076a0e8c095812d0fa20c1c30e80770bba21f40ba827d053a070c21780a700060f5c25786bb05ae0b9c0ed87a303ca312a0edc0350e71070e05085ad0b6a1534096812b060e177430e887d02ea09f43e8852d006a0f540c4881905ce09a439b830e82eb0c1c2ee80770c3a04742d685bf04a60404019847b165e1bd400e8694825b0e8c2d680a10b6a153438a803507560ed41a2829705960b9c625812d0e721e8c0ba8071020210dc489412d859223c42ee84e7086e12cc35083f5081a082a095c0a10b5a16d42a6803507560e8c00b88d9025604b41a282cb05ce1ce43d18c4b02eb079401a889b14a60a0c64b417388a21854324412d836606d4404801711b200d42dd85ad07620eac2df83b507461f4430e8077053a11ec629825704a60e94161827b038601a435d83ff03b60b5a095c1b3036a202400b85ad0b6a153446c80a1006a0eac2df83b507460b241638345060e187403b869f053a11ec2598253074a1bd41de827b00d21ce43d183731895028604883b1036a0eac1d181b30b8a17542e6812b000e000c0ba8263014214b410982e50a320b241638355064a0d14173825304fa04b4404892b003e0efc1e186f50966115c26681730cb6320c3be8cde82e7024466b91a518f502862ea817504c604ac00180070b9a171408e85ad076206c41d585b5074606cc302854b02e60d143d583bf0792094c49580f301420b9416382ff115600ca0bac5ad0b6a15340ba82138baa1734095800307620eac29684b505ca0f0c1aa892b025905d62d685cd025616ec1d886bb0b8604741d583b5074605d4015844710c905d62d685b50a9a014c192821282570e8c1d5812b00a60d141928175003614b40048b2f00de084e01a8527188504b62e683b10baa0ed411483ab05ca02440d9812c82eb17541d583b50b9a0ec417282c705fe08a404881b311a604b661d8c5f1896311c6348bff05a608140928910825717342ea85c50b5a0ec41d585b5074615342a582630a5a0b9416482c706aa0d141738b2f00ee094c00b83cd079e0f1c134827d087e12cc22b88ab099a0c3c32d8c52816f0ed42df85d10b9a19dc1d585b50e1216ec1d886bb0baa02440d881b31a12366c6d18d8f185e198c104891712e2) (ReplayFast.packedGroup 6 0xd4c2438820817b02946298c4f17f2014c00c8145006a02442d681b5035e06940d885bf036603541bd852d017a11d462b8c3b08b6286c4ec807f113a257439782a506a615448f381790112241427b8285024e0e6a06ac0a518a6014c048811d0b7616b40d785bf18b613cc26980d108ea315c22d8a1e81a30064358892e817300d404880fd014f1cec3f483de80a306bc0d8801907b6014428c816b18ae148c1a08c6c814b02941ed80510a3206bc0d8801902d60c9401a88b3189d029661b8053835e06c400c806d02d2014c28c80a5064a00d462b88c5189d02962b7801880a7006403681af0362059c048801900da1ac4029851900a2244c22b83a30b5a1c543118035064a029401480a709a622e2053c051006a212a052c01900da04742d686230b7606d40d782a909e60ed41d180a50d160a5a029c88f003101460298c5300a2133400385dd07fa115c00c807500ff00d40534051899a006404880d101fa02e403f8197036606d440480190b5a06bc0d885bf076a0e8c05e829701b211e40ba816902ce025408383b1076a08bc1d1829710de014203fc1e9036206d404880fd036620242668019035e0ed41d1829d00fe041c08080d502d104062df83b50cea0ec411781b1003206bc1d5816902ce025402885d512ce21bc0b9827680a316fc1da8675076208bc0d780510201041e0d981b5101200641d881af036216fc1da8003003a29340b481670462014433a80950203270c4e88107139d02e60d981b5101202440188a6b01720404597801b0b722ffa080c1e90bc200c40d981b510120ed41d1829b0259036e92183d8817302ec0d580310b5a16fc05c847881a316b42df80d100fe036c23c8100825b0aac0fb4101817a06cc0da8809099a0ed41d180bb052a04042598175025a000c1e283f682eb17648e8412d876206d40d783b5036608bc437805110ee207c61b41198bba1a82080c1af036200640b3895502d1036e00c81af0362036c0b340fb8b860fa41ea40db80fe03441da83a30536036c07d85d10c2a23c207dc095076a0e8c14d8325035e0eac2df81b303e209dc339810101f6242c47c890f020f195c63241018b7e0ed433981b50366221c43c888b10f6222432b86251b2d03ee01a8c37189e01f48db40db836a06bc0d9888512121d2c48e40d58b9a176420683f5085e0f52068c07f01a103262ea80c881a306d40d7802b099a0ed405281e907460a5c05c81aa814f1cec40080a6817300642d681af036216d4939926702d227ac2a340a7885a315a029c053003201ee03a837b03620ec40d783ab076a0e8c5519273125d014e00c819700a600640d781b112fa014c03d80a7017232b433d8cb4817306c40d9801b017203ca053c119003101ee04880cd00a6006401a811d036a06cc93e82e7020e314c40488bb18261e7417f8c0e80a701ec0298c5280ff065c00c405380a614b461d8c57012201fc0928053006a1cec400842d08ae139c27f8c3680ff06cc0da880917fd01ee00c80530a5a02440da81af036601b403d807f101200ac48d8213014d01fe00c856f064a00d40488d4b194e04944628c1503b634ba03dc0190ade0c9401a807b1a9623140cb8d2e80f70064029856f0dca01b403d852d028a16ec1d881b5035e06940d883ab0b6a06cc01580a7014a025427388ef120e220c52689470e0a1aec93382b50e320df40ca8945128600744a0878d06ae0b94156892106121cfa029c0190b5a16d42a386e500a616b42da854711ba06d40d98885035e24242d685bf00fe11e449840538b5a16d42a38019035e06c40b4800500a6145c05cc4b918b600d422e40538b5a16d42a381b3036a04742dd805309e6202400c86e50122246c10980b90d92237205cc019032e0ed41d1829a816f1cbc340868280a716b42da8547036624fc04881af145e03ec5a681b11362014c16182a71666034461d40af8ba211441d2800507a9028600b88d8810b116c214405185e630946058205181d01062ec82408077176439940198b760ec41d580a1003214b402085dd09ce12dc01d82e505921b7436d898711c100ee27384b7010a177401d85ad0b7e175400e85c923f61b5c05e86a103a6239402883f5005611e2020c0a1003200ec29680350b5a0ec41d585bf0082171430d80bd08e602e4172801d016e074c36e81fd05960b9c17f8717015d02e62d680a1003200ec2df804108e6186c01a81b5035e0ed41d182c706aa0b9c14b80af0e7202ac3d1896f0326079205bc0190082028402986d90076186c05e85c50b8e007442c81d305861a8c0c880d5031101060508019007614b401a83b1075616fc2da83b5130e010433a80b900a612dc19f84cd017a02dc17285d5003a1e2c2e481d3015e1a640fe84630e721cec36f87a310021c240f0864d032611146438c9715aa320a05cc987003214b42dd83b1075602e435d80db0b921a842ea80950df9036e00c852d006a028401d80b9010a1cec40087390f46261c2dd83b10d760b5c173851900820eac34d80db067e206c1a583b904d62a9a06dc1b5035e0ed41d18297015602bc0f28193190e325c4a7842c815f06d40d783b507460a5c05580af18f502e60508019007614b41d883ab099a12bc05b82e505b2217c1ff84450a3200d439d88011086036a05bc0a10032010401d8035012206d40d783b50746)))) (q (q (ReplayFast.packedGroup 6 0x17640b84175895a05d2160c2c10ce516a6726825d1cb5162e230845b22310b5e28282d68947141c25180a28b0f3cf41418f448aff3b5c12e8f088af3040425b45778a7a028a2b7c01f00cd157e1c080488abb158c2c280a28ab7177427383f485b3106c16c851100c51546400873d0fee1e4c12e88be8a970c0404884eb05570254155447586aa0bfc2ef826485570b1c25b84b308ea1aa42eb820a8323203c0c8834a84ab01cc19e8659055609521acc02f060202442ee83590b910ba617484b28a13004c3c743a58c3214fc21d42ed8ba211441d282ed0a11152624e87848a132cac2f58495032d0c6e18d85088a8f0cf40c6452d85620e1c0f3829680ff089420e807e8a4f13c48e2451da292464228bc46113760a2c3cf8a550cb90d4e006882482e310341a9407b88c2001430a898b08a20ffc03d81708a1f0ffc3bd450b8f661cb4365865e825704dc09544ff85122984548923289ef080c1028e1889ab3b3c777825d1d5d13461be86f681d70d8c07544c9805a0bf423844ad8b5216dc2794485889a028a23cc205061111d616580950d4911c613282c688c7284c11a40a588ca0292131c6a70d460e143c34221914607ec110826288bb173411a444785c226fa21bc07102c910be274802f00a212ca1e1c3c31c3d108e25b84b5080b13841f4c4c101450b8e00d85d505c6049e09382c687bf0bfc93e43cf80221cea1e6c01d11510f1e2928646878b19ec70e43c38cf238721dfc467087d0d4e2e683fb07f207442e68352820b1dac08243bd826e226213fc025135a09fc1fc43bb85920b1c19282e712e90e6e33c8dc8872f087c0e9438d8bbe0e6c1c682ef072e1c543c385a705fe121413986ba872f2ae41c6839707360ac406443b58cf644721d8cf630cf63d7a1d6c4610da50eae85f83a38cf643121cdc38d05de050c2bf804905fe0b121cbc335067e013414b82ef85de230a1c7c7630bed086e8dd8b0b0e72002c427408d843602321c1c183099a04821bfc007000a0f5c1e985c308620fe21bdc2dd00460d542ef82ff0e060b2c13181fa86ef177427384b706e712cc1aec3fd151a161c2b0850d01450d662ee83fd0d52164c1c285b286af37d4818840120690d4e2c681a4869b173400b832914be14ac0e585050ad216340e880a2842710342ec85cd09ce0fec1fa80031152084c25b41d7800e1012093c37f03ae0754189812685671004325408d8bb62be4011841d002e0444032849f129202341594347827e14441c8925286870cfc0c6c2c9031a0b2a190ca4d14c6103413fc58d04fd0c5625a84b30a5e1374051430f8a8211342278075098a12fc051830f0b22238a187c16f02d20d742b8430d94c211843dd418d862206342de8753009109fe00d83d507ae124c0cb404784fe011a185c021147d0c2694c81be860b01dc0b2430382d209bc0b640b989d602e41db42bf89d20afa179c4c510d502f605e84b681eb03d407942e987ba03ca16bc50b01e50afe25b802f01790ade2c380030ebe0f4c24a8475096614bc07e4195896e065425a42b582c61ed43e642ab8592276c02442a980e649f40c88322854f0cec374838b05950a96012852b081e2a4a14ac4c109690a4e21d843d0b8a00141ec4285857e180c25041a18b16068211bc2371d2509be1c181a284db3ab4766826984ba3b8a132c1fb11460884165826386b20e0402640fb874a174404e80fb1315098625f80a284af082436788da84a7116414191ac849f0ea41ce829d049d093624a80a2848b080c00787ca823f047c0d0423fa0be097481d42379d42097474b4235803613140d5422f8a8649f4076885c8177178405d8a8d0b0e028a109c5870ac212fc0b380a301f62972028c11b0242144402841638f9a13ac0488163096d07de2c58591096d07c60f287a1021107ae30d871483d304dc08d41d1892610541ea41b58b1a0f5424981a483670a0445a41b18c320c2a0d5c1ab096506be8d481e08033006443341ab803208d20d2c0190e4d065e00c84c8832b00641a6419380320d1a0c8c019075905e600c884482eb00644114167803211c20b2c019052502b600c80ac82870064137412d8032108a094c0190be9049e00c82b6823b00643a8404980320122083c019047d040600c823681fb00640f540fb8032059206cc01924c1028e00c80a2809b006402640d5954e0b22068c67920fd02f600c85c307fa161c54684b3072e0d0a05cc5c3005a0c0c0fc86a70bf60c8428786ba814b11340528005087d0296204844d087e0f540038a9281230c04165407f803a21bc2e781890c8223fa03ec26d057e21ba03dca5522ca11841448aa9047219843d6405386021ef2028c315028500d600c8017081e13a41fb83fb0b8603ec1eb915904be124c25f881c8033006401a807b18ad00d603e8c5b00a6111400c8035084201fc0368c370e760144400808518a501fe0298445003200d40d781b100fd01f60298445003200d40d781b106f6315c03e807f82d214648c3407d80320dec62b8053088a00d40368c370e762004214845f18c9014e00c819700a630dc0528053006a024462980bd00fa316c26980d10fb6315a03ecc53189e2fe400c8035012216b40da81af036216fc0d9837b0a5a11d462b8c3b08b601fc39c873b0a321ee4400816b08520c948db823b00fa21fc44980b90252) (ReplayFast.packedGroup 6 0x2f7c33244959f4a004483b42658bf60672016c2ff0bbe00b4132804a88df0e442e4446784d61f12232d0771fae4564839418984d6062221fc6150ca10a962048465014a10fc233405b802e0a9420780250ec6065c232805b018911ae7088e33040a383218ac3150a6e12d213bc27707420d121b3c3850e2905ce2e8861502e602741b3864c8883174422044678b8a0f5213dc36105ca0ebc13d40d9892a0362220c61508810f9e233846e86cf0d9c0694197854a1d8c235801b08ca0f9c0cb83d2887f000c002843f0b8e0fe2057c497015e19c221cc07100ee10e42c344cb8b4a169c265452f8a5e0a523bac4c10bce028c3a884b68ec714ac2e189ac84c315a413045ed896e12cc29d826087ef00ac1fb44e18cc617b221dc4bf0bcd09de1b0827681ef006c07b4405800606921f4c50507d10a4e26d84e102aa101421d85c50525101626d8465080a179c25a429389c2136c0aa843b0b8e0a4c204876314c90a4e27084db02aa10142f38292887702942f3843a8ddb3be43768eb08b5f20e40264507802e141c28285ae8183005c00f84170182018a3b3c4c504bd126624f849905491d8e00183d484bf005c207875b07a6097c06b475f85a60c221e8c5b10b6e0f423a9c25d239917b6332882f0bd90f46265840907ae0f4400187528eb710240128a67148e170c3a9c49314c912162ec840d0b9a17ba227c417014509360aa84c1074a09341ea4155889e121202bc32b00ae1edc0aa47518b0a163421d43bf80e20efa244c453082e005c24440cf830a033c543474d898214c425a474b8cc2480a074c01b004a103c53380e90f8502ee2ef91e109ce02ec259473f89a618fa393d1ab13251c8e03a854103251c7633e8f508e3319ec33e90ec8e1f19f47f947098cf6205a382c67b1b8d1c0e33d90668dfb19ec7bd46fb8cfa19ec78946ed84ba3b42372ce3b0cf238e22f3c5370bcd1b8e7a486df8cf63d3a2f6c2070bd90e5e1cb804c8b5316a472846dd84ba290c0dd4211841e084402645b9800e16e2369ced90d973adc12e8f0a8a5b0f5c46583d4815b0c4c3e482b1070e14b4114829d00de02b20f8c185050207c2352c5c5154d0e2e2e2833b05960b241c58aa68ceb0cc41b082508c9f1e0c53e84de8c6b19e477e41bb84ba06ea147c28f066201322d6c25d148607022d5c5c305960b1c36d864e817700c405d40f18c6a022e2e8808a817b14dc29782610965022e0458f0b02ae19e433d8f0d1df2195c05e8ec5000e00940158205032203c472d8ed5001e19ba2aec3010d49075e01280bc82af11fc33a847f02ae075c36982fd0b56134c17f8391058e008c16680f1090316b42408a2c88ff075c05cc15708ea008c1aa82cd017216ac2e88dc30b9a3c042d687950f3245a43a68b0b08fe1572341c02308e9025625780950d15055e365815703af1744771415783ae022c0ab89bd0f361e4c3d18b0b2376081434180550ba2157673a91d3098a146425984cd145a0f8c6e183ff148e1374222855d089a10ac77741d78d0619ec3694137826e075a369c5d11df11b3e03b819482af055c045c5d101151a561f68f028ceb1a5433a415782ae1b2e2e88ec486332c543cb415785ce1a0c33c85d11e1a0b2c40783251daa3c241a89149228503c62e88dc2811717347804067826e00840958067057a022c114839f0632055c07846c9800e02f2358c4570ab51aae0c283f28d4b1c8c0c7870e8d071744785456b85961a7437143658ad60d944df40eb800a0d0442e86b10a8a03ac0b6436986820da4036868285c30b8455b40ed896a0b2c164816d01da216a1b4c22f0682150c373836902d91a86230892d0d851a6626685190c7d1a5633d84708213134c0844683896a12dc340c2cb0592045407688608cef14fc8f040bd89ce02f233acef70b963be2306c73b100210b453e884a800300043958793228e18340df43498f321e8c1a4467385021ce43d1863383ca0b9c47e82ca8c1b29cc0f144718c663c2a17ec02d05fa0e421f8c5c500e60fc412a4221805208821c8c5c308e10866288831b07220b1a0c3c5c50b8e061c10c86b90d4e0a1430684f38a0e13ca337c2810f95199e22f82892359020e3ba873b0fd20f9404187368caf170c2de464f833a1a8a325c2cb0dce0b241b28311009911be23780a28c9318542e44647840e2152322c679214504160c28125020a29d2320c67b21d1188e14486228c7329bc04345af8b5e035a312c6fb1359188e3788a6f15cd102e20586668c1f3db433c8f6e8807003c6d94151880619bc1fc40cf819e0542303c0110e3513fe12e84fe83db07b42d64605a2d60152301c35122921e2206eca750ece03722fac60d0faa181a2f7c7ef0c0d0ba617480f68bcf14bc05145bf8bba16f601885bb86aa16e617f82648b6b003c10183088a1b158c151854c8177158428680ba824f049c16445b381c629922d6c209001e06fa1c7c45f071d0e2617f8388831306242b9427f881e09fa16cc01705b102ee01880ba89a3160c26843218b9a0c820e8c5cd03a107a601081e882e717440b94035804a00d203ec01d00f9159600a886288230cc4524435f8aca0d7a168c025082102ce12e80b2850b1a9c2c786a283c30a0422d81e123d610a20c4c0c9003a0b440c487a9050a183a023c401040e011c51640c591b20024062806282e3)) (q (ReplayFast.packedGroup 6 0xbfc23a8355137209e411482cb00520e2436d91d305ca0ebc90e829b0795038606c8069206611d41aa803105fe008c1669031055608a46fa84cd090240d206cc0e100d100c6018821301b1038607090188eef0bfc11486cc81c3038480f85bd0eee406a070c2ff04520382059d03f209a413c37880b308b21ecc6fc872d011a48cc825478d805a01a23bec1cd00d11dde17f84c90b760b2c7e5902300520c9426986a11e411bce2de80688caf195c90446cd85fe11d413c82cb00461b341a246d785fe0d54155819d0ebd1b361cf83a10702231a349c2ff04f20b2c3af83370d72085e026828f042e0f2a31bc4590c19182e53e91b88bfb11642c8d1450a6329f421640e181c24082261c5310985162600887388abf40bc33c902c80d301a474a454f89562c92034c06907fb19ec75243958cc6245a1abc01b098a474c1db84b305d2138c36b4295899a1a4a0bcc4e723c212cc25f835715ed0366273839507f62a341fe831702020a5406c40699d2605e474e80691d4a120e33c8ea6880719e479443578b120c5a05cd05b0cf24162034c06901720d5c751438f932a10b21abc0170d4e3a6c1ab838f0c063a5c30d84ad101e1dec008869d0d2639921c7ce9b2082120c22c861b101e1dec37782e70e1604c47914357a0aa410c19690370c360e3a05cc6a700d23a8c74d80b90a9e08143018357080612b21abd03106ae0c222a7cdfb09061276407834b050b0b9c14244839d3640d4820825d0ef902e63799043017247ea184c459090505e60348e9302f23a7206ac33f01a905e674d84e723c226b415584b30a320b9c25f83170b1205e457b84090db6156c1648457059a10b42da87f9228e157a11bca7d105101a60348e9b046e13c20b8c02b02e10b0622c898c846f17348fd86a70a9e08dc35385cd23f61a4433d904720c608fc2c84237869a19ec36641c980de45ba034c2c1046e12743bf8e9b0b9a08d4275822905ce0bc409f81c90eee15bc00887850f1a18dc33c82d31c060c2400b841d03fa1bbc03485fd0c1518de74d90631c02044422286368f1b16d41698ea48eef19ac2b780111182097411f867920c11d867e986791fa115be7c986791f2107262e687610392004433587390f461ee44c881e503c60a0c0fe82031e4e37fc00b841d0add1d7e13182ca893b084c3bf42c18ca208de2e68e9b23f61a9c749878d0eee173411a8e9b09d60724008822905ce0b0411b88c08583004481d82c10ebd08a62e68235058e0b2c3ee8228858317340fe82031bea107452f81110c160d1c24e82c083933e247c781c91f0d1dde819904f209a1ddc81f478d869a084c6fc9033209e4134381c2030da113c633e870286d70c948bb4359860213c418f836b06b118de39d86368f0f1bbc794464ba0ca19e483141c98506192c22c87b30ff210b411e8519064a12dc0e482ca8f0b412433c90468eff414c33c90508cd740f433c903a8c970a0c22c812a865b0814141845906a206bc3d184cd16160cb22a5c2e7101d12b6256880e89d713ac2a5451d8a3a0d422e5c5cb0c260a0c22c812b0f661fe411e9191085210b41928259088a146490182a70cd6192a3bec2832322293c3d982e722d20aac373c4cd22890e3e1b28191067e1dec03786e70e163c9428c905d05160e3a2c8c459050616448c8477b86ca1eba3bbc28308b21bc42c8c7b302571cb43df40678256019a1dec4450221019e1de87a50b22019a3b1cf8900aa411a3b0c5d1162d06d600b8025135a103c0da83f88de7415482e90371bfa17ec82146d1850621548a486f08d9b08fc0f78e008d4f17448fb431b863604ac499450b8506116428586cd0da2197c3b0842c8a17116414182530a1608f2351c2051d3d157e4de8dfa89e7096412844ad85ce0cfc16482cd08f11016415823c823f00ac08f83fa86f30b1c16582cd0de50a1616685b4822f177c35186a7050a0de408b81fb095a13cc2024549822210742eb85490c1513b6192809085c70b8c55941a5802e177420780250349011e2698046834b0fec2d984ed034908a64c385d7045207ae14281ea8abb13c42ae835888ab16dc22a4313881e0c4a277c02f02e10c2e230828b035d08a635c82e4825704ac114830a862704ac185831b04530af41898228863724cc00987a5077a13bc03342618ff6297c18d82250222107403f82a304c2127c03442c1858201a2155c4b705560b2a2a5c54b096d09ce3bb855f04e51b5e2b3854c808f003409280468b0f161c2e4466580de06422c3c7dd059607ae35183850db207ac46b411f823e0fe21b9c4e9005e0dcc8ac41198dae0462211c1010845113e207837f1265106e20d844e85a3075c2ee84e723c20b441aec5c90dae0c5a070c0e10d0637ca070c65501c2405c17f82cb06ba133404ac4b7012a12ca1aec0e1202e0d7480d8a2d0fc645942c38651a04e19e4812458785fe0b2c192847500523c8440790230d864062070c35d203610041038587099a28b407087e905ce46ac8128679204e203c80c86472045161e1ae901b204a19e48138629203a408c22c85fb0b0e4064145819100de3c822fdc4590506161a1aec0bb0bba139c8f0901709660d7428c800700563c848128679204e18a40c8901d203226542fb902282f70cfc048406382f6018a0b3c5890d51047e26d81668237047c08d45878802) (q (ReplayFast.packedGroup 6 0xa1642e828524f90e0e089836d86da0ff2089c0750a8a167430c811307050fa61a18e9687070d041c185930dd10e0e93e8341130605ba035c28100d5044e03a854501d649f41a08009022605ba0d9c4610d420e0c0d943c98bba1baa1bfcdb5001a399a1bcc2830c6500e6140846100b646ec04d873907ca0f840438089099e00e424784070fd621a4268865f0e4e20ea1b6c05303dd0dae02982459d6207be33d8eb6832f0a0402d846101362b9a0afc1411ed103ee7a485a321b1016619d82ca80a70d0c029805900e210dc07d8e7101420bb46df86ed03dd03ee029843700b203ec00881578e7201ea07dc4371da1016602980710a26065c07d82ed00b2055c0078dc11b8608143688dc482af1ce43cc87a30f72057a07dc1970a2603ec008815682bf057c10283510afe06f20afcf030f123c020abc7390536016c78140fb832e014c03880fb0016003c8a88dae81f70a6c739407b9df6016e3dc87a305060dac8a140538686065c0298e59040a016c72b853f23a639241e48e5e80b71dcc029c19700b60f6c1f4805301f6055c12e897704960b9c03d801106f103ee07d80110ce503ee140807b06fe237a03dcef7082639ca029c053049619ec3184053850209142ff820511be1f2c3d1879f001600448dd809b22ca1bc40af80531b8603ec6e2405380a601ea0afc4d308960c2c1ff898b1e11014e0298f091d1a057c1b640538502118418580890cf613340c180531d1d01ee73a8e7700f60db2209c53f23a50fa60cb8ed3040a144c768853f23a639ac76c83c980221812143c44d0ad21144143437f8f3e4594378837f046a09d473a437f9df639c477c801b01f701ec07d431f860204ca143c53f0c52072c1f4421988c20a2c55741cb8b1e27220dac00f04061ce43d181b183c60b9c16382cd12f5065e30c8986831f0b9c09a415f86020a1a0a4c7b90f462642062c58114a6437a02dc343087205242a7815f001e016c38240a58cf6376202dc0250c3202941a6840f002e0fe400480c508620dfc0c7819700b6149c10c415f836a052421c854f03621ce43dc87a302be19ec0e58f7706a23dca0e5c6eb05021bc446f8470836b052421c854f0e72057c0d8867b1cbe18642f187b905021bc423885c882bf153c21c815f0022003c7358db9036a113c1e4819682bf052421c854f0362057c33d8e1d1e9e0b14874415f829210e42a781cb040a06c439c8799037a057c27e85a883971fc40e58457082606c418f867b1e9e43a42d08ff08a9f177421c45138cf63b6227ec71b1dad12f633d9128895708143a9443982920e4633d8ee686db005c07d429b840a00020fdc1fb12f505f6102866e829305242ee817d1dbd0a1e09982ca80b3007c02c417d82fa052213ac53f096e12d42828619032a00142288751049905f629f8619032a12dc25a8505000a170c1c9824c829318642e4814902fa178c31741fb859a06b20a4c17d03f6076429f8241086e059416a83050cee10e4766826d1ca609d40ec8299156225dc17381450f6a06b43ee89d3244e05244b9417d83f605f476f86190b920a1c14d42c5801e080c360429b86863b42143c1b11cae3bdc125c2050ea603c20bec67702ca0c1416a84370a7e076421c8ecd03b20a640a287b5035a05148e986a7098205f413d826d12e62ac40a489d283f73b9433b8efa816702cc03484f0816701a405c877e80d302e40348795209d01a605c80691d3a19ec05985df205902ce74d8069016607ec05c8e9d04960a6c14342c188b2212c25591b88537171c19f880f01221a6c37485192302134c73e42878cf6116482c820520760a0c1a881af0a9e1e8a125c0b90ca907ee03481fb0cf6177482341fb817201a42ee903e817307ec03485df0abe092c27580690bba02e40fd85c31d3608143c282350c961d8422c832d0cd615bc143829b0cf2380430380170f0d0a6e008860520cd092e0fd8650841b009401a8a67081e005c25f834700c6083490e87c0817302cc05c81fb80d207e42ef8e9483f307ec03481f91d26170c2568011046a39920fdc0b31d3d07e674980b300d2170c74d81f90bbe092c14d82c1205608d422c81fb1f090b061968ea28537170c81c823508b207ec7c3424ba0ae08d422c8f8b03f7004430641f99d2602cc03485c30bbe177481490312082411410283510f3608d43c98762820f1d6c08340b38bae01a2046c4b3016612d2034c069011a0b0437984bd0536008a08bc4010d69008e17f849b00460e440fd81f90f16045c148824b058a0db41c485a70e29126e17f85bb058e0b2c3af800700060c741058337051e0f2c09485c5083f0f5c1ec849b0a26107a25ec06905361b5c160c06905361a4c046429b8efa023604684f1011a01a43bb877e81c307f41e540d9898a12cc8e980b3899a14648c0408d9d3603643c6806901661a4435382ff0b7a0234070829b097a134c6d9802306f607ec13e82c104ba1bc439887b3002245a48a28f8e858341741608f8c897b0bfc7e68de504ba008c1bd873100223df214dc00f05361e3c25e840120a9038617f904304ba0384011837b0e6200447c4408d8d4e023407084fd001e0a6c269872b22d245143cac67b20c50a6e3c78fcc81c3410c3c78df681673a6c35380d900d2038414d904d05fe16f43c78df9004607ec13e80b28f1f003c0a0429b80d2) (ReplayFast.packedGroup 6 0x2654215418f88ba39b20c5c1d711e100e601c814d8696203c19f861b0e56451c18240398072004c168814c818b1cac8a391a105ce03120bdd18b23d617da0b0c1491fd9053601c810f8e720a6c0a490c08073014c1138111088a0d3401c873b0e5e20048b2810b006e06f207dc6a50591027e309810c8113139c19440398e72027a009c0130072395a042c459029a016a01dcb0b00b500e63b98013807200ec0078dbf0076004401c801300a63bac0428edf044e116c40782e71dee3bec4de828b0c7a1e8c045821a810b07641a6840f1ce23bdc19f880f0636081416482e706223a1c0f180e9030a1e8c2e1876d0c49004e01c803b001e014c07d80131c2e38ac6108c1d050204dc22d851f0a3605248dd809b161620a48fa8ae7010a121c27a84d68027014c01d803901f6043c0c58013050204dc28f851b02c202243d187b9031e48c2044c45b2376026c585882923ea2b9c0448085099a121c27a8183034e135c0f48cc482c305840bd85c30435004e01d803901f6014c0ec829907b60a7c087845b0022051424a90d9040226e4009828b03361aba0c5c45b0b9a044410d84450f7210a43fc818b050207840c7c1b90471062e86c85d707f905ee0a4849482c3004424a8fbb040a1a9c1c1410fa192444414080111f6211840ff819700b613342098ffe81f7014c01d8039001e002c0a280fb021e388c70b8e370502117c0a4809b15ce37ac277855c821f0514005810f0402058404b90fc82c30514005800f01f60a2c22f816115ce479c8d1879f0f661fe44dd88df085206e42228a61022243520b0c0971fe9043e008800b028a025c7d540fba1de025c71540398076003c008810f0072149407d873f1d1a37141008e76826f116c1408160807300e4029810f02f63a142698ef1031e203a01cc0530076043c1ed800f0d7a076414f8299031604dc717803903fd04de02983db053e076414c818b026e07fc1da420181220c7c8de41ff88c20c2c1f281b90fc6459453041378022014c26684d303fe3ed409b900483ff1af401cc461050205240d680392376178c09783e10bca12a4582820b15f9062e0078011219e38547d1818b061607f410281b9219608642e68548831713342698fe9026f04dc8de416190da10b40dc87f9228e48c204bc025012d043e087803a824743c485e84ab21e5043e0078053021e048c07d81610c360cfc40782c91dca37142ee89ad04fe1a74553416180a6048c07d81610c8212f410287530cf644b20b0c27f0cf64422091c00f0246186c0c8833f101e001c1648dbd1dba103c2ee827f154e1a741fd4123824605842ee818b050e1d4c10286428317003c86590cf1c2a4334145863d004a22920b0d0f121ea42f430190f2824709fc2a9410f801e058407d810f0266062c11381228317003c00585950f722c2c1b7844514fe0444713416180a6003c2a9834d09f5053658587c6826739041a691048247430c1a68e1a821f010477240fb8a4a003c0b0828b08be17043fc81850316468c8a3872d010e26ec8c5865d092208040ff80bf05d61d62072c0411db9020685e834d1c2900ee1d2803b1cad004e86c8feb1f4a0a2c0488301021e0b3441f8e17002604cc8cb403b8076014c1d28eeb08b60394395829b0daa01ac3b5914707fe020486a8191067e203c002800701220b9c80481e3030a040c0fe812307d1020639d883b0bae1f6c266845b00d6020440782e70b023bea040c45b01f643647f5828b0cbe1c2c41340678036019c040406b850246e4035814d236d104e04d871f03d10e9601d83a500a6104c347443182823dd2209c67b05823dda1d2c05300761ce43d183a50c360cfc40782c9060b0b9c16681e504fa0c121d2c73902921cec40083a50f21101e23083fd851604aa1d2c45b0f8d0e0e7de86d11f7d0b167ab81411e8906f68828595218500ee0de8e57037a00ec76f82c51df23bdc1028753095a3b42162c5cd069a17648fd8ef91df636fc3818ed0837b00ec1628e5307061ce43cc8e59040a45b40de82cd069616a21c1c5d90b9a47ec2d487390f7239748c88e50858b00ec02983a5058a1ce43dc83831e063c241028595080d0b162ec834d0b9a1cec40087390f7247ec1628f090b2a3b5a162c161058a052470a43a580a60e921c1c73b10021ce40b08382874b1cec4008739074a027a01dc03b04fe3b7a1f4c1d9040611aa01dc053007609fc729403b8c261cec40083e907fa058401d8f03040a19bc203d16d11f63b5a1fec73900820e0c77843e99dba0e960b08ee484ff177435341a5834a177413f43838e3616040a482e7101e432a04fd0f50b020524173809e86d7044c775430589e6459a143c67b2235074602981138cf63bca075cf530cf63d6a04fc80f2179014e04f8437013e14fc02984b7099a393408980eb06da3ad2089c11300a63ab2089c677013d03ae04f8053060a3aaa04fc11300a603ac1b5809f203d044e02980eb06d6044c80f405383a2027c0e8843700a603ac74e41d18226014c07583831d3a392c29f8619050212dc25a8165050e13341498505000a3a641d2877508ae074435181ae8707014c1f44375813e044a1b6c135238e1a820bbc59908c20974141859900d61cec337872b0e36160412d8375107608048d18aa902ee021a075c38306da027e2a2859d00e203ac1a0809f24cd))))) (q (q (q (ReplayFast.packedGroup 6 0xed2041c05300d2026c05b8083010a05041938445021604440da8e408107026c05b805300d21494009810b018a00ac04140c587da02fe0a09104816f014c04d810b0e7205043d18379223102d61f68ef08137004c3328512810f00ac1904083816e298a040c0111ce101068e98fa0806f202c0b7401380a6004c0348089006e1dcc72b403780a6004c034885d24fa0c4417382cd01120aa402081d9006e178c10281e30f461e6c3c983eb0102020c376867b0da5020e2e8821b0ba2003c04180871dbe03a46df408784fe0e42041c0110bf239c2040c08900a60daa01bc053002601a493e82e7011201040078011010200dc041808712ee097488f867b224d021e42e927d062207642e88149043639cc77080e91b81020e1548ed2806f014c009806900820224040927d05ce003c005810b01060a0405a85cd02922c2c10d8133006e11140888a7f1c49020e029801300d249f4173800f0d7a020c1548ed68107117c145918b026207143d1879f06fa160c04d8b0b14aa021c01b865d09160ab437b80bf051a21c2040d27d05ce0d041548eed010602041408eef016b09745274081801e1af48648081016a433a041c2a91d9e0a04310927d05ce1af407281e50f461e7c04d916514aa031477840418082020c029801300d2217493e82e7059a0aa423c8f4b1ee20a0c39b40838026014c034927d05ce2174166847905521e742c090de8083020c0208053002601a4087885d059a0224075811b02463dac7b482830b59048e029801300d2217416683410862116414189e90b5a024478f411b85521b8a075c10f00a6004c034808901d6048c08d8f6a8247043c0758053002601a440a811b90ba0b3414185ad1cb503ae029801300d20aa47a28285069a373a020c083021e014c009806901120aa402080eb1e923dac2eb85ca81d7014c00980690552043c36f85d70b962052020c053002601a4041810f00820224075410f8026042c029806924fa0b9c42e82cd055219cc087811b1022459a08dc45f0516462c3d1879b0f3e2c2c3c98a550c4e0702087c58121c9020e029801300d2020c044caad0a86217493e8341045e15ac18882e50e020d92041c053076202242f18053002601a435e82a924fa0b9c04190c90502294c3d1879f0136459452a85952222031623086c314c22aa4043865f06e2096c3f38611065d020e029801300d249f417383410552020c3ce80c48107134c04140b588c20a2c8c581350f461e7c269809b22ca295406285951552021c0e2865f0fce02d426840c581223fa2044c0530762014c009806901120aa487a8041235e043a04bc5d906b10226029801300ab01a493e805185ce160201cc4590f8d004e0da80510072004c02a80531caa036472e4055807201540088e4880ab014c009803900a2048c02a86371cb901566e9873900aa1e8c30d819106960cfc4078005000e0b9c18881e503c604fc13e81fd026d015639c87a31e8e0de47b0405180720224028801300720224109805480a3003c14d849d1e960fb47b8402f805e456427485390966046c0288aab073e068202ac00f03160314101800f0e721e6402a8f5a811300e404b8dad0072004c04482d11ca502260088089018b117478b40978072004c04b8dd104260a6c6eb4097812e004c06282d1018a00e40c540c588ba004a04bc1d9018a004c01c818f002e051402980970315063e11382131eb20fb47a2418b85363d52062c61b03ae0d2a01cc0c50072004c0c5845d0986003c0058145098a12cc0c7880f10a603d20c7c2351b72092c6e0418b807203140bbc011001e36ba0a6c5d1046904b616382cb059a0c9418c81be821f06f488c40c58072004c02980c50e56451c08782030361043e0c5810f029a3852087c1771c5d0316009812d03c2080c22e872b228e05143da829b093a043c062897b059a0b1c16482e7064a077432782811fd905860c886c923f504b60c78013031600e4096801303c205143da829b04061cac8a3873903d210bc4bd82cd058e0b241a582e7064a193c0b041e98292078c2a590c083c3063c096803903c20a6c71e41e188be1604360806b05ce203c27b418f80a600e409687390f32063c10181bf059a1cac8a3829b058e0d2c17392372195063e14d8e2c825b04b4009818b025a004c02984eb029a063a0dec595219d04b60098213002617340a2872f22ca08a42eb82e7048247ec2c081bc807300e400981e1101e0cfc1a584c5046a04b4259869d0d49078601c834b0c3607640ebc3b9073a069e1d4829d0ce904de3b8825080cf13148e98699096500e601c8013026e130c03384c523a612cc28c8539099a109c20d8a8280cf004c26181450f6a014c22e80671d9e131411a91d3025a12cc26681a703e20b9c2d541a7a00212ac801406783b207a403384e5083504de01c801300a6069c00881371cdd06e620d8101072504de7358137029214648dd863b096d069e01c80130246062c029818f8e7205247f485a3219d062e22d860c824713ac0094039802600e40088123031e186c0c5418f8c36203c73684c5025a12cc34e877a8247048c0c78012820f1314083418f81120b42091c0390022004c029818f1cda130c262812d23a6048c28c85390836291c22281a7040a10ac3fc8995228e26ec86141a7898a130c8e985390836291c22285192182) (ReplayFast.packedGroup 6 0x2c2108025020e103c12f84bf00c6126425f842282ef05dc1bf40c38bba084c0bc85dd09ce084c1b9837723c212cc003853b097e030c18b84090ab61c54343839f0d7505ee0bd8dcd0022372a0bdc00f001a3c52081c00d1b6101ae2ea823480a31e8c3dc8748806b00d40d8803f89ce177425b84b30426175425f835c806b00d40d88009007e3cdc1f68f2f0322001c1bb403f806a06c401f8103007e06c404487b5084200d40fc8009094e0f6c22f806b00a23f5c23291a10a320b9c0bd41c1a3d6462a081c00909d63f8201fc421006a06c404481f90012061439c872f0e561e8c8f38769037e139c155837705ce001c01281030322383c83e8281007e07720dfc45f0e1906f633c8f38836310840ccc21309ce17740bc84b3033212fc34383170d760e7c35641af9e7219e479d41a5838e10440264035806a478428c84e7096612fc2bc91b908121ac20d0c54306d1062e0448aad12b2062a0ccc4b709660fd42b0853b15da102405140bb851217a201ac2b50176108401a85dd02f100d62ee84e706ee478425980070a3214ec8dc84570ab62bb420480c2805f13a415f8035155a08d4017418f955a062e2a1834106ca15aa05dc5e30175061e25f824c8153169405441758bb61a4a0b9c451088105be228817282730bd40c341378ba209d209ac4f10efd00c62f08030815b079c056413385220a3a057c4a1015d04be2db8506825b185c233411f88a210fa08dc5df0b71044e30e86ce8203177420540f7895e05d2075c44d054900260db80088177084c05d8ec281d30b941b0824e81cb4a0c12a83870cb1030e0518533096215b418140a98a660a84181408b87da002475a405180a2203a041c0091d6101ee2348a64801303941ed800901f201ec009805301060224045800b002203a410280eb022608d42e8838b23a614e426284b30986111c928847f01ea0ba407b82d70272007c20d82cd0202013452386dd0b56124c061827d0151044e737832d1ced03ae3328e6b1d9e036476b40e980a601ec0748eed018a3c0a045c29b0235020e009808300a63bac03d8ef70cca3b4404586031df5022e77c808b1df61164141851d007603ac09740e58226002407c807b0026014c0ec80e5011204b414d800b0022003c08f8447098604cc92884c5020e0ba2099c1d900a6004c03d8011001e047c11a808b0c063b9208fce6d1b5e0834207825f0b86130408f412d81ca004c332812d0022003c7358ecd020e36e2096c29b02250396089808301ca3b7c77d860304fe3be2089c07b00a6044c074812d0d2a003c77087671b8104b603d811b02470044739411b80f61a54074c0130cca01ec769400981d2002403d801300a6046c74481231d0a0cb474641238cca3a0208dc4eb01d3020c74380831df6044c072828306a21e7c8b284ed04790396009866501063b42004c00901ca3a3409a812c81cb00240728083026a4032072c0831dbd00260918205001203a4301807b01ca004408d808b046904b62758e828237046c73640e9801201ec00980e90cca04ca074c66501d100260918205010604b476f80130056020c03d81d903f603940058011001239c474383131b7d04b60418013025a004c041807b0cca15747f5412d8cca42fa091c07b0226048c03d81351d11048e2758ff6822701ec0418ef681cb0a0c09682e703be1e6c3cf879322ca10140df40c18182028a041c0130cca048c04180530a2604dc102816f0226134c072880c82df003c1c88705026e203425386030116069209bc07b0bfd048e09183ed053601ec781412380f60a6c76940838026199409181d10026020c14d800f0a2604dc0368add0e0904de0298069026e2032041c07b0026014c769816f00d201b40418add050a37b20b7c07b010a3c0a041c06d004e039c041413786a247ac01c413580f61572099c55d1d0104c60368adc824701ec1c8855d0c01046e2ae8e6281d7111412c874a810f00440078dde80f701ec154807b0112021a072c28308b206ba043c01300f6021c0368add01d5021e08d801300f6014c091800f026601b456e813124fa0b9c007806d003645bc0438add026a04dc269809f01c904de0078502826b003c2ab413380da2b746dc4123802601ec0368add024601ec009806d15ba2174166897b016904c61428dbc82470a141e2411b802601ec0368add00a6046c0058011001e05c442b8ddf1bba37847368ddb24fa134c173809f1ced046e08d801300f601b456e8285021605041f68e408237004c03d806d15ba046c1428e16823701ec142801300f601b456e83c481d70a146df40b587da039204fc4590506196a041c34110ba01b40cc847706c649ca03dc0130cca01ec008800b0106014c009809f02e211747358e6f1cda031473b409f801e004400581711dbe173404f8e171bc238ac71b845900b600ec8dd844507c20ffc2f5409f822211147758ed100763bea03dc0130cca014c075807b016a046c06281410b9a027a08dc0b5021f18dc76b40b5816a3b3a075c07b042603ac1f68ee481d7084c76640e989d63f9a01dc03b15a9031622c805b23762c2c2c8409f813e3c2203dc0830e7201ec768409b80562932041c05300d2026c04180c50226021440640e58cf6390a062c0c50026021c1c840c58022002c0298069002639bc0b88e6d010a39da05bc73900b6)) (q (ReplayFast.packedGroup 6 0x3ad202ec6650c360e741d48675039a0a7201cc0e9036600e401380d900ba186c407834b03f60ee417d81a680bb048401c80e901b20f6c0d98421053e023401381e7068e07c403987b5017203dc0e1852900ba1fe43fe84cd0ed2451c3c082ab05ce03fc06781b10379033e79680cf1f2903fe78e918b1fa903de22c8f3b03ae41c40c2828b037e24140e291e701fe1f8c8a240e9804e03a40d080390242009c1ed80f703bd06ce0908039004e06cc00586ef01b205da0d9c027001606cc0d041218072009c0e08665024207e20fdc1cd004d07e601381c101d307340d0407380e60cf419189db01d107060e081f9024200e20fcc1a103e3009c1ed81750d0607ea0f3c4eb007107060e08637007107060d08093004d06ce037865281ef002c30e8077106a46fc07b814702ed048622c84210c1604820a3c07700361314073852f23a60adc29b81e681ef15043f98a770c5611ea01cc039213e009c07b9095028e3f8426981b31e6e116c33e90a7101e0aa417386ab2045051e0138301028d06ce01386650e89051e407874481ef00e484f802706861d1201cceb1017a009c332880f05520d0c0a382e7016600e426980f707e60614799403986860aa4059880f05ce19940e683011fb63c747ea81c1007106be32c82af13ed0606041906c82d3187403b839d07520a741ad414788b2118479941218b2e212c22c8f3281ef14948c040c58e4e0e3c3f48236815301c48b74027804e3ad204fc02908e90216292873e804f009c755403b89c617b2013c027010a031475486830075021601d8683034100ee01380a90076021406c8459013e133425b8519085a20040bb873a813f45140bb8812810b068405c84eb1fb611d417f82cb00520c942cf8f328077009c01d8085011a036427581210a3212dc26680f7013e01b41928680824311642168801020e38144f68f94820f116421687f9228e094c8e3914081ef02341ed84cd01ee027c19280ec813f023425c91450fc6459411e82831c0a3f544288f94810b009c044803b01b207e201dc03b034100f627180a28077009c054808908ea0d5413c85df05fe00a43af82cb1e660c7419282e5052a1a82013c1070152009c7588683007602cc0428ea8807700ec098857509f2134c1b684488077005c0108857060202441d98325028e094c0d985231e75009e08380a9004e383401e906d0bf6426c2e6845900b600ec8dd844507c20ffc1ea800b07d900f60168fdd007a02cc17f8475059600a4192859f1e6900f685083df0c89009e0838459015205a4013809f016600e429285150ff246048b4914709a60f846f3803d1fa9027e2ba84f909a6027c46781e4804f11640c080b30a4a460426680270122021419286671e5900f601e8854804f009c180809102420c940c18734828f3cb40a3907083030ecc0f24169820e1164054802d02d202cc01c85250ff246048b484cd09a60f846f3840105fe1a2c7ef82cb0fba235c36c898882d30f7c0f241478a46199a083c0a9212202a429040d18cd2212457440a987b602a400d8147020e46fc17f820113120b2c3ee845d0c320c9446b868b099a03440b486a1035d051e054837508c602f60f281608153041c05e83db0152173417f83550f1604e40a341698e8a427a095c5d70b9a005c20e81110bea1adc29640bd817a07c40b480bd09d63ad42eb85cd0dd604ac0c08e4d014207860bb83ed1d5106062e685d70dd60342095ceab1d2604ac83881971fc904ae144846103c20cac3d9859f02563f520b4c3db084202a40d040bd80ea150405e84b5096e03b4260830f0666060421e81690b1a13ac13741fb8bbe126a054c0a903f6080400d91bf00ea0dd417687d30432083475c4219a14a19ec84d420d8cfa0832109c4611551083684f9077213a3cd47068461051210043bc41fb83f6080617f84750d9a0b1c1658007005218640ffc3890db61c442218a7708f507ee1ba81f98bbe0bfc1aa875f0fba034e18e82e4815f02bc15d83a901a6047a054c0a9046a118c262801b05fa14bc07a883d24960dec8f740a9815207c623a81f1000e05920f8c2ff03a3074416540a980ea1c8c2a080bd099212d425b80ed01520c3c1998181087a163418141e9897e15e20f3c6f501ea20f40aa40d181a242020f2c67b0cfa42a205ec541096a12dc282807509820c3c05e41a1820e3aba0ccc66503bd062e84786792119058685186792141041e754805301873ae433c8eb6817b0f9c21e40878cfa43aa009c01300560dda03dc3af052d00fe10e919e806300ac03d4013817a066401f8012805f062c2e381a0802702f401780130062041c0614013817a004c043802f0bba139c10982f3135a424c7cc90951c16003410386c0810f02f40f28013817a030c05e802f0b7e1774273827f05e626b40b08087002502f60758293017a12da0f2c02f20d600c601880c283c30cac36141958a8201d40ca41dd83ba434a0efd0990cf2425a0eec67921a106467b286791ec5004e0838013216e42b434690b4820f3cfc0098f32805f108401780c2820739dc0068dc4805f00fc01740358206398a017c421018600d4005802f020e06440bb4115859604540b541d79f0600447f241d1858e1f74172839f068906c60c285290b810646261822f098a474c25982e901ea136c5528179874e47ba083c02f006a) (q (ReplayFast.packedGroup 6 0x1a8400383550d06177c13c80750ebe0d5c069400785fe0b2c1928085099a0d5408d82cd0d06177c13c823302ca1d7c1a2831d07420e041e581fd04620404491905d1c82003c0034075846605043ed91191192048403c8834800f1e0c17382c705961f741668325068a45b426f838103fa14640f981f5000e064a031c0f305c901160118085099a01d407c80630089021617f80950595018e01183550bbe0bfc044875f063a4a0c166868304f20104042808b1c36120403182e481170d5408d91810a32021a042c2cd024a117417240458046004c03a829f06aa0b3434182ff01f201043da80b30556061426683dd010a022c8678e1b08b6003c48280a7008a45b2045c5970022003c70a80d91bb9021627182ff05960d540e6817506ce0e2203ac02301f201d402ac3550bbe0bfc08d81650ebe0c7402a82cb04f2235c1a2868b07020f2c132878b037a0b92031c45d21bd010e02182c68083010404280228083008c00980630082073404582b506aa177c3418ffb059a1a9c6f482891ff2003c2d640418842022405c8013030a01042ef82ff0d060b2c19280a51c4e1a9c00780be814b117c37c404180260bfc34181cd0556384c86184cd001e290408285190081022e00982b51fcd01d62a08075010f12d41aa8393249e0c0a031c02300c602161aa82790bbe0bfc3af831d05ca131422e819d096501a633c90c480c7004c1aa82ff0d06073408d82cb02ca0c9487a90bd1c421b0c52c87b8805b00b40e68fee80ab0bfc2ef8077107218743af82c705960c7409981290795012e31a8efe804701a40118683001e012c6ea80551c56116c37285df005a0f7c0e686a71bd638dc6fc8e170c4638d202ac04b001e0f6c06f86e48097003c052800f00aa012c016800f07be02cc33d8063010a37c2031c00f1c61015600783db01be012e33e808a80471a0c011404385960b34192859a8047018c0348023022e010c02585d100aa3dac7af845908ea000c068405580861ca424682ff05960c94457404b8c3e04e47b58dd51e923da402a89891ecd010e0eb804302be3d22021c04b00860f7c0598ed1075a0504890404b912e132402583250bb60b340e080870b3622bc89040879c2e436486b808721a9045e0318069022e183c0d885d10c2a1e2a0d8c06900c6008c08b813985fe0d5416582cd064a04e486c859b224104e64578728822f0f6c06fc619131206ea021cfeb201640340218dea810f1004104830880c71a0c011806905fe045c03181bf1e9a3d1c22c85150cfa02cc1ef8f5080c7045c17f8063058e0b2c16681b305fe0b2c4c3871907be1b64059868b078e13340d84063805a021c06f80630cfa401c160901481bf00b42ef83df0d4e02cc1e3814101bd021e2ef82ff005a0f6c09c80b307be0d5423a875f010e082c00185d1083d04e61e3812109a63fa208bc2ff022e06fc09c83db03761c7208bc2ff022e06fe16382cb059a06ce19280e080c7134c39d85970fd219f40314117822e04e62f185cd0cfa19ec0d94117805a177c1ed81bb0272021e387808708c211f433e87df21ce438c70f87ff022d06ee17f85df0c3211bc00382c703fe0b2a0d8c597219d04e62e88648804701a41ed82ff0046261c09c82cb0fba0cdc10b41218b2e1f6c42181bf1c5d01a603485bf001e04843418e228243003c341855680470bfc2ef880f004501a603485bf1ea6048433e8f5c82430bfc2ef86a7101e0b12070d1b722da09f407040698b7e3b7c2df80690cfa3ba2034c12100d2176c4c486a70c3616fc0d880bf04d21a220d8d0bf217a430c3e781ca80d304842df81bb00d243e487781d7036101a603485df09921562034c3df00d219ec87b87212211072e1ef80b2837706ec85f90fd21de0cfc154845f112e01a47fa875504fa0d2c08d91da83770bfc40783a2824318644c481d70396048434182ff058e050416681ba83af177c35341cb868604841d541c5830a116c14480bb15ce14648f384b70fc61b9a0e0d0c9221e4444886846109fd061e260853f0c52072c0c3415182ee118c0a841bf8802444a06fc58b13d2400a021c25d14c20c340df87b10086037a0dfc461051218e453041b3a1c206cc87641bd8b8a08d20ddce2503da43fa0d9c5db0dd506c687e90fb036213fa015c02b1f3506c63598f52834f004431b418188b2003c30641618056422a0a9c0111cdd05460078dbc827b11640684125a196120470a410184ba2a140dd40ff84ba18b2074c0111cd9026e0088e76811f004473d408b8cf6391a02fc12500be29d2031ce45145a44aa02ac40104ad00e62db86b7006310642f7402b8056004c01c8eac805700ac018816100560794018c33f101e0b2402e831105c900ae07b81a7005600c400b840f004a17744d685b307320fe2018c0ff017a060401580ff034e02f401890691e5e03a483a87cf00a900c607f81e0805703dc01580970bba0404018840f002e0fe4031808f15b900c607b802b0202177404b80bd04fe03fc09e803102a2026c0458180813708ac7cb906920f2381c7eb809b20f5022e07f80bd0aea05dc045409b824a081c1ca40318bba00c404d84850d721a5c0a941a7817a014c75480f7017a048630c865681ff16fc07b4097812e157207bc0cf0aaa4212037c06f0c3a11b43d383ef07ee0f0440340e99f2e003470340cf8072) (ReplayFast.packedGroup 6 0x7e10e801f00c101fe00e85d5024e0b6c16f82cd035612e400d8033001e01fc72e8065803e26e403240218baa00740d584b9024e0b34069802100fe03bc76780fb021d03be00e85d501a601441f680b1801a36f203fcdc501ba13ac746405b8baa00740d5807f00b601dc0898307016210ea02dc05b1e26016c2ea801d035601fc07a8ed901de3c3a02dc07f003619e473d801d1db613ac7888e9100b6252c0cb8dc911b2398207ac01d0baa18540b9898b0b9201f42f884a081df00742ea812705be0d3c3d9914710aa45040fe82e7019209dc165407f803a175403f80ef01ea3c4c77981011e1d03d603f801b0cf239ec2ea801d035612e409382cd05be03fc07a80f681df00742ea812704d6185c589818901de12ec03e85f30849040629484592302070c26687f9096e45a4286814e80ff0404779801d00fe3b62080c67902023bd2032c4eb00c9040600e8edb00663c42032c13f009a087403040218baa0194010826081ff372406e84eb1d2103f600e801b020600cc05f8ddc81f7007400d800d020600cc6dc40f7802a159409382db009902b658980ef015a08b207ac337134503ce33c8e7a81e301340a1803e81cf004c068405985f20162072c3391345038676f8eeb00663bea06fcef300ff00cc787406580fe00541129287083a1c9426c806481af01fc09540d5801a39c2069c137030e0b52062d0c521a240ec87487f50c6e436a061c8010fd23d3c42790d0817f003473540bb800a059205cced9014b19e476d406183a61c9426c8060807b00f42bc409985022012028c05123762c2c2fe40438286074a00dc01b0012026411a85d50046199400d8099046a175422e84c50966474c0a680090026033c02190730b561a7407d82c30359026600d82e30106006c00482e303dd013e39e91ab0e9100ce2ea845900a246ec58583e10a1e2b52016c143072d006e04f806b0066027c11a85d1005a02ec2e684c5096a006c027835705c2215c174815d02b20b2c16482e7059a12d429984b3099a161428c801303b202640d080b907fe03f425180ab04fa091c0218e09210e13848444099828a133400985b50132029405c83ff01fa128c055827d048e09b452740b987a6035c222849f092610ac38380aa814b16d4052409982a211e4716404f813e004c027808b819e062a027c01b013e131405d82350ba212d401985090a1a0f4c25983ff025e173416e86bb01721334009804f01a2170c1f187e30fd245948d580f104ba030c04c8f06809f027c262801b096a02ec25980330a1208d42e8850d07a60ffc09785cd05ba1aec01684cd0b86004c027808b0cf2431a027c3e30fd246ac0618ed2806702ec04f802d03b2013c1ab84c50966058c26e8032809f02ec04f84c50966133411a85cd0ba212d42c28519005a006c027853308360f4c06b84450b6e0b7435d80230b86004c06280bf08561fdc400899510621cf42d4823b01e2398436380fe817f008c05f84d5040a47340c840c583ba10ac3fc914701863d2c31f90c0809f08d42e884c5096612d42c2854d0b62013a05dc09f098a12cc25a8585037a006c297846301ea031441e80bb0bcd031604f846303b214bc26284b5003603d441e85e7018a034a019c4c50026006c019824901ce01e40ad84b4809f131400d84b323a613742718a4501460f4c299856700f203cc02780e681a7118c29784c50026006c1db831523a60ba401985b701ce03d40bc87e0818b105c22683d2805b027c262801b096a08d425983f10b0a00b40e486ef05d2159c2a6818d06624942016c09f098a12d42598585099a08d41f885cd0b861464009801b004600b42a682dd09ba158c35d83d307fe0314068cee90cf23b9a062c3e30fd246ac06180bf0c7e3962061c9bd05ce1d7a05fd1150cf2445a05dc155077d029e30e81ae814b36e40988e96813f1bec025409b8e321ca204ac61b01a9022e00990c48073175c01c406f802601ba043c5c703d5021600983d080eb054c757406385de069202bc09b1d6901560748eac808b033c0b04043819e422a020c09f0005008e01181ef000641b404180c2805b118c0a340238026033c756400f88b60312001c00f000616fc0678f30801f003c2df800301ed003e00184a70026033c8458161046a474c22e81bd0ba20bf4843908d2112003c331802320e603940a386090f6a406c14f9083030a117c5114023894e003c00985190512008c80d818500ae02ec847853f2105008e00980890cf2423a007cfdd00263f62003cf5d0cf23d6a001c5df05fe008c165800304c60d5404282790089000e011808506aa046c3418003039a0594003802305fe0b2c1928355059a1a0c13c8003008a44dc36d80e123a605ea003c0131e9a3d147a381811b9d000e01182b50046001c044835504f211d42ef82ff0d0602143af811b00060b2c1ee831d010e12bc0ae8062800f001c0208023056a0d5413c85df05fe1a0c04282cd05961334192802d0d4237bc00784810086403c80888c900e900b6011808505fe0d542ef8279056a001c020805500ea00b40e68fe901b2069c7c0400780460d5413c85df05fe0214003808900eb1d7c022c31d05ca11740ce400780460214266804500820bfc16583250d421a0c00380750022003c6f18357046a11742d591d280eb008c0208045010a133417f82cb064a)))) (q (q (ReplayFast.packedGroup 6 0xe2005c00b004b0024002801b0089002e012800b006d00d60798e78804b00d401d85d1003613ac0d580250726146401b800500aa01d408380568077006c01cc00502ee00de1f68f110cf23c3a01ac01b006e00141f680351e2100de002805500ea00cc2858056806b19e436588c11d6d00ce0478eb8804b0d1c26084bf0181008622d87e9100214c441440158baa034a002c1d9013e00142e98613002a0cfc135812d045a0b2c0bf838705620a7200ac09f000a184c2e980210036007400a845101b6009491e86ff054e050c08f402585b6073c1634015813e00143098021003609fc1218031002a00cc1d1809f000a184c4dc85d3003a049c16d81431532013406482b1057a07f400d802104fe090c0188015006600d403f8025007d00d613f86a724fa0d041d982e70d36078c54087a3235614f43b68e8101c604240c1867b0156030a019d0c91f4a436485f90d51c2e11641a94015800a027c54c89b90ba6007409382db009a01f40a19203088a03240fe8031002a00cc01a873b10020fb405b836f0f2900d6219927c8067001404f8a991372174c00e812705b6013403e81432406111406481fd0c26090c13f86a70036040c027828310aa20043cf9165047a0c9404882cb0d362a0428c842b1dba02c401a8fb30802377a018c5d301de2a644dc805a802b001404f801d004209fc0704005813e00141a180150a26008400a8ed0804b00346dc40158062001404f86190486006c0108025018e175400a880d009e20ec33d8ee71e163c1433182130142397a018c005004a006c01080c70042001404f86190486175400a8efb1dbe3bdc77c804f0cc620ec10980a11cad00960428025003617e2012c085000a027c2ea801d0c32090c01283c9006202440548325007646da012c67b004900c633d802501ca44248949013008e390a012c00d1b8d001604f80050baa47ec04a869b101d001601b8033013e009400285cf0042006c00e8039006214b4206803e806f0084012800521b2432400d80330b9e007401c852d081a04f485f4033804a008400d80d7003600840128005006602fc1e240339f4a003406b8e16800b0094002801b0042035a002c0c5006600dc01980250bae027c2e78021003603b400283010122025c02c8a99064a013410f87330072074c36c852d04b21aa41ff823b099a1ecc41b8edc806b006c76e803501e2134c3f483e28067007404f8025018a173c07680050122025c02c8a99009a087c0e98259064a2afc00d810300660e42002c00500360094076809f0b9e00840ec8a99024e26e4026821f114e074c02485cf01ce01940cf80e3015601e48ee4037801602da002c025018a027c1d9806d00160fb400d809f00a20d0400280370306002c93e82e7016a021c33d805f202501b604f8021003600c201dc67b013100c62e7805107660d042eb803b00ca01b429a85cf01ea028c3b28030818b021401285cf01f50216010801b01aa055a012c5d5004900fe33d80c4804b009400e8126804b009428980fc804b03f4042801505b60b7c04f801b01fe013410e803f09b2037c01280970275037e33d8ee70cf6037a07fc33b05f61c4c35f85c7154d03f60108ed1010a03ee00a8021003603ec07040858036021407e80ff0bf1021e00d808681ff19ec76c800d0e721e8c33d8f050c8e3c3a07ec7050109021e1f68756810b008407e8dbf010a0b7c07580210bba172477b82070036008406a871705ce021c165408581fa027c010801b0bba17241d9834105be0074032808501d600ec0368535023a046207ec01d0036008406a80fd21921d1c88840fd804200747688efb00663b7a07dc40f0a56299c296856908a9038e071847281eb16dc20a852c81e3006c027810281b7036c1ea40eb8eca2a3a063c025002a1754075840f0142299c29682d90a220ae406340d581aa36fa077c2db0e8103b62e782db04460752073c5d90baa00740b8840d079a29fc29684cb0d8a2bb2072c01d0baa1d1a056c67b0cfa44ba04fc021013d01b6165816d02d60bec03681a280cb132c15183d880771d0c2b883d88043006c0108051007601861a08aeb0a862ab4076874300c1016e2e980f08077008400d85d5003a06ac0b1834700b601442ea801d024e0b6c072804d0356130415c84170076106a02dc0210baa0074093801b0356058c16684b900b639e474780dd1b8d0186036811480b70e6c02d80dd01e5016e33c8e9080a30b7c55b40218baa007402880610042004c00d8e6d0026008400e85d500a2006c02d801d0baa049c16d82df035613044dc84eb009a04fc15c841b0a720e4a02dcecd1dca14046dd405181ce008600e85d50042018402d402180b6008474b803d004200742ea805b01a63a6c09382db05be0b340d584b9003601440078f2700ca3e3c6ff80dd09d63f3a02dc0211d4a120c010c01d0baa016c0108061867e203c8fd876f015a1a6c04a402180b6008401ec01d0baa049c16d82df035612fc26089b9009a050c03e920308a600f2010c05b0042018203fcfa31f4e03f409e4061803a1754069801b1cd639dc0288e6e804300742ea80d3024e0b6c16f81ab097e130400d80211d9e043c07d89b909d6013409f82b9082e06e2010c5d5003a049c010801b01a60b6c16f807f1dde3bc4776866301de013c41d89b909d6084c026813f1caa) (q (ReplayFast.packedGroup 6 0x3afc155802b001a138c26e80a3091200cc0658497015500ce2e8845304e21932015c0090047004c75e401b8c260cd4380803f0fb900662e88235007a26e435382e5009a0b24163869f0d4e12dc02a835f08a619b4448400f8cf2003a00bcec701b239a2007cebf086e3b2a005c00100363ea2001c1f7033d000600c867900a2006c011800f00161084002801300021cec102802b002e1bbc0368003004202cc88083bd11a100ae007805100460004101800b002638a431b8e4280330064028800f0012004c01582d312f63ba40118051001e002400586370e76008472281db00d900ae0118051001e00240058013225e18dc885401980320142011c051001e004400cc01b0055003e02880050046004c332808a80170144005801b001d002e028800500160664011400b80160142007c00f00a201dc0298036801f0144002800f0066008c00c800f0026014402980388067014402980588033003c028805300b20064007805100a600ca00cc05103b205a401580110b020b9c0c682c7066e0062007c00f00a2014c068401980a200140ec82e504f60ebc14e882c801f00ac0288005019e004403b861d00be0064007804b0226063428c8325009e02848de805d00da1ce426f857d1d11013e0288005019e01dc30e8053009e37241018349130e13ac3a78f0705663a42027c051000a033c03b861d0cf2371c1018349130e13ac3a78f0505663a3a025c05100a6012a007c02b00a20014067801100ee1874029800f0142018474f857d0e9e04d402784eb0ec1003e30e800f130e3a7a007c051000a033c0298205001e192c28b86631d41013e033867920b6013c1598e0280cf416470082050565006630e8051000a0764053839d074e00640b4405f80a2014c37d405d80b614dc089402b80a20014015805d0cf239e202ec0091cf50146028805f00b9018e1c984e302cd017e03182f7066e0b2a028c05100bb01ec76080131d7a3b2402f8ebf00fa19e4765834b0cca01c402e8067077101f611986791d961754041405f80be0d0c039c0811d95017e02f8050809f0024027402580260092001c00300e501862e687d08087002404d40298052000a018c6a70062481c020801d008500c62e88031046a022454c806080631a9c93e83410c2600fc13f8025068249f4353869b1502146413f810b0ba21c0442e831106ea3afc764808700f642e485d8459085a1fe48b483e107fe100470884890062005c03e82e5098e0f5a043c67b216500fe34d86e0805b007416789870bae175416f81ab009a00b4260821f03a60aec1338847014600fc1c985390c3d02160388067010a13ac7bf408580e2003407c808513720d940c7819b1f0a0614764807108b61084009829f1f3e289c04686850cfe12fc4f88a8f144902162e685d71f3e47ec7ce81c5005e3e12006cec7029a1744038800d005e13ac7c28f7f038a020a006c14d00e2116c009860d0022003402280311b6d020e76380651d7e08d400980830c6e00440228ebb010a00346db40859372104407b4083846a39a2040c6791d9101fe110800280fb48f42bb407b8cf63b2203ccebb04ba3b1203ac39f00f501be16f806f071201d4165406d80da397a037c21500dd01d61c6838504220f2a036c67900da3982038c06d1e8619e47a0406d80da000c9038a99042201be17782ff06aa0f2c165838d04e60e22036c0571c9d019605d80d280af001400480228087174c17788c900ae010a023c0472155017e0e3841105de16ba00ac0bb0029016e00b82cf02aa044202cc54700dd014e002805280af083c0a182110e0210d202ac1e9096501460498002809f08141018e3e809322f45448572808f00148398009218d00fe2f3839280770044734403580220002019c0130065001e01a800700121bea003c007006a0024009804a806b001c0028013048900ce384860e801f100c795400b80123bd433c8ef2800f001c002800b0046003c01d803f0036002401980e902fa248c0234033801200cc01a4047a1f219f48814035806a43ea019c01b0012001412e8599009200ca01fc01b000a008c3938149077620ec166804f008e185422885d1007e19f404088ad04b2193477d86610425011e00d8046809f001401183bb059a006c12e88ad007e012600886790cfa3f02023c0090b123f1433e8fbc807700ec002802307760b3400d8009008e171c2e286150092013c78686791e15013e002825d0b2a22b43d9840700ad01261dd82cd0092013c0be8f00809f004473a404984ba1d4c45682050245011e1dd852f003600241198005032a22840e882e712ee25d412c825d023e3c341198679065608fa007c00f000a008c0048e60801f19e472f40078016003c003803b803600140118009029200ec2c48fae807719e42c48fac800f00140118009000d003e005800f000a008c004803b008e05242c4801b0eba3f0a023c6fd1edd00fe0028023001200cc3398e608077001401180090cfa00ec0a485890036129201dc6790cfa3db2007c00f000a008c00483ed0e7205247bc86791eed003e00d800500460024008803b0cf23c6c0078fb880773edc0078f18806f02740b78923015d00d633e91068017002c01b8009003600ec0088034806f001401b81ef010500ee00483ed007302b477d4037800a02f2005c00b00e22b74002801b00a6) (ReplayFast.packedGroup 4 0x173c00e80ed024e0bec016400d80320032007c07f05b609ca006c00d000e008a005c019001e001c0058022801f002c00980011d99002e00c800b001e009c01486791d9601ac00e85d51cd206ac25c84eb024e0b6c09f8e7f024e0b6c1668a990006000406e89b9009a007c6db400b801e009c0148025001601c414484610cf23b2c00082990006004c00e85d5002a06ac14f84c10092049c58380eb0cfe2c12007c003004e033c0008079004e000c7628025004e003c75f84590016000c01480cf0cf23b2c01780b306ca005c06680110aa22b54216802105a6166a010c003064a0b244ed82e507520d8c1b08671029606a200bc027002d003e00580250052009c0108421001d00860678003000201c433c8ecb004218a403c84cd14c224a44a6402180e23afc01083cf010900a67648027800e002a012c00b000e00a2005c0010016009c00280010049002e015801900623b241028035001500c60008ebb00120292015c00121c200c406780010cf2438c004802a80630004002802b803242c2014c0191d8d009600c8eba8007000c0128007003201ca012c0030037000405c401988ea0bfc1aa806f00510036000801300d2011a001c03d0ba201943a686a7046a184c0188001002626e400d8019075e13ac3c5810b004a0bc4001804500ea))) (q (ReplayFast.packedGroup 2 0xb1c00185db001d000e000800b0bae018c1658003067649f43ee82c70b9a08d42c386b9005a0b92001c073000e006a000c003001a004406780010016173400980070012043430f801500b606d41e140158a6e0e4a009c019001617347648235001a004406780190006000403c803b0af6006473440118016) (q (ReplayFast.packedGroup 1 0x19e40008efc8017000402880031dfd00162898001001641dc0028019215d002e00081b70082010c004c07b00023b02001c66500ad000600580010596) (ReplayFast.packedGroup 0 0x400c80088003001c002800100a2000c37d40018016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36637 : (runProg 6 (evenMask 217) (s36637,get4 s36637 0) p36637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h70 h73 h89 h98 h119 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36637 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3670,Z7371,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z991,Z5258,Z991,Z991⟩,⟨Z1828,(R (R Z5956 u6 6) u70 70),Z1828,Z1828⟩,⟨Z2672,(R Z6790 u122 122),Z2672,Z2672⟩⟩,⟨⟨Z310,Z4744,Z7511,Z310⟩,⟨Z1160,Z5386,Z1160,Z1160⟩,⟨(R u48 Z2035 48),Z6124,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2949 57),(R (R Z6920 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z531,Z4927,(R Z7784 u122 122),Z531⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5561,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R u48 Z2260 48),Z6372,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3193,(R (R Z7022 u6 6) u70 70),Z3193,Z3193⟩⟩,⟨⟨(R Z723 u70 70),Z5110,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1600 96),Z5746,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),(R Z6644 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3446,Z7176,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7405,(R u65 Z116 65)⟩,⟨Z1029,Z5287,Z1029,Z1029⟩,⟨Z1871,Z6003,Z1871,Z1871⟩,⟨Z2734,Z6848,Z2734,Z2734⟩⟩,⟨⟨Z345,Z4779,(R Z7549 u122 122),Z345⟩,⟨(R u32 Z1209 32),Z5413,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),Z6182,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R (R Z6941 u6 6) u70 70),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R Z564 u73 73),Z4985,(R Z7823 u119 119),(R Z564 u73 73)⟩,⟨(R u96 Z1457 96),Z5582,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2311,Z6426,Z2311,Z2311⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7068,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z774,Z5146,Z774,Z774⟩,⟨(R u96 Z1645 96),Z5784,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2468 48),Z6688,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3503,Z7229,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z159,Z3829,Z7455,Z159⟩,⟨Z1071,Z5313,Z1071,Z1071⟩,⟨(R Z1922 u97 97),(R (R Z6040 u6 6) u70 70),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2776,(R Z6874 u119 119),Z2776,Z2776⟩⟩,⟨⟨Z386,Z4822,Z7654,Z386⟩,⟨(R u96 Z1247 96),Z5473,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2167 98),Z6262,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3108,(R (R Z6964 u6 6) u70 70),Z3108,Z3108⟩⟩,⟨⟨Z616,Z5043,Z616,Z616⟩,⟨(R u89 Z1511 89),Z5666,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2339,(R Z6478 u119 119),Z2339,Z2339⟩,⟨Z3333,(R Z7104 u122 122),Z3333,Z3333⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5193,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u98 Z1751 98),Z5826,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u112 Z2487 112),(R (R Z6725 u6 6) u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3534,(R Z7275 u122 122),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z188,Z3876,Z7482,Z188⟩,⟨(R Z1118 u6 6),Z5358,(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1996,(R (R Z6080 u6 6) u70 70),Z1996,Z1996⟩,⟨Z2840,(R (R Z6900 u6 6) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z497,Z4902,(R Z7675 u122 122),Z497⟩,⟨(R u89 Z1339 89),Z5524,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2226,Z6316,Z2226,Z2226⟩,⟨(R Z3153 u121 121),(R (R Z7003 u6 6) u70 70),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z659,Z5067,Z659,Z659⟩,⟨(R u96 Z1556 96),Z5714,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),Z6600,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3397,(R Z7148 u119 119),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5225,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5859,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2617 113),Z6757,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3644,(R Z7316 u119 119),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3679,Z7377,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1005,Z5262,Z1005,Z1005⟩,⟨(R u98 Z1845 98),Z5966,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2676,Z6797,Z2676,Z2676⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4749,Z7534,(R (R Z326 u3 3) u5 5)⟩,⟨Z1164,Z5394,Z1164,Z1164⟩,⟨(R u48 Z2044 48),Z6140,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2959,(R (R Z6926 u6 6) u70 70),Z2959,Z2959⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4932,(R (R Z7791 u119 119) u122 122),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5565,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),(R Z6390 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3210 u122 122),(R (R (R Z7027 u6 6) u70 70) u119 119),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z737,Z5116,Z737,Z737⟩,⟨(R u96 Z1604 96),Z5750,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2430 112),Z6656,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3455,Z7193,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,Z7414,(R u65 Z126 65)⟩,⟨Z1037,Z5291,Z1037,Z1037⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6012,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2754,(R Z6853 u122 122),Z2754,Z2754⟩⟩,⟨⟨Z349,Z4784,(R Z7565 u122 122),Z349⟩,⟨(R u32 Z1218 32),Z5417,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u57 Z2086 57),Z6200,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u123 (R Z3051 u121 121) 123),(R (R Z6946 u6 6) u70 70),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z569,Z5008,(R (R Z7837 u119 119) u122 122),Z569⟩,⟨Z1482,Z5586,Z1482,Z1482⟩,⟨Z2315,(R Z6436 u119 119),Z2315,Z2315⟩,⟨Z3317,(R Z7079 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5164,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5792,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R Z6700 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3510,(R Z7235 u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z172,Z3854,Z7460,Z172⟩,⟨Z1082,Z5325,Z1082,Z1082⟩,⟨(R Z1948 u6 6),(R (R Z6048 u6 6) u70 70),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2781,(R (R Z6884 u6 6) u70 70),Z2781,Z2781⟩⟩,⟨⟨Z404,Z4846,Z7660,Z404⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5486,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u98 Z2180 98),Z6272,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3115,(R (R (R Z6968 u6 6) u70 70) u122 122),Z3115,Z3115⟩⟩,⟨⟨Z622,Z5053,Z622,Z622⟩,⟨(R u32 Z1521 32),Z5679,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2343,Z6492,Z2343,Z2343⟩,⟨Z3341,Z7111,Z3341,Z3341⟩⟩,⟨⟨Z924,Z5198,Z924,Z924⟩,⟨(R u98 Z1755 98),Z5831,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R Z6730 u6 6) u70 70),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3579,(R Z7291 u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z192,Z3880,Z7489,Z192⟩,⟨Z1126,Z5363,Z1126,Z1126⟩,⟨Z2010,(R (R (R Z6090 u6 6) u70 70) u122 122),Z2010,Z2010⟩,⟨Z2866,(R (R Z6904 u6 6) u70 70),Z2866,Z2866⟩⟩,⟨⟨Z501,Z4906,(R (R Z7682 u119 119) u122 122),Z501⟩,⟨Z1368,Z5538,Z1368,Z1368⟩,⟨Z2230,Z6324,Z2230,Z2230⟩,⟨(R Z3157 u121 121),(R (R Z7008 u6 6) u70 70),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z666 u73 73),Z5071,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1561 96),Z5728,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),Z6608,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3424,Z7153,Z3424,Z3424⟩⟩,⟨⟨Z968,Z5231,Z968,Z968⟩,⟨Z1797,Z5864,Z1797,Z1797⟩,⟨Z2647,Z6770,Z2647,Z2647⟩,⟨Z3651,Z7335,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3710,(R Z7388 u119 119),(R u1 Z43 1)⟩,⟨Z1017,Z5266,Z1017,Z1017⟩,⟨Z1853,Z5980,Z1853,Z1853⟩,⟨Z2680,Z6811,Z2680,Z2680⟩⟩,⟨⟨Z332,Z4757,Z7539,Z332⟩,⟨Z1185,Z5403,Z1185,Z1185⟩,⟨(R u48 Z2050 48),Z6148,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u123 Z3031 123),(R (R Z6931 u6 6) u70 70),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z548,Z4939,(R Z7799 u119 119),Z548⟩,⟨(R u96 Z1440 96),Z5573,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),Z6402,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u123 Z3249 123),(R (R (R Z7033 u6 6) u70 70) u119 119),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨Z741,Z5138,Z741,Z741⟩,⟨(R u32 Z1628 32),Z5766,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),(R Z6664 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,(R Z7199 u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,Z7425,(R u65 Z130 65)⟩,⟨Z1041,Z5303,Z1041,Z1041⟩,⟨Z1901,(R Z6020 u122 122),Z1901,Z1901⟩,⟨Z2764,(R Z6860 u122 122),Z2764,Z2764⟩⟩,⟨⟨Z353,Z4793,Z7572,Z353⟩,⟨(R u96 Z1232 96),Z5426,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6214,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z3075 u59 59),(R (R Z6952 u6 6) u70 70),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z588,Z5031,Z588,Z588⟩,⟨(R u89 Z1497 89),Z5628,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2327,Z6460,Z2327,Z2327⟩,⟨Z3322,Z7086,Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5178,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5807,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R (R Z6715 u6 6) u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3517,Z7265,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z177,Z3862,(R Z7471 u122 122),Z177⟩,⟨(R Z1090 u81 81),Z5332,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u98 Z1956 98),(R (R Z6056 u6 6) u70 70),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2785,(R (R Z6889 u6 6) u70 70),Z2785,Z2785⟩⟩,⟨⟨Z471,Z4862,(R Z7664 u122 122),Z471⟩,⟨Z1325,Z5503,Z1325,Z1325⟩,⟨Z2198,(R Z6282 u122 122),Z2198,Z2198⟩,⟨(R u57 Z3124 57),(R (R Z6975 u6 6) u70 70),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5059,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5699,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),Z6576,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3359,Z7117,Z3359,Z3359⟩⟩,⟨⟨(R Z931 u81 81),Z5207,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5836,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6739,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3614,(R Z7304 u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3886,Z7500,(R u65 Z233 65)⟩,⟨(R Z1142 u70 70),Z5370,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2021,Z6102,Z2021,Z2021⟩,⟨(R Z2888 u119 119),(R (R Z6910 u6 6) u70 70),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R Z506 u73 73),Z4916,Z7770,(R Z506 u73 73)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5543,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u123 Z2235 123),(R Z6340 u122 122),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3175,(R (R (R Z7012 u6 6) u70 70) u119 119),Z3175,Z3175⟩⟩,⟨⟨Z671,Z5084,Z671,Z671⟩,⟨(R u32 Z1576 32),Z5733,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),(R Z6620 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3432,(R Z7159 u119 119),Z3432,Z3432⟩⟩,⟨⟨Z979,Z5239,Z979,Z979⟩,⟨Z1801,Z5869,Z1801,Z1801⟩,⟨Z2660,(R Z6776 u122 122),Z2660,Z2660⟩,⟨Z3656,(R Z7340 u122 122),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3756,Z7399,(R u65 Z69 65)⟩,⟨Z1024,Z5272,Z1024,Z1024⟩,⟨(R u98 Z1858 98),Z5998,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2724 113),Z6823,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z340,Z4773,Z7545,Z340⟩,⟨(R Z1197 u119 119),Z5409,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u112 Z2065 112),(R Z6156 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 Z3042 123),(R (R Z6937 u6 6) u70 70),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R Z559 u73 73),Z4967,(R Z7808 u119 119),(R Z559 u73 73)⟩,⟨(R u96 Z1450 96),Z5578,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,Z6418,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7050 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z761,Z5142,Z761,Z761⟩,⟨(R u32 Z1636 32),Z5777,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),(R Z6676 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3495,Z7207,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z154,Z3824,(R Z7430 u119 119),Z154⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5308,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1912,(R (R Z6032 u6 6) u70 70),Z1912,Z1912⟩,⟨Z2772,(R Z6866 u122 122),Z2772,Z2772⟩⟩,⟨⟨(R Z374 u6 6),Z4816,Z7612,(R Z374 u6 6)⟩,⟨(R u96 Z1241 96),Z5453,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨(R u123 Z3087 123),(R (R Z6958 u6 6) u70 70),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z605,Z5039,Z605,Z605⟩,⟨(R u89 Z1504 89),Z5647,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2333,Z6468,Z2333,Z2333⟩,⟨Z3326,(R Z7092 u122 122),Z3326,Z3326⟩⟩,⟨⟨Z895,Z5186,Z895,Z895⟩,⟨(R u96 Z1657 96),Z5815,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),(R (R Z6719 u6 6) u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3524,Z7271,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z184,Z3868,(R Z7476 u122 122),Z184⟩,⟨Z1095,Z5337,Z1095,Z1095⟩,⟨Z1989,(R (R Z6072 u6 6) u70 70),Z1989,Z1989⟩,⟨Z2797,(R (R Z6895 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z476,Z4879,(R Z7669 u119 119),Z476⟩,⟨Z1333,Z5508,Z1333,Z1333⟩,⟨(R Z2214 u59 59),Z6300,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3146,(R (R (R Z6979 u6 6) u70 70) u122 122),Z3146,Z3146⟩⟩,⟨⟨Z648,Z5063,Z648,Z648⟩,⟨(R u96 Z1546 96),Z5706,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R Z6586 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3392,(R Z7141 u119 119),Z3392,Z3392⟩⟩,⟨⟨Z936,Z5214,Z936,Z936⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5853,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2604 113),(R Z6745 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3618,Z7311,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4736,Z7506,(R Z244 u70 70)⟩,⟨(R Z1146 u70 70),Z5376,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z2027 u119 119),Z6116,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R (R (R Z6914 u6 6) u70 70) u122 122),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z512,Z4923,Z7776,Z512⟩,⟨(R u89 Z1398 89),Z5550,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2249 48),Z6352,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,(R (R Z7017 u6 6) u70 70),Z3181,Z3181⟩⟩,⟨⟨(R Z695 u6 6),Z5098,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1580 32),Z5742,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),Z6632,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3437,(R Z7169 u119 119),Z3437,Z3437⟩⟩,⟨⟨(R Z986 u81 81),Z5247,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1814 u97 97),(R (R Z5879 u6 6) u70 70),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2668,Z6786,Z2668,Z2668⟩,⟨Z3663,Z7365,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z7372,(R u65 Z19 65)⟩,⟨Z992,Z5259,Z992,Z992⟩,⟨(R Z1839 u34 34),Z5958,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2673,Z6792,Z2673,Z2673⟩⟩,⟨⟨Z320,Z4745,Z7531,Z320⟩,⟨Z1161,Z5389,Z1161,Z1161⟩,⟨(R u48 Z2038 48),Z6134,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2952 57),(R (R Z6923 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4928,Z7786,(R (R Z533 u3 3) u9 9)⟩,⟨(R u123 Z1406 123),Z5562,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u48 Z2261 48),Z6378,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3206 u122 122),(R (R (R Z7023 u6 6) u70 70) u119 119),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z724,Z5111,Z724,Z724⟩,⟨(R u96 Z1601 96),Z5747,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),Z6650,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3451,Z7187,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7407 u119 119),(R u65 Z117 65)⟩,⟨Z1030,Z5288,Z1030,Z1030⟩,⟨Z1873,Z6004,Z1873,Z1873⟩,⟨Z2748,Z6849,Z2748,Z2748⟩⟩,⟨⟨Z346,Z4781,Z7551,Z346⟩,⟨(R u32 Z1210 32),Z5414,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),Z6184,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 (R Z3047 u121 121) 123),(R (R (R Z6942 u6 6) u70 70) u119 119),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z565,Z4992,(R (R Z7827 u119 119) u122 122),Z565⟩,⟨(R u96 Z1458 96),Z5583,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,Z6428,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7076,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z775,Z5147,Z775,Z775⟩,⟨(R u96 Z1646 96),Z5785,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R (R Z6690 u119 119) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3505,Z7230,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z7456,Z160⟩,⟨Z1076,Z5322,Z1076,Z1076⟩,⟨(R Z1923 u97 97),(R (R Z6042 u6 6) u70 70),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2777,(R (R Z6878 u119 119) u122 122),Z2777,Z2777⟩⟩,⟨⟨Z389,Z4825,(R Z7656 u119 119),Z389⟩,⟨(R u89 Z1281 89),Z5476,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2169,Z6264,Z2169,Z2169⟩,⟨Z3109,(R (R Z6965 u6 6) u70 70),Z3109,Z3109⟩⟩,⟨⟨Z617,Z5044,Z617,Z617⟩,⟨Z1512,Z5668,Z1512,Z1512⟩,⟨Z2340,(R Z6480 u119 119),Z2340,Z2340⟩,⟨Z3335,Z7106,Z3335,Z3335⟩⟩,⟨⟨Z920,Z5194,Z920,Z920⟩,⟨(R u98 Z1752 98),Z5827,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2506 113),(R (R Z6726 u6 6) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,Z7277,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z189,Z3877,(R (R Z7483 u119 119) u122 122),Z189⟩,⟨(R Z1119 u6 6),Z5359,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1997,(R (R Z6084 u6 6) u70 70),Z1997,Z1997⟩,⟨Z2841,(R (R Z6901 u6 6) u70 70),Z2841,Z2841⟩⟩,⟨⟨Z498,Z4903,Z7677,Z498⟩,⟨(R u89 Z1341 89),Z5532,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u123 Z2227 123),Z6318,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R Z3154 u121 121),(R (R Z7004 u6 6) u70 70),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z660,Z5068,Z660,Z660⟩,⟨(R u96 Z1557 96),Z5720,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),Z6602,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3399,(R Z7149 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5227,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5861,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2628,(R Z6760 u119 119),Z2628,Z2628⟩,⟨Z3645,(R Z7317 u122 122),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3701,Z7378,Z35⟩,⟨Z1014,Z5263,Z1014,Z1014⟩,⟨(R u98 Z1846 98),Z5974,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2677,Z6798,Z2677,Z2677⟩⟩,⟨⟨Z328,Z4750,(R Z7535 u119 119),Z328⟩,⟨Z1167,Z5395,Z1167,Z1167⟩,⟨(R u48 Z2045 48),Z6142,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,(R (R Z6927 u6 6) u70 70),Z2962,Z2962⟩⟩,⟨⟨Z544,Z4933,(R Z7795 u122 122),Z544⟩,⟨(R u32 Z1430 32),Z5569,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),(R Z6392 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R (R (R Z7028 u6 6) u70 70) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z738,Z5127,Z738,Z738⟩,⟨(R u96 Z1605 96),Z5751,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),(R Z6658 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,Z7196,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R Z7419 u119 119),(R u65 Z127 65)⟩,⟨Z1038,Z5293,Z1038,Z1038⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6014 u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6856,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z350,Z4785,Z7569,Z350⟩,⟨(R u32 Z1219 32),Z5420,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u57 Z2095 57),Z6202,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3066,(R (R Z6947 u6 6) u70 70),Z3066,Z3066⟩⟩,⟨⟨Z573,Z5015,(R Z7839 u119 119),Z573⟩,⟨Z1486,Z5597,Z1486,Z1486⟩,⟨Z2317,(R Z6440 u122 122),Z2317,Z2317⟩,⟨Z3319,Z7081,Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5167,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5794,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),(R Z6708 u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3512,Z7258,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z173,Z3859,Z7468,Z173⟩,⟨Z1083,Z5328,Z1083,Z1083⟩,⟨(R (R Z1950 u6 6) u34 34),(R (R Z6050 u6 6) u70 70),(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨Z2782,(R (R Z6886 u6 6) u70 70),Z2782,Z2782⟩⟩,⟨⟨(R Z405 u70 70),Z4848,Z7661,(R Z405 u70 70)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5487,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2185 u122 122),Z6274,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3117 57),(R (R Z6970 u6 6) u70 70),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z628,Z5056,Z628,Z628⟩,⟨(R u32 Z1522 32),Z5692,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2344,Z6570,Z2344,Z2344⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩,⟨⟨Z926,Z5200,Z926,Z926⟩,⟨(R u98 Z1756 98),Z5832,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2549 113),Z6731,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,Z7293,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z193,Z3881,Z7493,Z193⟩,⟨Z1128,Z5365,Z1128,Z1128⟩,⟨Z2014,(R (R (R Z6092 u6 6) u70 70) u122 122),Z2014,Z2014⟩,⟨Z2879,(R (R Z6905 u6 6) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z502,Z4907,(R Z7684 u119 119),Z502⟩,⟨(R (R Z1383 u25 25) u59 59),Z5539,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u123 Z2231 123),Z6328,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3158,(R (R Z7009 u6 6) u70 70),Z3158,Z3158⟩⟩,⟨⟨(R Z667 u73 73),Z5072,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1573 32),Z5729,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z6612,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3427,(R Z7154 u119 119),Z3427,Z3427⟩⟩,⟨⟨Z970,Z5233,Z970,Z970⟩,⟨Z1798,Z5865,Z1798,Z1798⟩,⟨Z2648,Z6772,Z2648,Z2648⟩,⟨Z3652,Z7336,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3716,(R (R Z7392 u119 119) u122 122),(R u65 Z63 65)⟩,⟨Z1018,Z5267,Z1018,Z1018⟩,⟨Z1854,Z5982,Z1854,Z1854⟩,⟨(R u113 Z2712 113),Z6820,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z334,Z4760,Z7540,Z334⟩,⟨Z1186,Z5404,Z1186,Z1186⟩,⟨(R u112 Z2058 112),Z6150,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 Z3032 123),(R (R Z6932 u6 6) u70 70),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z555,Z4942,(R Z7804 u119 119),Z555⟩,⟨(R u96 Z1444 96),Z5574,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),Z6404,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u123 Z3250 123),(R (R (R Z7035 u6 6) u70 70) u122 122),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨Z742,Z5139,Z742,Z742⟩,⟨(R u32 Z1629 32),Z5767,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),Z6670,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3488,Z7201,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3820,Z7427,Z139⟩,⟨Z1042,Z5304,Z1042,Z1042⟩,⟨Z1905,Z6026,Z1905,Z1905⟩,⟨Z2768,Z6863,Z2768,Z2768⟩⟩,⟨⟨Z359,Z4801,Z7598,Z359⟩,⟨(R u96 Z1235 96),Z5427,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6220 u119 119),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z3077 u59 59),(R (R Z6954 u6 6) u70 70),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z590,Z5035,Z590,Z590⟩,⟨(R u89 Z1498 89),Z5638,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2328,Z6462,Z2328,Z2328⟩,⟨Z3323,Z7087,Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5183,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5809,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),(R (R Z6716 u6 6) u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3519,Z7266,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z178,Z3863,Z7473,Z178⟩,⟨(R Z1091 u81 81),Z5334,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u98 Z1962 98),(R (R Z6066 u6 6) u70 70),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2786,(R (R Z6892 u6 6) u70 70),Z2786,Z2786⟩⟩,⟨⟨Z472,Z4875,Z7666,Z472⟩,⟨Z1327,Z5504,Z1327,Z1327⟩,⟨Z2204,(R Z6284 u122 122),Z2204,Z2204⟩,⟨Z3135,(R (R Z6976 u6 6) u70 70),Z3135,Z3135⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5060,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5701,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),Z6578,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3384,Z7138,Z3384,Z3384⟩⟩,⟨⟨(R Z932 u81 81),Z5208,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5837,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2555 113),Z6740,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,Z7306,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4733,Z7503,(R u65 Z237 65)⟩,⟨Z1143,Z5371,Z1143,Z1143⟩,⟨(R Z2024 u119 119),Z6106,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2890 u119 119),(R (R Z6911 u6 6) u70 70),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z507 u73 73),Z4917,Z7771,(R Z507 u73 73)⟩,⟨Z1394,Z5545,Z1394,Z1394⟩,⟨Z2237,Z6346,Z2237,Z2237⟩,⟨Z3176,(R (R (R Z7013 u6 6) u70 70) u122 122),Z3176,Z3176⟩⟩,⟨⟨Z677,Z5088,Z677,Z677⟩,⟨(R u32 Z1577 32),Z5738,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),Z6626,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3433,(R Z7160 u122 122),Z3433,Z3433⟩⟩,⟨⟨(R Z983 u81 81),Z5241,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1809,Z5870,Z1809,Z1809⟩,⟨Z2661,Z6779,Z2661,Z2661⟩,⟨Z3658,Z7342,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3758,Z7402,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1025,Z5277,Z1025,Z1025⟩,⟨(R u98 Z1859 98),Z6000,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2725 113),(R Z6825 u119 119),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,Z4774,Z7546,Z341⟩,⟨(R Z1198 u119 119),Z5410,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2067 112),(R Z6160 u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 Z3043 123),(R (R Z6938 u6 6) u70 70),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R Z560 u73 73),Z4971,(R Z7809 u122 122),(R Z560 u73 73)⟩,⟨(R u96 Z1451 96),Z5579,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2304,Z6420,Z2304,Z2304⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7052,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z771,Z5143,Z771,Z771⟩,⟨(R u32 Z1642 32),Z5778,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),(R Z6678 u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3498,(R Z7211 u119 119),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z156,Z3825,(R Z7431 u122 122),Z156⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5309,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1918 u97 97),(R (R Z6034 u6 6) u70 70),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2773,Z6868,Z2773,Z2773⟩⟩,⟨⟨(R Z377 u6 6),Z4818,(R Z7614 u119 119),(R Z377 u6 6)⟩,⟨(R u96 Z1242 96),Z5459,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2159,Z6246,Z2159,Z2159⟩,⟨(R Z3104 u122 122),(R (R Z6959 u6 6) u70 70),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z612,Z5040,Z612,Z612⟩,⟨(R u89 Z1505 89),Z5649,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2334,Z6470,Z2334,Z2334⟩,⟨Z3327,Z7094,Z3327,Z3327⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5188,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5816,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),(R (R Z6722 u6 6) u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3525,Z7272,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z185,Z3873,Z7478,Z185⟩,⟨Z1100,Z5338,Z1100,Z1100⟩,⟨Z1990,(R (R Z6074 u6 6) u70 70),Z1990,Z1990⟩,⟨Z2807,(R (R Z6896 u6 6) u70 70),Z2807,Z2807⟩⟩,⟨⟨Z477,Z4880,(R Z7670 u122 122),Z477⟩,⟨(R u89 Z1335 89),Z5513,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2217,Z6302,Z2217,Z2217⟩,⟨Z3147,(R (R Z6981 u6 6) u70 70),Z3147,Z3147⟩⟩,⟨⟨Z653,Z5064,Z653,Z653⟩,⟨(R u96 Z1547 96),Z5707,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R Z6588 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3393,(R Z7142 u122 122),Z3393,Z3393⟩⟩,⟨⟨Z941,Z5217,Z941,Z941⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z6748,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3619,Z7312,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z300,Z4737,Z7507,Z300⟩,⟨(R Z1147 u70 70),Z5377,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z2028 u119 119),Z6118,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z6916 u6 6) u70 70),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z518,Z4924,Z7777,Z518⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5558,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R u48 Z2254 48),Z6356,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,(R (R (R Z7018 u6 6) u70 70) u119 119),Z3182,Z3182⟩⟩,⟨⟨(R Z697 u6 6),Z5100,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1581 32),Z5743,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),Z6636,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3439,(R Z7171 u122 122),Z3439,Z3439⟩⟩,⟨⟨(R Z988 u81 81),Z5248,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1815 u97 97),Z5930,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2669,Z6787,Z2669,Z2669⟩,⟨Z3665,(R Z7366 u119 119),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7373 u119 119),(R u65 Z20 65)⟩,⟨Z993,Z5260,Z993,Z993⟩,⟨Z1843,Z5960,Z1843,Z1843⟩,⟨Z2674,Z6793,Z2674,Z2674⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4746,Z7532,(R (R Z321 u3 3) u5 5)⟩,⟨Z1162,Z5392,Z1162,Z1162⟩,⟨(R u48 Z2039 48),Z6136,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2953 57),(R (R Z6924 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4929,(R Z7787 u119 119),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5563,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z6380,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3207 u122 122),(R (R (R Z7024 u6 6) u70 70) u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z735,Z5113,Z735,Z735⟩,⟨(R u96 Z1602 96),Z5748,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2428 112),Z6652,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,Z7189,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R Z7408 u122 122),(R u65 Z118 65)⟩,⟨Z1031,Z5289,Z1031,Z1031⟩,⟨(R (R Z1892 u33 33) u53 53),Z6006,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2749,Z6851,Z2749,Z2749⟩⟩,⟨⟨Z347,Z4782,(R Z7554 u122 122),Z347⟩,⟨(R u32 Z1215 32),Z5415,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z6186,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 (R Z3048 u121 121) 123),(R (R (R Z6943 u6 6) u70 70) u122 122),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z567,Z5001,(R Z7829 u119 119),Z567⟩,⟨Z1466,Z5584,Z1466,Z1466⟩,⟨Z2313,Z6432,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7077,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z777,Z5152,Z777,Z777⟩,⟨(R u96 Z1647 96),Z5787,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R (R Z6692 u119 119) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3506,Z7231,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3831,(R Z7457 u119 119),Z161⟩,⟨Z1077,Z5323,Z1077,Z1077⟩,⟨Z1924,(R (R Z6044 u6 6) u70 70),Z1924,Z1924⟩,⟨Z2778,(R Z6880 u119 119),Z2778,Z2778⟩⟩,⟨⟨(R Z401 u70 70),Z4839,(R Z7657 u122 122),(R Z401 u70 70)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5480,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u98 Z2171 98),Z6267,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u57 Z3111 57),(R (R Z6966 u6 6) u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z618,Z5045,Z618,Z618⟩,⟨Z1516,Z5669,Z1516,Z1516⟩,⟨Z2341,(R Z6482 u122 122),Z2341,Z2341⟩,⟨Z3337,Z7109,Z3337,Z3337⟩⟩,⟨⟨Z921,Z5196,Z921,Z921⟩,⟨(R u98 Z1753 98),Z5828,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2507 113),(R (R (R Z6727 u6 6) u70 70) u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z7286,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z190,Z3878,(R Z7485 u119 119),Z190⟩,⟨(R Z1121 u6 6),Z5360,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2004,(R (R (R Z6086 u6 6) u70 70) u119 119),Z2004,Z2004⟩,⟨Z2864,(R (R Z6902 u6 6) u70 70),Z2864,Z2864⟩⟩,⟨⟨Z499,Z4904,(R Z7678 u119 119),Z499⟩,⟨(R Z1359 u122 122),Z5534,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2228,Z6320,Z2228,Z2228⟩,⟨Z3155,(R (R (R Z7005 u6 6) u70 70) u119 119),Z3155,Z3155⟩⟩,⟨⟨Z664,Z5069,Z664,Z664⟩,⟨(R u96 Z1558 96),Z5721,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),Z6604,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3412,Z7151,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5229,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5862,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2645,Z6764,Z2645,Z2645⟩,⟨Z3647,Z7319,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3703,(R Z7379 u119 119),(R u1 Z37 1)⟩,⟨Z1015,Z5264,Z1015,Z1015⟩,⟨(R u98 Z1847 98),Z5976,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2678,Z6799,Z2678,Z2678⟩⟩,⟨⟨Z329,Z4751,(R Z7536 u122 122),Z329⟩,⟨Z1168,Z5396,Z1168,Z1168⟩,⟨(R u48 Z2047 48),Z6144,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2965,(R (R (R Z6928 u6 6) u70 70) u119 119),Z2965,Z2965⟩⟩,⟨⟨Z545,Z4935,Z7797,Z545⟩,⟨(R u32 Z1431 32),Z5570,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),Z6398,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3226,(R (R Z7030 u6 6) u70 70),Z3226,Z3226⟩⟩,⟨⟨Z739,Z5133,Z739,Z739⟩,⟨(R u96 Z1607 96),Z5764,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),(R Z6660 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,Z7197,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R Z7420 u122 122),(R u65 Z128 65)⟩,⟨Z1039,Z5297,Z1039,Z1039⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6016 u119 119),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6857,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z351,Z4787,Z7570,Z351⟩,⟨(R u32 Z1221 32),Z5422,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6206,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3067,(R (R Z6950 u6 6) u70 70),Z3067,Z3067⟩⟩,⟨⟨Z574,Z5028,(R (R Z7843 u119 119) u122 122),Z574⟩,⟨(R Z1488 u25 25),Z5603,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2318,Z6448,Z2318,Z2318⟩,⟨Z3320,Z7082,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5171,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5795,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),(R (R Z6713 u6 6) u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3514,(R Z7262 u122 122),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z174,Z3860,Z7469,Z174⟩,⟨Z1088,Z5329,Z1088,Z1088⟩,⟨(R u98 Z1951 98),(R (R Z6052 u6 6) u70 70),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2783,(R (R Z6887 u6 6) u70 70),Z2783,Z2783⟩⟩,⟨⟨Z459,Z4854,Z7662,Z459⟩,⟨Z1307,Z5499,Z1307,Z1307⟩,⟨Z2189,(R Z6278 u119 119),Z2189,Z2189⟩,⟨(R u57 Z3118 57),(R (R Z6973 u6 6) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z634,Z5057,Z634,Z634⟩,⟨(R u32 Z1523 32),Z5693,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2345,Z6572,Z2345,Z2345⟩,⟨Z3352,(R Z7114 u119 119),Z3352,Z3352⟩⟩,⟨⟨Z927,Z5203,Z927,Z927⟩,⟨(R u98 Z1757 98),Z5833,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6734,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3594,Z7302,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3884,Z7494,(R u65 Z231 65)⟩,⟨Z1134,Z5368,Z1134,Z1134⟩,⟨Z2016,(R (R Z6098 u6 6) u70 70),Z2016,Z2016⟩,⟨Z2882,(R (R Z6908 u6 6) u70 70),Z2882,Z2882⟩⟩,⟨⟨Z504,Z4910,(R Z7686 u122 122),Z504⟩,⟨(R (R Z1386 u25 25) u59 59),Z5540,(R (R Z1386 u25 25) u59 59),(R (R Z1386 u25 25) u59 59)⟩,⟨(R u123 Z2232 123),Z6332,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3163,(R (R Z7010 u6 6) u70 70),Z3163,Z3163⟩⟩,⟨⟨(R Z669 u73 73),Z5077,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1574 32),Z5730,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),(R Z6614 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3428,(R Z7155 u122 122),Z3428,Z3428⟩⟩,⟨⟨Z971,Z5234,Z971,Z971⟩,⟨Z1799,Z5866,Z1799,Z1799⟩,⟨(R (R Z2651 u50 50) u51 51),Z6773,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3653,Z7337,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3719,(R Z7394 u119 119),(R u65 Z64 65)⟩,⟨Z1019,Z5269,Z1019,Z1019⟩,⟨(R u98 Z1856 98),Z5994,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2713 113),Z6821,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z335,Z4763,(R Z7542 u119 119),Z335⟩,⟨Z1195,Z5406,Z1195,Z1195⟩,⟨(R u112 Z2061 112),Z6152,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u123 Z3034 123),(R (R Z6933 u6 6) u70 70),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z557,Z4946,(R Z7805 u122 122),Z557⟩,⟨(R u96 Z1445 96),Z5576,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),Z6414,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3261 u119 119),Z7039,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z748,Z5140,Z748,Z748⟩,⟨(R u32 Z1632 32),Z5774,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2456 48),Z6672,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3489,Z7202,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3821,Z7428,Z141⟩,⟨Z1044,Z5305,Z1044,Z1044⟩,⟨Z1906,Z6028,Z1906,Z1906⟩,⟨Z2769,Z6864,Z2769,Z2769⟩⟩,⟨⟨Z360,Z4802,Z7607,Z360⟩,⟨(R u96 Z1236 96),Z5429,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6222 u122 122),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3078,(R (R (R Z6955 u6 6) u70 70) u119 119),Z3078,Z3078⟩⟩,⟨⟨Z591,Z5036,Z591,Z591⟩,⟨(R u89 Z1499 89),Z5643,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2331,Z6464,Z2331,Z2331⟩,⟨Z3324,Z7088,Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5184,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5812,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),(R (R Z6717 u6 6) u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3521,(R Z7268 u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z181,Z3864,Z7474,Z181⟩,⟨(R Z1093 u81 81),Z5335,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1974 u70 70),(R (R Z6068 u6 6) u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2795,(R (R Z6893 u6 6) u70 70),Z2795,Z2795⟩⟩,⟨⟨Z474,Z4877,Z7667,Z474⟩,⟨(R Z1329 u25 25),Z5505,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2207,Z6292,Z2207,Z2207⟩,⟨Z3141,(R (R Z6977 u6 6) u70 70),Z3141,Z3141⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5061,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5702,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),Z6580,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3385,Z7139,Z3385,Z3385⟩⟩,⟨⟨(R Z933 u81 81),Z5210,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5849,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6741,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3616,Z7307,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4734,Z7504,(R u65 Z238 65)⟩,⟨(R Z1144 u70 70),Z5372,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2025,Z6108,Z2025,Z2025⟩,⟨(R Z2891 u119 119),(R (R Z6912 u6 6) u70 70),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z509 u73 73),Z4918,(R Z7772 u119 119),(R Z509 u73 73)⟩,⟨(R u123 Z1395 123),Z5547,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2247 48),Z6348,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3177,(R (R Z7015 u6 6) u70 70),Z3177,Z3177⟩⟩,⟨⟨Z690,Z5091,Z690,Z690⟩,⟨(R u32 Z1578 32),Z5739,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),Z6628,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,(R Z7163 u119 119),Z3434,Z3434⟩⟩,⟨⟨(R Z984 u81 81),Z5242,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1812 u97 97),Z5871,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2664,Z6781,Z2664,Z2664⟩,⟨Z3660,Z7363,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3759,Z7403,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1027,Z5280,Z1027,Z1027⟩,⟨(R u98 Z1860 98),Z6001,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2726 113),(R Z6826 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z342,Z4776,Z7547,Z342⟩,⟨(R Z1199 u119 119),Z5411,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2070 112),Z6166,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 Z3044 123),(R (R Z6939 u6 6) u70 70),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R Z561 u73 73),Z4974,(R (R Z7812 u119 119) u122 122),(R Z561 u73 73)⟩,⟨(R u96 Z1452 96),Z5580,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2308,Z6422,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7054,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z772,Z5144,Z772,Z772⟩,⟨(R u96 Z1643 96),Z5779,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),(R Z6680 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3500,Z7215,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z157,Z3827,Z7433,Z157⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5311,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1919 u97 97),(R (R Z6036 u6 6) u70 70),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2774,(R Z6870 u119 119),Z2774,Z2774⟩⟩,⟨⟨Z378,Z4820,Z7652,Z378⟩,⟨(R u96 Z1244 96),Z5460,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2162 u34 34),Z6248,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3105,(R (R Z6962 u6 6) u70 70),Z3105,Z3105⟩⟩,⟨⟨Z613,Z5041,Z613,Z613⟩,⟨(R u89 Z1509 89),Z5652,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2337,Z6472,Z2337,Z2337⟩,⟨Z3328,Z7098,Z3328,Z3328⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5189,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u98 Z1749 98),Z5823,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2484 112),(R (R Z6723 u6 6) u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3528,Z7273,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z186,Z3874,(R Z7479 u119 119),Z186⟩,⟨Z1102,Z5339,Z1102,Z1102⟩,⟨Z1992,(R (R Z6076 u6 6) u70 70),Z1992,Z1992⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z6897 u6 6) u70 70) u119 119),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z483 u9 9),Z4882,Z7672,(R Z483 u9 9)⟩,⟨(R u89 Z1336 89),Z5516,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u123 Z2218 123),Z6304,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3151,(R (R Z7001 u6 6) u70 70),Z3151,Z3151⟩⟩,⟨⟨Z654,Z5065,Z654,Z654⟩,⟨(R u96 Z1548 96),Z5712,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R Z6592 u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3394,Z7144,Z3394,Z3394⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5223,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1770,Z5856,Z1770,Z1770⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6752,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3620,Z7313,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z308,Z4739,(R Z7508 u119 119),Z308⟩,⟨Z1148,Z5380,Z1148,Z1148⟩,⟨(R Z2029 u119 119),Z6120,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R Z6917 u6 6) u70 70),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z519,Z4925,(R Z7778 u119 119),Z519⟩,⟨(R u89 Z1400 89),Z5559,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2255 48),Z6366,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,(R (R (R Z7019 u6 6) u70 70) u122 122),Z3184,Z3184⟩⟩,⟨⟨(R Z719 u70 70),Z5104,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u32 Z1582 32),Z5744,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),(R Z6638 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3443,Z7173,Z3443,Z3443⟩⟩,⟨⟨Z989,Z5253,Z989,Z989⟩,⟨(R Z1817 u97 97),Z5951,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2670,Z6788,Z2670,Z2670⟩,⟨Z3666,(R Z7367 u122 122),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3677,Z7376,(R u65 Z24 65)⟩,⟨Z999,Z5261,Z999,Z999⟩,⟨(R Z1844 u34 34),Z5964,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2675,Z6794,Z2675,Z2675⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4747,Z7533,(R (R Z323 u3 3) u5 5)⟩,⟨Z1163,Z5393,Z1163,Z1163⟩,⟨(R u48 Z2041 48),Z6138,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,(R (R Z6925 u6 6) u70 70),Z2958,Z2958⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4931,Z7790,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5564,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),(R Z6388 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3208,(R (R Z7026 u6 6) u70 70),Z3208,Z3208⟩⟩,⟨⟨Z736,Z5114,Z736,Z736⟩,⟨(R u96 Z1603 96),Z5749,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2429 112),Z6654,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,Z7190,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,Z7410,(R u65 Z125 65)⟩,⟨Z1036,Z5290,Z1036,Z1036⟩,⟨(R (R Z1893 u5 5) u33 33),Z6008,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2750,(R Z6852 u119 119),Z2750,Z2750⟩⟩,⟨⟨Z348,Z4783,(R Z7563 u119 119),Z348⟩,⟨(R u32 Z1216 32),Z5416,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,Z6198,Z2083,Z2083⟩,⟨(R u123 (R Z3049 u121 121) 123),(R (R Z6945 u6 6) u70 70),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z568,Z5007,(R Z7834 u122 122),Z568⟩,⟨Z1480,Z5585,Z1480,Z1480⟩,⟨Z2314,(R Z6434 u119 119),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7078 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5160,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5788,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R Z6698 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3509,(R Z7234 u119 119),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3832,(R Z7458 u122 122),(R Z165 u3 3)⟩,⟨Z1078,Z5324,Z1078,Z1078⟩,⟨(R (R Z1946 u6 6) u34 34),(R (R Z6046 u6 6) u70 70),(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨Z2780,(R Z6882 u122 122),Z2780,Z2780⟩⟩,⟨⟨(R Z403 u70 70),Z4840,Z7659,(R Z403 u70 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5484,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u98 Z2177 98),Z6270,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u57 Z3112 57),(R (R (R Z6967 u6 6) u70 70) u119 119),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z621,Z5046,Z621,Z621⟩,⟨(R u32 Z1520 32),Z5671,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2342,(R Z6484 u122 122),Z2342,Z2342⟩,⟨Z3339,Z7110,Z3339,Z3339⟩⟩,⟨⟨Z923,Z5197,Z923,Z923⟩,⟨(R u98 Z1754 98),Z5830,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2511 113),(R (R (R Z6728 u6 6) u70 70) u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,(R (R Z7287 u119 119) u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z191,Z3879,(R Z7487 u122 122),Z191⟩,⟨Z1122,Z5362,Z1122,Z1122⟩,⟨Z2007,(R (R (R Z6088 u6 6) u70 70) u119 119),Z2007,Z2007⟩,⟨Z2865,(R (R Z6903 u6 6) u70 70),Z2865,Z2865⟩⟩,⟨⟨Z500,Z4905,Z7681,Z500⟩,⟨Z1360,Z5537,Z1360,Z1360⟩,⟨(R u123 Z2229 123),Z6322,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R Z3156 u121 121),(R (R (R Z7006 u6 6) u70 70) u122 122),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z665 u73 73),Z5070,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1560 96),Z5727,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),Z6606,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3417,Z7152,Z3417,Z3417⟩⟩,⟨⟨Z967,Z5230,Z967,Z967⟩,⟨Z1796,Z5863,Z1796,Z1796⟩,⟨Z2646,Z6765,Z2646,Z2646⟩,⟨Z3649,Z7334,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3708,(R Z7384 u119 119),(R u1 Z38 1)⟩,⟨Z1016,Z5265,Z1016,Z1016⟩,⟨(R u98 Z1848 98),Z5978,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2679,(R Z6802 u119 119),Z2679,Z2679⟩⟩,⟨⟨Z330,Z4756,Z7538,Z330⟩,⟨Z1175,Z5399,Z1175,Z1175⟩,⟨(R u48 Z2048 48),Z6146,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 Z3030 123),(R (R (R Z6929 u6 6) u70 70) u122 122),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z547,Z4936,Z7798,Z547⟩,⟨(R u32 Z1432 32),Z5572,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),Z6400,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3234 u59 59),(R (R (R (R Z7031 u6 6) u70 70) u119 119) u122 122),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z740,Z5137,Z740,Z740⟩,⟨(R u32 Z1627 32),Z5765,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2433 112),(R Z6662 u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3462,(R Z7198 u119 119),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,Z7422,(R u65 Z129 65)⟩,⟨Z1040,Z5298,Z1040,Z1040⟩,⟨Z1899,(R Z6018 u122 122),Z1899,Z1899⟩,⟨Z2763,(R Z6859 u119 119),Z2763,Z2763⟩⟩,⟨⟨Z352,Z4791,Z7571,Z352⟩,⟨(R u96 Z1229 96),Z5423,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,Z6212,Z2110,Z2110⟩,⟨(R Z3074 u59 59),(R (R Z6951 u6 6) u70 70),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z586,Z5030,(R (R Z7850 u119 119) u122 122),Z586⟩,⟨(R Z1489 u25 25),Z5624,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2326,Z6458,Z2326,Z2326⟩,⟨Z3321,Z7083,Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5173,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5801,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),(R (R Z6714 u6 6) u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3515,Z7264,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z176,Z3861,(R Z7470 u119 119),Z176⟩,⟨(R Z1089 u81 81),Z5330,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u98 Z1955 98),(R (R Z6054 u6 6) u70 70),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2784,(R (R Z6888 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨Z470,Z4860,(R Z7663 u119 119),Z470⟩,⟨Z1324,Z5501,Z1324,Z1324⟩,⟨Z2191,(R Z6280 u119 119),Z2191,Z2191⟩,⟨Z3121,(R (R Z6974 u6 6) u70 70),Z3121,Z3121⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5058,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5698,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),Z6574,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3357,(R Z7115 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R Z930 u81 81),Z5204,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u98 Z1758 98),Z5834,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2552 113),Z6736,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,(R Z7303 u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3885,(R Z7498 u122 122),(R u65 Z232 65)⟩,⟨Z1139,Z5369,Z1139,Z1139⟩,⟨Z2018,(R (R Z6100 u6 6) u70 70),Z2018,Z2018⟩,⟨(R Z2887 u119 119),(R (R Z6909 u6 6) u70 70),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z505,Z4915,Z7769,Z505⟩,⟨(R u89 Z1388 89),Z5541,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2233,(R Z6336 u119 119),Z2233,Z2233⟩,⟨Z3165,(R (R Z7011 u6 6) u70 70),Z3165,Z3165⟩⟩,⟨⟨(R Z670 u73 73),Z5083,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1575 32),Z5731,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),(R Z6616 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3430,Z7157,Z3430,Z3430⟩⟩,⟨⟨Z972,Z5236,Z972,Z972⟩,⟨Z1800,Z5867,Z1800,Z1800⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6775 u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3654,(R Z7339 u119 119),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3733,Z7398,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1022,Z5271,Z1022,Z1022⟩,⟨(R u98 Z1857 98),Z5996,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2714 113),Z6822,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z336,Z4771,(R Z7543 u122 122),Z336⟩,⟨(R Z1196 u119 119),Z5408,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u112 Z2064 112),(R Z6154 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 Z3035 123),(R (R Z6934 u6 6) u70 70),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z558,Z4948,Z7807,Z558⟩,⟨(R u96 Z1446 96),Z5577,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),Z6416,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,Z7044,Z3264,Z3264⟩⟩,⟨⟨Z749,Z5141,Z749,Z749⟩,⟨(R u32 Z1633 32),Z5775,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2457 48),(R Z6674 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3491,Z7203,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z152,Z3823,Z7429,Z152⟩,⟨(R (R Z1064 u17 17) u53 53),Z5306,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1911,(R (R Z6030 u6 6) u70 70),Z1911,Z1911⟩,⟨Z2771,(R Z6865 u119 119),Z2771,Z2771⟩⟩,⟨⟨Z372,Z4814,(R Z7608 u119 119),Z372⟩,⟨(R u96 Z1238 96),Z5430,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6224 u122 122),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u123 Z3086 123),(R (R (R Z6956 u6 6) u70 70) u122 122),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z593,Z5038,Z593,Z593⟩,⟨(R u89 Z1503 89),Z5646,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2332,Z6466,Z2332,Z2332⟩,⟨Z3325,(R Z7091 u119 119),Z3325,Z3325⟩⟩,⟨⟨Z883,Z5185,Z883,Z883⟩,⟨(R u96 Z1656 96),Z5813,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),(R (R Z6718 u6 6) u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3522,(R Z7269 u122 122),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z183,Z3866,(R Z7475 u119 119),Z183⟩,⟨(R Z1094 u81 81),Z5336,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1977,(R (R Z6070 u6 6) u70 70),Z1977,Z1977⟩,⟨Z2796,(R (R Z6894 u6 6) u70 70),Z2796,Z2796⟩⟩,⟨⟨Z475,Z4878,Z7668,Z475⟩,⟨(R Z1330 u25 25),Z5507,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2212 u59 59),Z6298,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3145,(R (R (R Z6978 u6 6) u70 70) u119 119),Z3145,Z3145⟩⟩,⟨⟨Z646,Z5062,Z646,Z646⟩,⟨(R u32 Z1535 32),Z5704,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),Z6584,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3388,Z7140,Z3388,Z3388⟩⟩,⟨⟨(R Z934 u81 81),Z5211,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5852,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6742,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3617,Z7308,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4735,Z7505,(R u65 Z239 65)⟩,⟨(R Z1145 u70 70),Z5374,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z2026 u119 119),Z6110,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2892,(R (R (R Z6913 u6 6) u70 70) u119 119),Z2892,Z2892⟩⟩,⟨⟨(R Z510 u73 73),Z4921,(R Z7773 u122 122),(R Z510 u73 73)⟩,⟨(R u89 Z1397 89),Z5548,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2248 48),Z6350,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3180,(R (R Z7016 u6 6) u70 70),Z3180,Z3180⟩⟩,⟨⟨Z694,Z5097,Z694,Z694⟩,⟨(R u32 Z1579 32),Z5741,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),Z6630,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3436,(R (R Z7167 u119 119) u122 122),Z3436,Z3436⟩⟩,⟨⟨(R Z985 u81 81),Z5246,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1813 u97 97),Z5872,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2666,Z6784,Z2666,Z2666⟩,⟨Z3661,Z7364,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3760,Z7404,(R u65 Z115 65)⟩,⟨Z1028,Z5286,Z1028,Z1028⟩,⟨Z1869,Z6002,Z1869,Z1869⟩,⟨(R Z2731 u119 119),Z6828,(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z344,Z4778,(R Z7548 u119 119),Z344⟩,⟨(R Z1200 u119 119),Z5412,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u112 Z2071 112),Z6168,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 Z3045 123),(R (R Z6940 u6 6) u70 70),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R Z562 u73 73),Z4975,Z7818,(R Z562 u73 73)⟩,⟨(R u96 Z1456 96),Z5581,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2310,Z6424,Z2310,Z2310⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7063,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z773,Z5145,Z773,Z773⟩,⟨(R u96 Z1644 96),Z5780,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),Z6686,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3501,(R Z7223 u119 119),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,Z3828,Z7454,Z158⟩,⟨Z1070,Z5312,Z1070,Z1070⟩,⟨(R Z1920 u97 97),(R (R Z6038 u6 6) u70 70),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2775,Z6873,Z2775,Z2775⟩⟩,⟨⟨(R Z379 u6 6),Z4821,Z7653,(R Z379 u6 6)⟩,⟨(R u96 Z1245 96),Z5462,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2164 98),Z6260,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u57 Z3106 57),(R (R Z6963 u6 6) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z614,Z5042,Z614,Z614⟩,⟨(R u89 Z1510 89),Z5658,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2338,Z6476,Z2338,Z2338⟩,⟨Z3331,Z7099,Z3331,Z3331⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5192,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u98 Z1750 98),Z5824,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u112 Z2485 112),(R (R Z6724 u6 6) u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3533,(R Z7274 u119 119),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z187,Z3875,(R Z7480 u122 122),Z187⟩,⟨(R Z1116 u6 6),Z5353,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1993,(R (R Z6078 u6 6) u70 70),Z1993,Z1993⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z6898 u6 6) u70 70) u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z484 u9 9),Z4900,(R Z7674 u119 119),(R Z484 u9 9)⟩,⟨(R u89 Z1338 89),Z5522,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u123 Z2223 123),Z6314,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R Z3152 u121 121),(R (R Z7002 u6 6) u70 70),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z658,Z5066,Z658,Z658⟩,⟨(R u96 Z1549 96),Z5713,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),Z6598,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,Z7145,Z3395,Z3395⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5224,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5857,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6756,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3642,Z7314,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z309,Z4743,(R Z7509 u122 122),Z309⟩,⟨Z1152,Z5381,Z1152,Z1152⟩,⟨(R u48 Z2032 48),Z6122,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2947 57),(R (R Z6919 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z522,Z4926,Z7782,Z522⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5560,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u48 Z2259 48),Z6368,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3192,(R (R Z7021 u6 6) u70 70),Z3192,Z3192⟩⟩,⟨⟨(R Z721 u70 70),Z5107,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1599 96),Z5745,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),(R Z6640 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3445,Z7175,Z3445,Z3445⟩⟩,⟨⟨Z990,Z5255,Z990,Z990⟩,⟨Z1818,(R (R Z5954 u6 6) u70 70),Z1818,Z1818⟩,⟨Z2671,(R Z6789 u119 119),Z2671,Z2671⟩,⟨Z3668,Z7370,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36637 ok36637)
