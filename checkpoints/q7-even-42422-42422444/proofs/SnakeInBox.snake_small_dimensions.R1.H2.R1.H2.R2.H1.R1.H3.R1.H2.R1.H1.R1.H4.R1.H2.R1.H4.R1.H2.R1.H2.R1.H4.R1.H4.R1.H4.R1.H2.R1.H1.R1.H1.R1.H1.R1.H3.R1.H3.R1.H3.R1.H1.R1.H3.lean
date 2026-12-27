import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34557 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3162443) (lf 8707773037675025088580) (lf 1138823)) (node (lf 11142112670088899641358) (lf 7822257243650597011486) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306155323595) (lf 7231889363602151653384) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 137450362978346) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911371) (lf 3187075) (lf 96217938911371) (lf 96217938911371)) (node (lf 855785096552431766) (lf 137449759055994) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 133605361377491) (lf 16375513100) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 9076545764274534137878) (lf 16577880275) (lf 16577880275))) (node (node (lf 50031738740763) (lf 8043483061248158040088) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 747686058896179222) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 1044943972181000204) (lf 5973385289) (lf 5973385289)) (node (lf 16846315739) (lf 8707745992987516633114) (lf 16846315739) (lf 16846315739))) (node (node (lf 1368103) (lf 6862900449926877265948) (lf 1368103) (lf 1368103)) (node (lf 118211393151111) (lf 1126027460996972648) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980353243) (lf 7453367389375915655182) (lf 16980353243) (lf 16980353243)) (node (lf 3244315) (lf 1062942977795964970) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 9003056051943247773766) (lf 13355835527)) (node (lf 7010555477762724118670) (lf 9298140884738121613342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104534087) (lf 9002893888271801679880) (lf 52232104534087) (lf 52232104534087)) (node (lf 15772246187) (lf 135253084520516) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907429036952849055752) (lf 927848735823216664) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 1098966828892192776) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 84665750994956) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028021) (lf 1062931982679687190) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8043618172539944263826) (lf 6420223625954293252120) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819292335) (lf 945844442769276954) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 1108015258624950284) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 7305676356389798494246) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727112241161) (lf 9297933718055750565916) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 1125974681820692488) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967070879) (lf 9076743918260092289038) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 7748542331546732412970) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261177481) (lf 3195235) (lf 110512261177481) (lf 110512261177481)) (node (lf 32439284441139) (lf 7600977388355065577518) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439694991) (lf 9224416946743304585224) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127393965) (lf 129756465823826) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1252047979033067543) (lf 6862891436130552741904) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67624193450011) (lf 135250735710220) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232641470487) (lf 1062940778772611084) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130775) (lf 9076707893861119770646) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636696870927) (lf 9297942723055982067736) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564857) (lf 93469293297706) (lf 1564857) (lf 1564857)) (node (lf 138003542139083) (lf 134149948997646) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023615) (lf 7305793449980110340134) (lf 2023615) (lf 2023615))) (node (node (lf 1400875) (lf 8855274910680699322396) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 93467615510536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1827033) (lf 91269800181786) (lf 1827033) (lf 1827033)) (node (lf 3359023) (lf 9224471008630530801706) (lf 3359023) (lf 3359023)))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508531) (lf 9150485882748046737466) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432137) (lf 1044913185854963724) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 693636809342795798) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551422750854) (lf 7600842263873569800208) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1126004372998013082) (lf 10805755926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 135804116164807) (lf 111055640870924) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 765696602404110362) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140627843104910) (lf 7600959361861928157208) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5704851525) (lf 909834887673495620) (lf 5704851525) (lf 5704851525)) (node (lf 9224371956933029609626) (lf 7453232281387094294542) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 9224281855247157641254) (lf 3244303) (lf 3244303))) (node (node (lf 59926403964941) (lf 8043537107742221467678) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634058124478226456770) (lf 9002686722688942260232) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642313) (lf 111061815083046) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440961) (lf 1044946171204288562) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597579) (lf 3293515) (lf 8560235113882099269700) (lf 1597579)) (node (lf 97318524477583) (lf 9150422816960100646942) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 882780298319118344) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255266891) (lf 14093533234) (lf 8255266891) (lf 8255266891))) (node (node (lf 7600770206283894702214) (lf 3309947) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653869361651826838) (lf 10805641224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929188018558074372242) (lf 765694402843820044) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 7453250300183650320406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102814874558611) (lf 6641539518842936737816) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091037) (lf 909815645481811990) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 1126008766681628684) (lf 5973286937) (lf 5973286937)) (node (lf 9298289549712696230074) (lf 9002902905366661087258) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 161631833489447) (lf 7822131141761518780444) (lf 161631833489447) (lf 161631833489447)) (node (lf 963883583311200390) (lf 639585914816921608) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 14832803997) (lf 9002893891570336563214) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 7305793452179133595690) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 9003074068540780544074) (lf 7305658333200028598407)) (node (lf 3288702993) (lf 7822320299542938452008) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720623686) (lf 7748524298456525225992) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 68727060930605) (lf 127556637229126) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 936845490254913672) (lf 981891931620196380) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416622761) (lf 1318924) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771141) (lf 1044919782924828684) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135043461982863540) (lf 7305793441184017317910) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 33537051025421) (lf 7600833261072361553944) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564847) (lf 882796790993436705) (lf 1564847) (lf 1564847)) (node (lf 52232909905947) (lf 1126035154961088524) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067180221) (lf 8707628905994274553894) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11342766217) (lf 8043564128240474112028) (lf 11342766217) (lf 11342766217)) (node (lf 119310502125705) (lf 6272532570977943535624) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827023) (lf 91269531746326) (lf 1827023) (lf 1827023)) (node (lf 3506473) (lf 9076707904856236048426) (lf 3506473) (lf 3506473)))) (node (node (node (lf 900812294115631238) (lf 3342691) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 168229171806259) (lf 7527172402059630149686) (lf 168229171806259) (lf 168229171806259)) (node (lf 13893165199) (lf 9224470989938833129480) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930401964) (lf 129757942218856) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118208171548823) (lf 6715326490739862650896) (lf 118208171548823) (lf 118208171548823)) (node (lf 67623924883483) (lf 747686058359308302) (lf 67623924883483) (lf 67623924883483)) (node (lf 65427317907479) (lf 93461844148236) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577880247) (lf 9224317875248083648534) (lf 16577880247) (lf 16577880247))) (node (node (lf 52228882882575) (lf 7896017195049270280216) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548465) (lf 945849391041364010) (lf 1548465) (lf 1548465)) (node (lf 138003676356819) (lf 7231799294908138962958) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 9002893904764476096550) (lf 1056881) (lf 1056881))) (node (node (lf 10994736881380318609451) (lf 8043699236229295472668) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 58829979639883) (lf 111059801817096) (lf 58829979639883) (lf 58829979639883)) (node (lf 1810641) (lf 108861986488346) (lf 1810641) (lf 1810641)) (node (lf 3195187) (lf 945863679390810162) (lf 3195187) (lf 3195187)))) (node (node (node (lf 5167620109) (lf 3211639) (lf 5167620109) (lf 5167620109)) (node (lf 65424633258023) (lf 8043735281518988918842) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027399313) (lf 1125977980355592204) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161131920359472) (lf 9002704744784033169430) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10330573028833030774792) (lf 7379535378184181071888) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124061) (lf 11409825834) (lf 4094124061) (lf 4094124061)) (node (lf 122609976533143) (lf 134148203626508) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521802424) (lf 9002776804577094483994) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 270365) (lf 9298059816646293913624) (lf 270365) (lf 270365)) (node (lf 112163609419970) (lf 945864784204152902) (lf 112163609419970) (lf 112163609419970)) (node (lf 6241869909) (lf 7305676343195658960910) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 9076743931454231822374) (lf 3490065) (lf 3490065))) (node (node (lf 11879686315) (lf 7379481342685233922078) (lf 11879686315) (lf 11879686315)) (node (lf 8634058124478159274122) (lf 7231817306008113594376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621361844068098088) (lf 134151559610406) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3547567) (lf 1098993765584617522) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 565257) (lf 3359055) (lf 9224317900536851087428) (lf 565257)) (node (lf 11745452199) (lf 8043681222930297585694) (lf 11745452199) (lf 11745452199)) (node (lf 1062963875027697860) (lf 1044909887320375304) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846266603) (lf 16509747250) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574514024582) (lf 3441021) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825655833) (lf 747686057956655112) (lf 3825655833) (lf 3825655833)) (node (lf 48933972369477) (lf 945838390622994444) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675407239156768852) (lf 9002776802378071228438) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 120409073885339) (lf 7526983234382605828120) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341791) (lf 1098966829831716886) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 1107996566926999564) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084797) (lf 9224416956638909235226) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100616656707719) (lf 9150296715071022415900) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 747672307484426248) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376087639) (lf 8560181040999756775438) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 8707746001783609655338) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899086345) (lf 3375457) (lf 9224471026222716846154) (lf 4899086345)) (node (lf 11879702697) (lf 8043618180232095678508) (lf 11879702697) (lf 11879702697)) (node (lf 14027448523) (lf 9224263824355973709832) (lf 14027448523) (lf 14027448523)) (node (lf 13429734148749316948012) (lf 137452242026566) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 115459056910483) (lf 981891933633462330) (lf 115459056910483) (lf 115459056910483)) (node (lf 16711622825) (lf 91270269943820) (lf 16711622825) (lf 16711622825)) (node (lf 1098999269854716114) (lf 1125984577425457164) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023543) (lf 8707745990788493377558) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020239958028) (lf 6862972505321892069400) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516145) (lf 891803994342080550) (lf 516145) (lf 516145)) (node (lf 50033349713947) (lf 93468018163726) (lf 50033349713947) (lf 50033349713947)) (node (lf 1139548160517701820) (lf 882796790993535014) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 128105521160359) (lf 7896026204447548293148) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 7748272096877392019464) (lf 128107668906181) (lf 128107668906181)) (node (lf 778329) (lf 108861718052886) (lf 778329) (lf 778329)) (node (lf 3244331) (lf 9002956957358282653738) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11476787339) (lf 3342697) (lf 11476787339) (lf 11476787339)) (node (lf 1387172460931489842) (lf 7896134305132256542774) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 5436465169) (lf 693632409685573644) (lf 5436465169) (lf 5436465169)) (node (lf 1974479) (lf 134156257230956) (lf 1974479) (lf 1974479))) (node (node (lf 118209782145171) (lf 7600770206279531741200) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 882794047180668942) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748167) (lf 945849385739436044) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 6272640667264605274138) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 7822239225953552613400) (lf 105014032031887) (lf 105014032031887)) (node (lf 1450145) (lf 108862456250418) (lf 1450145) (lf 1450145)) (node (lf 138003676356763) (lf 7231817309306648477710) (lf 138003676356763) (lf 138003676356763)) (node (lf 3318163) (lf 7748524314949199642662) (lf 3318163) (lf 3318163))) (node (node (lf 102816082665643) (lf 8855419025868775440412) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486246157188972619) (lf 134149546344456) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1712289) (lf 129752707727386) (lf 1712289) (lf 1712289)) (node (lf 3326259) (lf 1107993268392067122) (lf 3326259) (lf 3326259)))) (node (node (node (lf 43432789811215) (lf 3342711) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 9298140900131284402234) (lf 65424633159703) (lf 65424633159703)) (node (lf 1522266157846528083) (lf 11408850956) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16175177905) (lf 747680004871340054) (lf 16175177905) (lf 16175177905))) (node (node (lf 972865490711134344) (lf 7600977371862391160848) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107765) (lf 13557309514) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571222) (lf 909834881834975244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727731871803) (lf 909811792090644506) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319069) (lf 9150512885654113337368) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 1107994370789785670) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241820749) (lf 882783596854001678) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 9076897053841562697766) (lf 3293463) (lf 3293463))) (node (node (lf 15906349229) (lf 7600869293167915466782) (lf 15906349229) (lf 15906349229)) (node (lf 42336231399437) (lf 7231871349203642138632) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 107763548586026) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 7453376426261984362564) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 11208302727) (lf 3227987) (lf 8560199086184591867974) (lf 11208302727)) (node (lf 105015105872015) (lf 8043708244528061857822) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 7305793433487435923464) (lf 1695823) (lf 1695823)) (node (lf 1925323) (lf 115461874925636) (lf 1925323) (lf 1925323))) (node (node (lf 26939175837705) (lf 3383707) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639541) (lf 891801246032773128) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158341) (lf 1107967979624251404) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320629) (lf 891795194289471510) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 120407194820747) (lf 8043492068447412797464) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325111) (lf 882794047985975322) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 1098993765584617484) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658419772) (lf 9224470999834437779482) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 95668787273862) (lf 8043537106642709839900) (lf 95668787273862) (lf 95668787273862)) (node (lf 99135754527527676485861384) (lf 1044909887320064008) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6375989279) (lf 8707773007988211138574) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 7453376411968333201450) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686381) (lf 7527172397661583638574) (lf 16174686381) (lf 16174686381)) (node (lf 122609439695047) (lf 9224281838754483224584) (lf 122609439695047) (lf 122609439695047)) (node (lf 130307900154029) (lf 134153975529546) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447000599) (lf 6715299469142098378768) (lf 47832447000599) (lf 47832447000599)) (node (lf 33539064487963) (lf 108862456250380) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761367) (lf 891803990382395404) (lf 1761367) (lf 1761367)) (node (lf 1684412239320891446) (lf 7453376400973216923670) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1302559) (lf 7822203197156533583896) (lf 1302559) (lf 1302559)) (node (lf 466993) (lf 1098969576328445985) (lf 466993) (lf 466993)) (node (lf 104576584825608357357895706) (lf 111060204470286) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846348479) (lf 1062940778772709414) (lf 16846348479) (lf 16846348479))) (node (node (lf 12416524425) (lf 7600896313666168111132) (lf 12416524425) (lf 12416524425)) (node (lf 8560262142083443769540) (lf 9224011622776840503304) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1056861) (lf 129752439291926) (lf 1056861) (lf 1056861)) (node (lf 3391789) (lf 9003074050948594499626) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 134153036562613) (lf 9150566945342316298294) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027448525) (lf 882783596853706764) (lf 14027448525) (lf 14027448525)) (node (lf 1925295) (lf 137455329034356) (lf 1925295) (lf 1925295))) (node (node (lf 7895918115861830975622) (lf 7895963147455695224848) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855787295844155546) (lf 1062938032275816462) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 119311441649815) (lf 1107978974740693004) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295513) (lf 8707610884998695272474) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 122608365592727) (lf 7379535382582227583000) (lf 122608365592727) (lf 122608365592727)) (node (lf 1663171) (lf 135250735710258) (lf 1663171) (lf 1663171)) (node (lf 138003407790235) (lf 9076491716680959082510) (lf 138003407790235) (lf 138003407790235)) (node (lf 3482023) (lf 9224263840848648126502) (lf 3482023) (lf 3482023))) (node (node (lf 1053944579064422538) (lf 6715371534432717832222) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410282221707) (lf 6272568599774962565128) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925315) (lf 93469628776486) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 1062958370958917682) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1216014783430656015) (lf 3449251) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 135802102669479) (lf 10805583884) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410953392339) (lf 13556596748) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 7748380190965030502422) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 6862891440528599253016) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 16778215457) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 1098986069003108364) (lf 1777753) (lf 1777753)) (node (lf 1702428286225432634) (lf 1107970178647736346) (lf 1702428286225432634) (lf 1702428286225432634))) (node (node (lf 12081004712) (lf 6346391615862070296604) (lf 12081004712) (lf 12081004712)) (node (lf 179226167328839) (lf 1126010968322555978) (lf 179226167328839) (lf 179226167328839)) (node (lf 6241755165) (lf 1062927584633176078) (lf 6241755165) (lf 6241755165)) (node (lf 3473689) (lf 891806189405749290) (lf 3473689) (lf 3473689))) (node (node (lf 26941189349391) (lf 8043600158137004769310) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344237589254090412032012) (lf 8707610875103090622472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136355549880488) (lf 127554758180906) (lf 136355549880488) (lf 136355549880488)) (node (lf 3342663) (lf 9076689904751377694788) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 1204359) (lf 3195211) (lf 9002920942854914785348) (lf 1204359)) (node (lf 97318524510375) (lf 7896044219945569435678) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849541) (lf 7453250292487068925960) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255283307) (lf 13153894450) (lf 8255283307) (lf 8255283307))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107989974287311014) (lf 88519812939784) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 133605361344659) (lf 16509747212) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 9224119716864478986262) (lf 16846315731) (lf 16846315731))) (node (node (lf 1270046982769180699) (lf 6198817661073102192664) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091061) (lf 747680010172940310) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 1062958370958917644) (lf 8120901717) (lf 8120901717)) (node (lf 16846315707) (lf 9002893898167406329882) (lf 16846315707) (lf 16846315707))) (node (node (lf 1324087980348211239) (lf 7379409283991684235292) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 963883583378350274) (lf 1099008062255956076) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14832853149) (lf 7748515294555805351950) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 1098971775351799850) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 9076743951245441122378) (lf 11208417415)) (node (lf 3288719401) (lf 7379508369780556333096) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 9076680864566774104072) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 137452107808836) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079378056) (lf 963877532842246168) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12416639145) (lf 1107974028146950152) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 882790193923571724) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641074869) (lf 1098960780235522070) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8043618172539944263818) (lf 6715371531134182948888) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292319) (lf 1098962979258638362) (lf 12819292319) (lf 12819292319)) (node (lf 51133398278219) (lf 1126029657402867724) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 7453250308979743342630) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10920940896786848227336) (lf 6715398554930970476572) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 128107132035271) (lf 78074452492296) (lf 128107132035271) (lf 128107132035271)) (node (lf 14967038159) (lf 9003056021156922195982) (lf 14967038159) (lf 14967038159)) (node (lf 3408169) (lf 8560199070791429079082) (lf 3408169) (lf 3408169)))) (node (node (node (lf 110512261243017) (lf 3228003) (lf 110512261243017) (lf 110512261243017)) (node (lf 1378133375436881971) (lf 8043618184630142189620) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 13893197967) (lf 9003074032256896827400) (lf 13893197967) (lf 13893197967)) (node (lf 1135039063399416012) (lf 134154512400466) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1252047979033116695) (lf 7379400270195359711248) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 32439015923739) (lf 10805690382) (lf 32439015923739) (lf 32439015923739)) (node (lf 65426781003847) (lf 1098969576328445964) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 9224281846451064619030) (lf 16712130743) (lf 16712130743))) (node (node (lf 52228882915343) (lf 6715425574329711493144) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564849) (lf 882798996258062378) (lf 1564849) (lf 1564849)) (node (lf 121510733373595) (lf 135249460641806) (lf 121510733373595) (lf 121510733373595)) (node (lf 137455464071358) (lf 7748515307749944885286) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 32438747504683) (lf 9150422815860589019164) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443753096) (lf 9127215112) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1827025) (lf 93468823470106) (lf 1827025) (lf 1827025)) (node (lf 3440943) (lf 9224480015829785559082) (lf 3440943) (lf 3440943)))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508519) (lf 8043699252721969889338) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948557) (lf 1062927584632881164) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695761) (lf 7231817313704694988822) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 7895990169053459496976) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 10805788698) (lf 1548349) (lf 1548349)) (node (lf 118211661586583) (lf 115454224252940) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 7231889373497756303386) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140627843072142) (lf 7822320290746845429784) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5704884293) (lf 945863684692525124) (lf 5704884293) (lf 5704884293)) (node (lf 9224362949183415074970) (lf 9002758783581515202574) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 8560235097389424853030) (lf 3293455) (lf 3293455))) (node (node (lf 11068316686594672508940) (lf 6862963501421172195358) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8043708269824413548682) (lf 9224047651573859532808) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642281) (lf 115459861659686) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 1062960569982206002) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 8707809066472044118084) (lf 1597587)) (node (lf 11879702695) (lf 9297996769550045495326) (lf 11879702695) (lf 11879702695)) (node (lf 130306960629957) (lf 891787497708077064) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255266859) (lf 15570108466) (lf 8255266859) (lf 8255266859))) (node (node (lf 7600842263877932630150) (lf 3342715) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107989974220062870) (lf 9127862280) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8929206032956583854226) (lf 82466727706636) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867061) (lf 7748398205363540017174) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407060603027) (lf 6715326495137909162008) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 945844442500841494) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 945866977925742604) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 9224263834251578359834) (lf 2072701) (lf 2072701))) (node (node (lf 161631833538599) (lf 7895918118056491204636) (lf 161631833538599) (lf 161631833538599)) (node (lf 1646665) (lf 9126903816) (lf 1646665) (lf 1646665)) (node (lf 16980353229) (lf 9076680867865308987406) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 7453367404769078444074) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3539287) (lf 9076861044835752968266) (lf 1122313)) (node (lf 3288670225) (lf 7896107275837910876200) (lf 3288670225) (lf 3288670225)) (node (lf 100948774286038799349235726) (lf 8707754990291166740488) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 129755660517446) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403111059) (lf 878304192522305566) (lf 10403111059) (lf 10403111059)) (node (lf 12416622745) (lf 1056780) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206597) (lf 1062934181702746124) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004367540) (lf 7453367393773962166294) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10478020867438799962124) (lf 7895981166252251250712) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564831) (lf 882796795087323174) (lf 1564831) (lf 1564831)) (node (lf 52232909840411) (lf 82472901722126) (lf 52232909840411) (lf 52232909840411)) (node (lf 1139548161054703836) (lf 9002776811174164250662) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15637749927) (lf 6862999529118679597084) (lf 15637749927) (lf 15637749927)) (node (lf 128106595147913) (lf 639585917232857096) (lf 128106595147913) (lf 128106595147913)) (node (lf 14966972575) (lf 93468555034646) (lf 14966972575) (lf 14966972575)) (node (lf 3522857) (lf 9224281857446180896810) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900812294652502150) (lf 3178857) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1482805) (lf 7600959378354602573878) (lf 1482805) (lf 1482805)) (node (lf 8191291231262545068174) (lf 9224479997138087886856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399170220) (lf 134155988795496) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 118209782161559) (lf 6862900443329807499280) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916399583387) (lf 747675612126429198) (lf 103916399583387) (lf 103916399583387)) (node (lf 65426780905495) (lf 882798990016725004) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 9076861016248450646038) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664369572614550765582) (lf 7379517368183718068248) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 1062942981353209898) (lf 1548449) (lf 1548449)) (node (lf 122610245066907) (lf 7748308128972945932302) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 9076680881059448520742) (lf 3219847) (lf 3219847))) (node (node (lf 1342130966160048171) (lf 8043708243428550230044) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 12175328519692063703115) (lf 115457848393736) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1810593) (lf 111061009776666) (lf 1810593) (lf 1810593)) (node (lf 3227955) (lf 1044942872669356082) (lf 3227955) (lf 3227955)))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 8043744288718243676218) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948497) (lf 10066509836) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279994892218925104) (lf 9076491721079005593622) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 101715094462601) (lf 8043618164838932889616) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107771) (lf 1318962) (lf 8389107771) (lf 8389107771)) (node (lf 135804116066455) (lf 135247849472012) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531562716496056) (lf 9076563780872066908186) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 270361) (lf 7822347312344609701912) (lf 270361) (lf 270361)) (node (lf 116561655931074) (lf 1044943972181000225) (lf 116561655931074) (lf 116561655931074)) (node (lf 6241869901) (lf 7453250295785603809294) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 8707908129171172032550) (lf 3522833) (lf 3522833))) (node (node (lf 12684992683) (lf 7600842271570151194654) (lf 12684992683) (lf 12684992683)) (node (lf 1679437) (lf 7305604282303086018568) (lf 1679437) (lf 1679437)) (node (lf 1621357445551554600) (lf 135251071254566) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3178821) (lf 1126015363751493682) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 565261) (lf 3457359) (lf 9076861041537218084932) (lf 565261)) (node (lf 105015105904783) (lf 7600977379558972555294) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472298815690) (lf 1098953083654127624) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726091) (lf 16778215474) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 3473789) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 765700456466169864) (lf 8120639543) (lf 8120639543)) (node (lf 64327403610195) (lf 1044917583901540364) (lf 64327403610195) (lf 64327403610195)) (node (lf 1675407239156768820) (lf 9076563778673043652630) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 102815008776339) (lf 7600770210677578252312) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309039) (lf 1107974029086474262) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 1126010965704917004) (lf 14564384921) (lf 14564384921)) (node (lf 68727732019293) (lf 9003074042152501477402) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 100617059360903) (lf 9297870667660967264284) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 765686706262343688) (lf 57729259986953) (lf 57729259986953)) (node (lf 6376087631) (lf 8707754993589701623822) (lf 6376087631) (lf 6376087631)) (node (lf 3359007) (lf 9002893906963499352106) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2751668233) (lf 3408225) (lf 9224480033421971603530) (lf 2751668233)) (node (lf 11879702673) (lf 7527172396562072010796) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 7748542312855034740744) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788191944845393964) (lf 115462277578826) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1237015) (lf 954875284275494988) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 93469293232140) (lf 16711622809) (lf 16711622809)) (node (lf 1098997070630109380) (lf 765703198936973324) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528440148023) (lf 9002893895968383074326) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 990895282853224602) (lf 7379481339386699038744) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1056831) (lf 909818394999078950) (lf 1056831) (lf 1056831)) (node (lf 67626072694811) (lf 9529868302) (lf 67626072694811) (lf 67626072694811)) (node (lf 1139544861982818492) (lf 891803990382493734) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 128104447402121) (lf 8043600157037493141532) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 8559928836122088685576) (lf 119310502109321) (lf 119310502109321)) (node (lf 778321) (lf 111060741341206) (lf 778321) (lf 778321)) (node (lf 3260715) (lf 9224317886243199926314) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13624270987) (lf 3178861) (lf 13624270987) (lf 13624270987)) (node (lf 1387172460931514421) (lf 7896161326730020814902) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5436448785) (lf 747675606019325964) (lf 5436448785) (lf 5436448785)) (node (lf 1974447) (lf 135255768875116) (lf 1974447) (lf 1974447))) (node (node (lf 118208171532423) (lf 7895918111459421437968) (lf 118208171532423) (lf 118208171532423)) (node (lf 138001528610987) (lf 891801246435426318) (lf 138001528610987) (lf 138001528610987)) (node (lf 135804250415315) (lf 1044928579017981964) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 747682203894595610) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 122606218076303) (lf 7896026202248525037592) (lf 122606218076303) (lf 122606218076303)) (node (lf 855787295642878112) (lf 115454224252961) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 138003407855819) (lf 7305604285601620901902) (lf 138003407855819) (lf 138003407855819)) (node (lf 3350935) (lf 8707755006783841157158) (lf 3350935) (lf 3350935))) (node (node (lf 1053944579064430763) (lf 9150566931048665137180) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410416455883) (lf 135249057988616) (lf 120410416455883) (lf 120410416455883)) (node (lf 999920078052524192) (lf 134150754304026) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3391797) (lf 1126007667169984562) (lf 3391797) (lf 3391797)))) (node (node (node (lf 43433863553039) (lf 3375481) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 7600977402648716738632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 185823237144659) (lf 409612) (lf 185823237144659) (lf 185823237144659)) (node (lf 16175145169) (lf 7231871356900223533078) (lf 16175145169) (lf 16175145169))) (node (node (lf 972878685320454294) (lf 7896134284241535614992) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094009373) (lf 14094180434) (lf 4094009373) (lf 4094009373)) (node (lf 9076770979996205891734) (lf 945863679390810124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702428837122228314) (lf 945840589646479386) (lf 1702428837122228314) (lf 1702428837122228314))) (node (node (lf 1319065) (lf 7896161310237346398232) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 1126008769299300422) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8389369941) (lf 891790796242960398) (lf 8389369941) (lf 8389369941)) (node (lf 3326231) (lf 9224471006431507546150) (lf 3326231) (lf 3326231))) (node (node (lf 1062952877965025450) (lf 6863008537417445982238) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 59929625469003) (lf 7453232278088559411208) (lf 59929625469003) (lf 59929625469003)) (node (lf 132506789159081) (lf 108863060230186) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227975) (lf 7748524331441874059332) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 13355786375) (lf 3277139) (lf 9002920943954426413126) (lf 13355786375)) (node (lf 12819226791) (lf 8043744273325080887326) (lf 12819226791) (lf 12819226791)) (node (lf 44535523139655) (lf 7748515291257270468616) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925291) (lf 127556503011396) (lf 1925291) (lf 1925291))) (node (node (lf 44533509398537) (lf 878288798956634136) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825541145) (lf 909815644542287880) (lf 3825541145) (lf 3825541145)) (node (lf 12544200349672429731908) (lf 1125982378402168844) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104664576213) (lf 909809593067388950) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120409073901723) (lf 8855148807692109463576) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 891797393312587802) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 1108000964973576204) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 9224480007033692536858) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100066833784966) (lf 6862963500321660567580) (lf 100066833784966) (lf 100066833784966)) (node (lf 114912455614661) (lf 1062924286097981448) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070935) (lf 9224281842053018107918) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 8560181056392919564330) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653521) (lf 7600959373956556062766) (lf 11879653521) (lf 11879653521)) (node (lf 13893198023) (lf 8560235080896750436360) (lf 13893198023) (lf 13893198023)) (node (lf 139104396091597) (lf 135253487173706) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447049751) (lf 7600743184681767469072) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624059232283) (lf 111061479538700) (lf 67624059232283) (lf 67624059232283)) (node (lf 48934106587207) (lf 909818389160312844) (lf 48934106587207) (lf 48934106587207)) (node (lf 205616661053494) (lf 8560181045397803286550) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 17044242358287) (lf 7895990173451506008088) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056817) (lf 1098969579348983846) (lf 1056817) (lf 1056817)) (node (lf 121510733439179) (lf 115458251046926) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 1098969576328544294) (lf 2056415) (lf 2056415))) (node (node (lf 15637881001) (lf 7822257242551085383708) (lf 15637881001) (lf 15637881001)) (node (lf 7969930299079227113608) (lf 82472499068936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1056857) (lf 134150485868566) (lf 1056857) (lf 1056857)) (node (lf 3457325) (lf 9076861027243566923818) (lf 3457325) (lf 3457325)))) (node (node (node (lf 909820593553129611) (lf 3408241) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1499191) (lf 7600959380553625829434) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 891790796242665484) (lf 14027448521) (lf 14027448521)) (node (lf 15772278959) (lf 137455463252086) (lf 15772278959) (lf 15772278959))) (node (node (lf 7896026205551489900690) (lf 7379472327789397770256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1126004373065261226) (lf 1098966829294845966) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 122609976631495) (lf 1125993373518610444) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440295481) (lf 9002758790178584969242) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7010483411371519295630) (lf 7600896311467144855576) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1728707) (lf 891820483057057825) (lf 1728707) (lf 1728707)) (node (lf 9224371956933029675210) (lf 9224065669270903930894) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 7748542329347709157414) (lf 3514795) (lf 3514795))) (node (node (lf 1417261) (lf 6862945487022662680606) (lf 1417261) (lf 1417261)) (node (lf 129206375243915) (lf 675614714251886600) (lf 129206375243915) (lf 129206375243915)) (node (lf 1990851) (lf 11140481062) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 1098987168514752562) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1216014783430770703) (lf 3473785) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015642742935) (lf 88520216551438) (lf 105015642742935) (lf 105015642742935)) (node (lf 133605092925651) (lf 14093533196) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 8560036930209727168534) (lf 16846332147) (lf 16846332147))) (node (node (lf 32437673631771) (lf 7379400274593406222360) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 16778535034) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 1126007667169984524) (lf 5973401685) (lf 5973401685)) (node (lf 16980599027) (lf 1125984577425653786) (lf 16980599027) (lf 16980599027))) (node (node (lf 1409192) (lf 6420178592157042720796) (lf 1409192) (lf 1409192)) (node (lf 118211393167559) (lf 1044950573076250706) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389369885) (lf 1107963581577969678) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 909820588183666730) (lf 3490073) (lf 3490073))) (node (node (lf 34637770743847) (lf 7379535385880762466334) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947084) (lf 9002758780282980319240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033337000) (lf 129753781469226) (lf 131957033337000) (lf 131957033337000)) (node (lf 3424585) (lf 9224263857341322543172) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1597575) (lf 3244363) (lf 9076707919149887209540) (lf 1597575)) (node (lf 97318524510351) (lf 8043618172535514284062) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 7748398197666958622728) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 13288128562) (lf 7315742795) (lf 7315742795))) (node (node (lf 113811198828687) (lf 3244411) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287310998) (lf 725157614459142152) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206034056162730178) (lf 16778215436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1126035163149394130) (lf 765694403380854806) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1270064576834273307) (lf 6346391613663047041048) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12684992669) (lf 765700457405693974) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 1098987168514752524) (lf 5973385241) (lf 5973385241)) (node (lf 16846250203) (lf 9224254827052323602458) (lf 16846250203) (lf 16846250203))) (node (node (lf 1324087980348211239) (lf 7526983236581629083676) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 927851487757353094) (lf 1108015261510713452) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 14832804045) (lf 8560172033800502018062) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 1107978974740758570) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 9224317903835385970762) (lf 13355901063)) (node (lf 3288719377) (lf 7379517376979811090472) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534031) (lf 9224254817156718952456) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727060930667) (lf 111063962566726) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 936836693155233928) (lf 878288799225069596) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416639129) (lf 1125988426656464904) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206611) (lf 891797393312530444) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664330421) (lf 1107967979624480790) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8043618171440365453450) (lf 7379454317788934766616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 765703206922960934) (lf 1564855) (lf 1564855)) (node (lf 67626206978075) (lf 1108019656671526924) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067245757) (lf 7748398214159633039398) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11879653543) (lf 6862972507520915324956) (lf 11879653543) (lf 11879653543)) (node (lf 114912455614601) (lf 5682236760618164142088) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827031) (lf 9224434964440348983310) (lf 1827031) (lf 1827031)) (node (lf 3424553) (lf 8707773023381373927466) (lf 3424553) (lf 3424553)))) (node (node (node (lf 756688309946753158) (lf 3260771) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 168228903354419) (lf 8043618185729653817398) (lf 168228903354419) (lf 168228903354419)) (node (lf 14966972615) (lf 9224434961141814099976) (lf 14966972615) (lf 14966972615)) (node (lf 1135039063399415980) (lf 135254024044626) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 100615582834835) (lf 7600761199080276983824) (lf 100615582834835) (lf 100615582834835)) (node (lf 67623924949035) (lf 725162012908371982) (lf 67623924949035) (lf 67623924949035)) (node (lf 47834326425623) (lf 1107976775717404684) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 8707809041183276679190) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52231030431771) (lf 7379508360984463310872) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564833) (lf 891806195512819754) (lf 1564833) (lf 1564833)) (node (lf 138003542139035) (lf 137448483930126) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056893) (lf 8560172046994641551398) (lf 1056893) (lf 1056893))) (node (node (lf 58827831894059) (lf 9297996768450533867548) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 107761266884616) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 10335174682) (lf 1826977) (lf 1826977)) (node (lf 3457327) (lf 891820483057057842) (lf 3457327) (lf 3457327)))) (node (node (node (lf 42334217707533) (lf 3178869) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680279) (lf 8043708259921224646714) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027432081) (lf 1098956382188716044) (lf 14027432081) (lf 14027432081)) (node (lf 62129722695729) (lf 8559982887014198624278) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028833030774806) (lf 7600878292670588829712) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124085) (lf 11141390374) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164759) (lf 127550328553484) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456441) (lf 7305676349792728727578) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1318945) (lf 7896107267041817853976) (lf 1318945) (lf 1318945)) (node (lf 1459212463857270853) (lf 1044942876494856260) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9224371956382669815962) (lf 765690005334343694) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440913) (lf 8707809049979369701414) (lf 3440913) (lf 3440913))) (node (node (lf 90673421238059478307651596) (lf 8043555122140730982430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8634004080183119200394) (lf 6125012661583527231496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 127554489745446) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506497) (lf 1107996566926999602) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 106662426919046) (lf 3457357) (lf 9002956971651933814852) (lf 106662426919046)) (node (lf 105015105904807) (lf 7527172388865490616350) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898132676) (lf 909801896485994504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7181262891) (lf 15838576690) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600842271574581174410) (lf 3391869) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1515577) (lf 725162012505718792) (lf 1515577) (lf 1515577)) (node (lf 8929206034056095482002) (lf 891795194289242124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 8560054944608236683286) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102814874558603) (lf 6862900447727854010392) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341815) (lf 1044923634303172630) (lf 4228341815) (lf 4228341815)) (node (lf 14564384981) (lf 1044946171204288524) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084845) (lf 8707809043382299934746) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100617059377319) (lf 8043492070646436053020) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964805) (lf 675614712372756488) (lf 48933166964805) (lf 48933166964805)) (node (lf 14832738461) (lf 9224254820455253835790) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 7748515309948968140842) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1677860873) (lf 3391835) (lf 9224434997425697816650) (lf 1677860873)) (node (lf 7583703057) (lf 9150485872852442087464) (lf 7583703057) (lf 7583703057)) (node (lf 12322848423588720590862) (lf 9002902895471056437256) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68726792233005) (lf 134153707094086) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 981891931754414110) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 88520752545804) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406084) (lf 1098962979258581004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513849524) (lf 7748515298953851863062) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10478164982626875817996) (lf 6641611576436974796824) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516157) (lf 891803990382395425) (lf 516157) (lf 516157)) (node (lf 67626341195803) (lf 84671925010446) (lf 67626341195803) (lf 67626341195803)) (node (lf 1139548161054703804) (lf 9076563787469136674854) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 128104984289447) (lf 8043591149838238384156) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 7231763262812585050120) (lf 128107132035269) (lf 128107132035269)) (node (lf 1826975) (lf 10066739222) (lf 1826975) (lf 1826975)) (node (lf 3162411) (lf 8560235099588448108586) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900812294652559497) (lf 3211625) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 64325255864371) (lf 7896107283534492270646) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465229) (lf 9529573388) (lf 5436465229) (lf 5436465229)) (node (lf 1974507) (lf 135255500439656) (lf 1974507) (lf 1974507))) (node (node (lf 100615985488019) (lf 7379409277394614468624) (lf 100615985488019) (lf 100615985488019)) (node (lf 138001394393259) (lf 765700456868823054) (lf 138001394393259) (lf 138001394393259)) (node (lf 103366625961301253300994070) (lf 891806189405683724) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 9224434968838395494422) (lf 16577650871) (lf 16577650871))) (node (node (lf 87421577519247) (lf 7527091320773662916632) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515697) (lf 1125993376136511530) (lf 1515697) (lf 1515697)) (node (lf 138003676356811) (lf 6272586617472006963214) (lf 138003676356811) (lf 138003676356811)) (node (lf 3252619) (lf 9224254833649393369126) (lf 3252619) (lf 3252619))) (node (node (lf 1342130966965354539) (lf 8043735265026314502172) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246156383649867) (lf 127552476479496) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1777873) (lf 115459056353306) (lf 1777873) (lf 1777873)) (node (lf 3277107) (lf 1062957271447273522) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1171471) (lf 3277175) (lf 1171471) (lf 1171471)) (node (lf 65425170161703) (lf 8855419042361449857082) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 10334978060) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 9224065673668950442006) (lf 16175177961) (lf 16175177961))) (node (node (lf 119307280507017) (lf 7527172381168909221904) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 13154656324) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 137447141163020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121530463204868280) (lf 882790193923768346) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 270353) (lf 7896134288639582126104) (lf 270353) (lf 270353)) (node (lf 116561924366530) (lf 1044943976006484038) (lf 116561924366530) (lf 116561924366530)) (node (lf 8389369947) (lf 7748398200965493506062) (lf 8389369947) (lf 8389369947)) (node (lf 3211543) (lf 9076861025044543668262) (lf 3211543) (lf 3211543))) (node (node (lf 15906218155) (lf 8043564129339985739806) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162635) (lf 7748326140072920563720) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621361843598065704) (lf 137450094542886) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293509) (lf 1126029657402867762) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 9597689991) (lf 3162451) (lf 9224434994127162933316) (lf 9597689991)) (node (lf 12819226795) (lf 8043699237328807100446) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472097464516) (lf 1107960283043086344) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726059) (lf 108864805060676) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 3506557) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639465) (lf 88519813251080) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 1062931982679457804) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675405039931916340) (lf 9224137731262988501014) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 120407194820755) (lf 7822131139562495524888) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309023) (lf 1125988427595989014) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 1044950569250865164) (lf 14564368585) (lf 14564368585)) (node (lf 68727732019261) (lf 9224434971037418749978) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 819750800968704134) (lf 6862945485923151052828) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259970569) (lf 882780298318807048) (lf 57729259970569) (lf 57729259970569)) (node (lf 6376087583) (lf 9076689875064563744782) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 9076680883258471776298) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899151881) (lf 3440993) (lf 4899151881) (lf 4899151881)) (node (lf 11879686313) (lf 7379535394676855488558) (lf 11879686313) (lf 11879686313)) (node (lf 14027448519) (lf 9002920909869565952008) (lf 14027448519) (lf 14027448519)) (node (lf 139104127639757) (lf 127556905664586) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650343447) (lf 981896882039767116) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 10804936716) (lf 1531963) (lf 1531963)) (node (lf 1098999269653364932) (lf 91262820859916) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 205616728432726) (lf 9076680872263355498518) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 990895282853224602) (lf 7527055291976643887128) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 499769) (lf 945847192018108454) (lf 499769) (lf 499769)) (node (lf 67626072629275) (lf 107761669537806) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056439) (lf 909818389160411174) (lf 2056439) (lf 2056439))) (node (node (lf 11879653513) (lf 7379535384781250838556) (lf 11879653513) (lf 11879653513)) (node (lf 128106595131529) (lf 9002650693891923230728) (lf 128106595131529) (lf 128106595131529)) (node (lf 761945) (lf 115458787917846) (lf 761945) (lf 761945)) (node (lf 3309867) (lf 8707908131370195288106) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11476885643) (lf 3244397) (lf 11476885643) (lf 11476885643)) (node (lf 16443187381) (lf 8043744286519220420662) (lf 16443187381) (lf 16443187381)) (node (lf 5436416017) (lf 765690004797243404) (lf 5436416017) (lf 5436416017)) (node (lf 16174932143) (lf 137454792163436) (lf 16174932143) (lf 16174932143))) (node (node (lf 118209782210711) (lf 8043492064049366286352) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001528610971) (lf 909815644944941070) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441748119) (lf 1062942977795899404) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393817) (lf 7231871359099246788634) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 105014031999119) (lf 8043600154838469885976) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 115459526115378) (lf 1614019) (lf 1614019)) (node (lf 120410684874907) (lf 8559982882616152113166) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 9002902911963730853926) (lf 3416479) (lf 3416479))) (node (node (lf 1053937981860438154) (lf 9298140883638609985564) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 113813212455051) (lf 137448081276936) (lf 113813212455051) (lf 113813212455051)) (node (lf 2900074) (lf 135250265948186) (lf 2900074) (lf 2900074)) (node (lf 3424565) (lf 909835981346619442) (lf 3424565) (lf 3424565)))) (node (node (node (lf 43433863667727) (lf 3408249) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 8855355999663247949896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 185823505580115) (lf 13153894412) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175145137) (lf 7305658333195195957270) (lf 16175145137) (lf 16175145137))) (node (node (lf 7969822190145161576584) (lf 5829873772398985314328) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 15839010924) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061472918) (lf 1044942872669356044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1702428837122097210) (lf 1062934181702942746) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1319057) (lf 9150548914451132366872) (lf 1319057) (lf 1319057)) (node (lf 179225630408775) (lf 1044946175029739594) (lf 179225630408775) (lf 179225630408775)) (node (lf 6241820701) (lf 945833992576712718) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 9224480013630762303526) (lf 3408153) (lf 3408153))) (node (node (lf 1433647) (lf 7600878300367170224158) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 7748380183268449107976) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835670185) (lf 111062083518506) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260743) (lf 8560181070686570725444) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 10134610055) (lf 3293523) (lf 9076707920249398837318) (lf 10134610055)) (node (lf 11745419407) (lf 8855419026968287068190) (lf 11745419407) (lf 11745419407)) (node (lf 44535523139599) (lf 8560172030501967134728) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846250187) (lf 129755526299716) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072140) (lf 878297595049787416) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 945844441561317384) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262509879364) (lf 747682203089190924) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576181) (lf 945838390623223830) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6862900449933387776138) (lf 9150296712871999160344) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 891801247240732698) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 1099005860212703244) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672121417788) (lf 765703199473877030) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100067236438150) (lf 7379472334386467536924) (lf 100067236438150) (lf 100067236438150)) (node (lf 119310502125765) (lf 1098953083653816328) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967070927) (lf 8560235084195285319694) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 9076689890457726533674) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686377) (lf 8855337970971087274030) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 8707809033486695284744) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 137452510462026) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1252030385236410391) (lf 7895891089861657165840) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 34638576115755) (lf 134148203487244) (lf 34638576115755) (lf 34638576115755)) (node (lf 65426915254355) (lf 945847186716147724) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130803) (lf 7748542320551616135190) (lf 16712130803) (lf 16712130803))) (node (node (lf 34636696870935) (lf 8043564126041450856472) (lf 34636696870935) (lf 34636696870935)) (node (lf 96718788214909369626001440) (lf 1098969577201500198) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139091) (lf 127552879132686) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 1107976775717503014) (lf 2056383) (lf 2056383))) (node (node (lf 15637749897) (lf 7896044218846057807900) (lf 15637749897) (lf 15637749897)) (node (lf 8560226109437932765320) (lf 84671522357256) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 106390194915959185433296928) (lf 135249997512726) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506477) (lf 9224434979833511772202) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1946296333) (lf 3457393) (lf 1946296333) (lf 1946296333)) (node (lf 31339772796967) (lf 7822320309438543102010) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948559) (lf 909805195020582924) (lf 16174948559) (lf 16174948559)) (node (lf 1695919) (lf 6125012669280108625942) (lf 1695919) (lf 1695919))) (node (node (lf 7896026202252887867526) (lf 7379481334988652527632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004373065261210) (lf 1107974028549603342) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068499) (lf 107756703334412) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950812216) (lf 9076545766473557393434) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191075032088930599054) (lf 7896044216647034552344) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 891820489163980868) (lf 1613893) (lf 1613893)) (node (lf 8191345281055680184474) (lf 747675606824828942) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3547567) (lf 9002920926362240368678) (lf 3547567) (lf 3547567))) (node (node (lf 59926672416811) (lf 7379454321087469649950) (lf 59926672416811) (lf 59926672416811)) (node (lf 129207314800843) (lf 7231799291609604079624) (lf 129207314800843) (lf 129207314800843)) (node (lf 16242262210) (lf 107763280150566) (lf 16242262210) (lf 16242262210)) (node (lf 3375425) (lf 1126008766681628722) (lf 3375425) (lf 3375425)))) (node (node (node (lf 96216999387275) (lf 3506553) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802505322663) (lf 91270270689318) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211795902611) (lf 15570108428) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 8707610882799672016918) (lf 16443662547) (lf 16443662547))) (node (node (lf 50029859676187) (lf 7600761203478323494936) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 16778272890) (lf 12685107357) (lf 12685107357)) (node (lf 8120901719) (lf 909835981346619404) (lf 8120901719) (lf 8120901719)) (node (lf 16980599019) (lf 7305793443383040573466) (lf 16980599019) (lf 16980599019))) (node (node (lf 1474728) (lf 6641539521041959993372) (lf 1474728) (lf 1474728)) (node (lf 113812943986823) (lf 1108000967859552338) (lf 113812943986823) (lf 113812943986823)) (node (lf 14832853205) (lf 1125977980355887118) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 945849385739501610) (lf 3522841) (lf 3522841))) (node (node (lf 25841409253391) (lf 7527109338470707314718) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 9076545756577952743432) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136355079848104) (lf 134151828045866) (lf 136355079848104) (lf 136355079848104)) (node (lf 3457353) (lf 7748542345840383574084) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1204363) (lf 3260747) (lf 9224281871739832057924) (lf 1204363)) (node (lf 11879702699) (lf 8855274911780210950174) (lf 11879702699) (lf 11879702699)) (node (lf 130306960629963) (lf 9224137723566407106568) (lf 130306960629963) (lf 130306960629963)) (node (lf 7315742763) (lf 13556596786) (lf 7315742763) (lf 7315742763))) (node (node (lf 6420178585566483398790) (lf 3277179) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107986675685179542) (lf 9127075848) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8043744303020015894674) (lf 747680004065902604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 7231889371298733047830) (lf 2007157) (lf 2007157))) (node (node (lf 1270064576834289691) (lf 6420178589958019465240) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091053) (lf 891801246972297238) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 1107994367903711244) (lf 8120901705) (lf 8120901705)) (node (lf 138005018534075) (lf 8560181047596826542106) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 161631296618535) (lf 7600770212876601507868) (lf 161631296618535) (lf 161631296618535)) (node (lf 963880284776317062) (lf 1126029660020228204) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16980353237) (lf 8707745986390446866446) (lf 16980353237) (lf 16980353237)) (node (lf 3326235) (lf 1125993373518676010) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 9224416983027188301898) (lf 13356032135)) (node (lf 7583703087) (lf 8043618178033072422952) (lf 7583703087) (lf 7583703087)) (node (lf 52232104501263) (lf 7453376393276635529224) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727060930637) (lf 115462009143366) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 936845490254913678) (lf 878304192388087836) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16711622839) (lf 88520215609356) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319301) (lf 945840589646282764) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863572) (lf 1125982378402398230) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8043618172539877081226) (lf 7600815246673852039192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 91270270042150) (lf 12819226783) (lf 12819226783)) (node (lf 52232909905995) (lf 1126034055449444364) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067180253) (lf 8560054953404329705510) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12416524455) (lf 7600842270470639566876) (lf 12416524455) (lf 12416524455)) (node (lf 128107668906183) (lf 6124958618387998687240) (lf 128107668906183) (lf 128107668906183)) (node (lf 14967038111) (lf 84672461881366) (lf 14967038111) (lf 14967038111)) (node (lf 3457321) (lf 9002920928561263624234) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900803498022609030) (lf 3309923) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 168229171789875) (lf 9150422830154240180278) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609439662223) (lf 9076897037348888281096) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080994218401956012) (lf 137453047332946) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118207768879251) (lf 8043483056850111528976) (lf 118207768879251) (lf 118207768879251)) (node (lf 67623924949019) (lf 747675606019481614) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003799) (lf 1125991174495322124) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880279) (lf 9076743922658138800150) (lf 16577880279) (lf 16577880279))) (node (node (lf 34636696838159) (lf 7600869289869380583448) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548473) (lf 909820594022334506) (lf 1548473) (lf 1548473)) (node (lf 122610245066955) (lf 5682272792713718054926) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 8707745999584586399782) (lf 1056889) (lf 1056889))) (node (node (lf 1342104577880981547) (lf 8043681221830785957916) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 50033081294923) (lf 108860778528776) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 107762474844186) (lf 1810649) (lf 1810649)) (node (lf 3162419) (lf 909834881834975282) (lf 3162419) (lf 3162419)))) (node (node (node (lf 3020136461) (lf 3309941) (lf 3020136461) (lf 3020136461)) (node (lf 30239992635415) (lf 9298086856935755857978) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948553) (lf 1107963581577674764) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132188794928) (lf 8707556839604143472662) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 84628054252200188107210760) (lf 7896026197850478526480) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 11408850977) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 129749620244492) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531563521933528) (lf 8707628899397204787226) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 270367) (lf 9150485864056349065240) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 909835987185123398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810525) (lf 7231889366900686536718) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 9002956955159259398182) (lf 3457297) (lf 3457297))) (node (node (lf 11068532865974057410572) (lf 6862972508620426952734) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8634058123378647646346) (lf 693629112761401352) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1621361844068098120) (lf 129753513033766) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522881) (lf 1126010965704917042) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 106505) (lf 3490125) (lf 9076743947946906239044) (lf 106505)) (node (lf 96218744414351) (lf 7600959365160463040542) (lf 96218744414351) (lf 96218744414351)) (node (lf 990906280989769924) (lf 945830694041829384) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1941739) (lf 16375513138) (lf 1941739) (lf 1941739))) (node (node (lf 7600842271574581174406) (lf 3416479) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825655861) (lf 693629111620550664) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 909809593067159564) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 8707628897198181531670) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407060603019) (lf 7379409281792660979736) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341807) (lf 1062938032812687382) (lf 4228341807) (lf 4228341807)) (node (lf 14564384969) (lf 1098989367538040844) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084829) (lf 9224317877447106904090) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 96218610196615) (lf 8855148809891132719132) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259987013) (lf 693629111150673928) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980353181) (lf 7453376396575170412558) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 8560172049193664806954) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751602697) (lf 3318163) (lf 9076897073632771997770) (lf 2751602697)) (node (lf 11879702701) (lf 7896134297435675148328) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 9076689871766028861448) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314408012) (lf 135253218738246) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14161240211) (lf 963877534855512118) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 88521021014028) (lf 12416524441) (lf 12416524441)) (node (lf 990910679573217476) (lf 1107970178647539724) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1135043461982617780) (lf 8560172038198548529174) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 85837127663781805736280076) (lf 6715398552731947221016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516153) (lf 891803996489564198) (lf 516153) (lf 516153)) (node (lf 67626072694859) (lf 91268994875406) (lf 67626072694859) (lf 67626072694859)) (node (lf 1139548161054572732) (lf 9224137740059081523238) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 101716168335497) (lf 6863008536317934354460) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 7453124191697502322696) (lf 114912455598217) (lf 114912455598217)) (node (lf 778333) (lf 107762206408726) (lf 778333) (lf 778333)) (node (lf 3195179) (lf 8707809052178392956970) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10403045515) (lf 3309929) (lf 10403045515) (lf 10403045515)) (node (lf 1387141674337476658) (lf 7896125297933001785398) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 5436465225) (lf 675618010907656204) (lf 5436465225) (lf 5436465225)) (node (lf 16175161519) (lf 137454523727976) (lf 16175161519) (lf 16175161519))) (node (node (lf 118208171532435) (lf 7526983229984559317008) (lf 118208171532435) (lf 118208171532435)) (node (lf 138001394393243) (lf 88520215904270) (lf 138001394393243) (lf 138001394393243)) (node (lf 103367511432038939215151126) (lf 909820588183601164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117028513516011702) (lf 9224480004834669281302) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 105014032031895) (lf 7600878297068635340824) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515681) (lf 107762944606258) (lf 1515681) (lf 1515681)) (node (lf 122610245001371) (lf 693632411296284686) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 7453376409769309945894) (lf 3285391) (lf 3285391))) (node (node (lf 1342130966965370923) (lf 8043744272225569259548) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1486246157188956235) (lf 129751499767816) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1777825) (lf 127553684439066) (lf 1777825) (lf 1777825)) (node (lf 3309875) (lf 1098986069003108402) (lf 3309875) (lf 3309875)))) (node (node (node (lf 25840603766799) (lf 3309943) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161687) (lf 9150566947541339553850) (lf 65425170161687) (lf 65425170161687)) (node (lf 50033618231379) (lf 11140382732) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177937) (lf 6272640665065582018582) (lf 16175177937) (lf 16175177937))) (node (node (lf 828750302635278472) (lf 7600959357463881646096) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074909) (lf 13288874054) (lf 4094074909) (lf 4094074909)) (node (lf 8191327264458147414166) (lf 891820483057057804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 891797393312727066) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 8043708241229526974488) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 1044943973859000390) (lf 1630279) (lf 1630279)) (node (lf 6241869853) (lf 9224137726864941989902) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 9224434977634488516646) (lf 3277079) (lf 3277079))) (node (node (lf 15906250925) (lf 6862999530218191224862) (lf 15906250925) (lf 15906250925)) (node (lf 59928551710789) (lf 747672308289945608) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803273) (lf 11408916522) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162439) (lf 1126035154961088562) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 10134560903) (lf 3195219) (lf 9224471022924181962820) (lf 10134560903)) (node (lf 11745452175) (lf 7896134291938117009438) (lf 11745452175) (lf 11745452175)) (node (lf 1062970472298815684) (lf 1125974681821003784) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 2056427) (lf 111063828348996) (lf 2056427) (lf 2056427))) (node (node (lf 44531361898505) (lf 3539325) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639449) (lf 882794046778015752) (lf 3825639449) (lf 3825639449)) (node (lf 64327672045651) (lf 1098960780235292684) (lf 64327672045651) (lf 64327672045651)) (node (lf 1675407238955171892) (lf 882787994900512790) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 102815008776331) (lf 7895918115857467949080) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 747686059164614682) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 1062964968028782604) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366077) (lf 9076897047244492931098) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100067236446375) (lf 7379454319987958022172) (lf 100067236446375) (lf 100067236446375)) (node (lf 99135754527527676485877768) (lf 891787497707765768) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6376054815) (lf 9224263827654508593166) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 9224254835848416624682) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899282953) (lf 3473761) (lf 4899282953) (lf 4899282953)) (node (lf 11879686289) (lf 8043618181331607306286) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 9076707886164538376200) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639725) (lf 129755928952906) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836387863) (lf 5829855753602429288464) (lf 47830836387863) (lf 47830836387863)) (node (lf 33539064487979) (lf 107762944606220) (lf 33539064487979) (lf 33539064487979)) (node (lf 1098999269854716100) (lf 882796790993436684) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 205616728432694) (lf 9224254824853300346902) (lf 205616728432694) (lf 205616728432694))) (node (node (lf 120958896832669) (lf 7600842268271616311320) (lf 120958896832669) (lf 120958896832669)) (node (lf 499761) (lf 1044926383820439590) (lf 499761) (lf 499761)) (node (lf 104576584825608357357961242) (lf 108861181181966) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846348511) (lf 945847186716246054) (lf 16846348511) (lf 16846348511))) (node (node (lf 15637815465) (lf 7527109337371195686940) (lf 15637815465) (lf 15637815465)) (node (lf 128107132035209) (lf 9076437670186895654920) (lf 128107132035209) (lf 128107132035209)) (node (lf 761937) (lf 127553416003606) (lf 761937) (lf 761937)) (node (lf 3326251) (lf 9224416965435002257450) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624369291) (lf 3342701) (lf 13624369291) (lf 13624369291)) (node (lf 16443220149) (lf 9150548930943806783542) (lf 16443220149) (lf 16443220149)) (node (lf 7583965201) (lf 78068681129996) (lf 7583965201) (lf 7583965201)) (node (lf 1925327) (lf 135256305746036) (lf 1925327) (lf 1925327))) (node (node (lf 6715326495144419672198) (lf 6715371526736136437776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001260044443) (lf 1044923633766301710) (lf 138001260044443) (lf 138001260044443)) (node (lf 135804250415303) (lf 1098971775351734284) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 7305658335394219212826) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 122606218043535) (lf 9150404799263056248856) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 127554154201138) (lf 1630403) (lf 1630403)) (node (lf 138003407855771) (lf 9002704740385986658318) (lf 138003407855771) (lf 138003407855771)) (node (lf 3449251) (lf 9076689888258703278118) (lf 3449251) (lf 3449251))) (node (node (lf 1053944578930204810) (lf 6641584558137745408030) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129207314784459) (lf 6124994647185017716744) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990891) (lf 137449289236506) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 1044943972181000242) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1216014782356914191) (lf 3424633) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 101717107859607) (lf 9298077857433082495048) (lf 101717107859607) (lf 101717107859607)) (node (lf 185823505596499) (lf 13288128524) (lf 185823505596499) (lf 185823505596499)) (node (lf 1085497268139327664) (lf 7453232285785140805654) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 972878685320454280) (lf 6420169582758764707864) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 16510099574) (lf 8389107741) (lf 8389107741)) (node (lf 9076798001593970114710) (lf 1062957271447273484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13946297033705294348346) (lf 1098962979258777626) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12148121769) (lf 6198817663272125448220) (lf 12148121769) (lf 12148121769)) (node (lf 179226167279687) (lf 1107996569813041226) (lf 179226167279687) (lf 179226167279687)) (node (lf 8389369933) (lf 1044913185855258638) (lf 8389369933) (lf 8389369933)) (node (lf 3424537) (lf 882798990016790570) (lf 3424537) (lf 3424537))) (node (node (lf 26941189349415) (lf 7896026205547059920926) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 8560036922513145774088) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355549880520) (lf 115460130095146) (lf 136355549880520) (lf 136355549880520)) (node (lf 3293511) (lf 9002902928456405270596) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 11208351879) (lf 3342675) (lf 9224281872839343685702) (lf 11208351879)) (node (lf 12819226767) (lf 9150566932148176764958) (lf 12819226767) (lf 12819226767)) (node (lf 44535523106831) (lf 8707745983091911983112) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250155) (lf 134153572876356) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907429036952849072136) (lf 900827138058944536) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 1044923633363648520) (lf 8120639513) (lf 8120639513)) (node (lf 12544308438262711230532) (lf 765696601867108364) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104933028053) (lf 1044917583901769750) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8043492070650799079562) (lf 9297870665461944008728) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564859) (lf 891797397272313882) (lf 1564859) (lf 1564859)) (node (lf 16711884953) (lf 1099008059235991564) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792886373586534460) (lf 7231889380094826070054) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1384489) (lf 8043555121041219354652) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 1107960283042775048) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827035) (lf 9002956941965119864846) (lf 1827035) (lf 1827035)) (node (lf 3309863) (lf 9224263843047671382058) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92919001391241) (lf 3162467) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686353) (lf 9298059828740921819182) (lf 16174686353) (lf 16174686353)) (node (lf 14966972619) (lf 9002956938666584981512) (lf 14966972619) (lf 14966972619)) (node (lf 132507057627309) (lf 127557442535506) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252047977422454807) (lf 5829873768000938803216) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 34638576050203) (lf 134151224066060) (lf 34638576050203) (lf 34638576050203)) (node (lf 65427317907539) (lf 1044926379994693644) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775538359) (lf 8707773012386257649686) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 52228882915351) (lf 9150368770466037219352) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564861) (lf 1107976778603741222) (lf 1564861) (lf 1564861)) (node (lf 121510733439131) (lf 129751902421006) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023647) (lf 1125991174495420454) (lf 2023647) (lf 2023647))) (node (node (lf 8560118009301034123400) (lf 8043618171436002656284) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262138234951729288) (lf 91268592222216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1827037) (lf 137449020801046) (lf 1827037) (lf 1827037)) (node (lf 3522861) (lf 9076897056040585953322) (lf 3522861) (lf 3522861)))) (node (node (node (lf 3020038157) (lf 3482023) (lf 3020038157) (lf 3020038157)) (node (lf 31339772796951) (lf 8043681238323460374586) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448465) (lf 945833992576417804) (lf 14027448465) (lf 14027448465)) (node (lf 131957100495022) (lf 6272586621870053474326) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 7896026205551489900678) (lf 7527055287578597376016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1126003273486385306) (lf 1125988427059118094) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122609976631447) (lf 108856349179916) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445145505848) (lf 9224119719063502241818) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843104918) (lf 8043618169236979400728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5167980613) (lf 891820487016497220) (lf 5167980613) (lf 5167980613)) (node (lf 9224371956933029675162) (lf 7305658328797149446158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 9076707902657212792870) (lf 3211535) (lf 3211535))) (node (node (lf 59927477723179) (lf 7895963155152276619294) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410416439435) (lf 8707538817509052563464) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 945866977925742642) (lf 3408193) (lf 3408193)))) (node (node (node (lf 113810124972175) (lf 3539321) (lf 113810124972175) (lf 113810124972175)) (node (lf 135801968320663) (lf 134151224172660) (lf 135801968320663) (lf 135801968320663)) (node (lf 133605361361107) (lf 15838576652) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846348531) (lf 9002758787979561713686) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738724379) (lf 7895909108658213191704) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 747680004065992726) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 945864778902454284) (lf 5973401625) (lf 5973401625)) (node (lf 139105067229371) (lf 7748515301152875118618) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1474732) (lf 6715326497336932417564) (lf 1474732) (lf 1474732)) (node (lf 118210990497927) (lf 1108013062487457896) (lf 118210990497927) (lf 118210990497927)) (node (lf 14832853197) (lf 7305793436785970806798) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 1044928579018047530) (lf 3195163) (lf 3195163))) (node (node (lf 11142112670088899674126) (lf 7600896314765679738910) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 114912724082885) (lf 9224119709167897591816) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621220008) (lf 135251339690026) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3490121) (lf 8560199085085080240196) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p34557 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24248929127860a05fa892c17102660d4c2c6858f046a244448f890505e24482891c4f90a1e146c28a8917123a245414c868d0ae6078a890c5770c5a447e0f383fd0f7a203e41d880ea23b0f4c2ae511191061db20adc02b005a03e405e9119016601b40b7815b02ba0c9c19f85bf0b5604cc3a744c985ca0a3c120833d0992093a872c88f0fa5275e4978073129d25be0d58355073e43923ddc92d00e6251a3a7c8f700e623f2264c7d3111e1f7a0f1c747093e20843aa883310ea16f426486dc817b04ec07c80b3005a00bc04a816d00da003c05e86ef03c60a341a08347221e1d3c48182a90546242448585b905ba440a3a7c34706820abc4eb82dd13b5078e05e86ef0e9e04ec07c80b3006200b4017809502da0044007802b12de4464481890f18ea2aac5548c6f034a06ac88e8353223e24240bb890505e6448448a857502621e3c3ac87bb03c60704888512185e60d9c488857902621e3c3ac87bb03ce188c316891f0d4a1cb288fc30b05de447c48a857502621e2c3aa87df067a0a3c14c890b123a09f428d86eaa23f0bbc185851506ce24442bc81310f161d543ef833d051e0a64485891d04fa1baa88ed11d02fe0be463982c71219447617d81eb121a0b246385115820e20643c0c86b0f01444616482df121943a61638f76a1a3171c1e140bd8e9e04ec07c80b3006200b4017806d001e00ac05e8341221e434448181a718dd43461a780b3219d02f6015800f002205b404a802f005a00c43a780b312de434419f813b223a240c48780bd120a05fc1798c851556096434390e9122a15d488a50e9920a44443528911123e18b463f86ff8c22192205ec02d005602cc4b7813b005e003c0b68031012a1d3c868911d120605dc015802d016625bc09d800f02da00bc01880950e9e434488e8909190a31bc63986ff041a187c16981ed21f207644868c7f00e6016407f824118f202f430283d121d21db237fcc730276226c1a1833f01f231c40f982c30c22243437f85dca23b0d14077c0b301dd434609d806d21a1446e2fa86eca1ff2aa41a950d18166446448190ff120a0bcc0bf8c73155231bc0d2835305f20c0c486891f058615ec0f1813121a21eea87fc23521fe2aa40f58352a1ff03e46388c73058643fa88cc0b3222516e617785b8a223118428a836722223772206c61d0819445e09882530f1a21e43ea510b8cfe1772867c2af220d276630f85dc92df03e4036816f12de056a37fc2ef067e0c2c16f83190dfe242c48f828f219d25be07c910b01fe25ba4ebc2e9051a0aac15782a513ae27642dcc241061a16e4127510985fe08d41a950ffa21e43fc17d9108a22b04c43c687910eae1d6c4118895093e1c6c281891f0d422472889c17301dd25be1a2806d02ba0c9c2e085a10b5643ac49e807312dd44460d583c2a21f05bc0ad510d8c221772885c34500da057418e83270b8216ac875893192b601cc49850ff85b243fc0ad9109921a03d44fd510793ba441628e80f0a207276c157890ca2031e4419e875b0fc943fe0b78173121943f65728352a1f72c941a950f78c0e041c87b81cca1f327a407a8906a1ef1e0c87ac8590f6543ce30681caa1e318343028dfaa1df18341e69063a0c60732876c607039903d60b9851d01e943ae0b980f4a1d3220c40150e786aa1772872c0290019438e4028818a1c3003c63950df8ec21fca3a7c13b005e00b4007874f18e5426e262909b06ed437631085dca1b7186c2ee476190d61d8286cc3590c420fa286bc6190bb9435630b85dca1a70d5c1c150d190be1e3a867c7450af60cf409887df219b223c3c550cb8e9219a43b7c33d10ba217c3f1474f84ce02f43b7874f0f3a0622864c819218f21ac44250c586aa0e7c1c150c3800200241c4482591322092408c8991021207623a881d0d2e1d4443350c18f5a214e4408852a0b707f482d81caa17f1e640c34841908217522dcc7d30faa1d543ab87df0f1a0cf42dc81308307060c05e90bd8f3a42ee42c876e8fef20bc3fb50b983fa073a85bc4cb14ad1ede20c90568ea71d4c3db50b58c1a0f4483181cea1671d4c3d050b18f420de4857c7530ff11d7e441875ea15b138c01280e0a12f108c84b5079a0f2062a855c2472153092c0bf50a78aba42961ad90a38d061772850c0ad0019427e261909d86f2426e23b90998fe2220c40b50978c0a415a402c86b1009425624c9086a127067c0bd5091897211da847c26909864202846c0170019422e123907f08e94226417881c908b21142ea50878baa11d4422c8451037216440d5085873e17da841c2c320d51e662ea879911062102840c477049241fe40e882f0f9d41f644187c8a0f709a4835c5d520d6092283cc7990e961f24124424384ce090a83ac3f520d9090e83a8242a0ef091483ac7c90e961e640c4507384d20922838c8450ba941be83585d4a0db181482e5039a0722012835c84520d321643e65067a07a0732832c3eb20b9415e82b83d0a0c71ed4830c82f1011417e1f783cea0bb415c1e7505b8f5e1d2c3cc8186a0b300840065057a082201282ac37920a7411c40148019002414644087ea830b067c0c2504f803a0032826c0150019412e2ea837920932104823c8830fe141162ea903b039d410e43587b0a0831d3481fc8430ba940f62ea903b8f6240e64358842a06f1ebc81ac8830f31) (ReplayFast.packedGroup 6 0x28b20a4c28d05520abc1588945121e23ec0a4896687f303d4867802d005e00ac1fc87571207240c0378071124219744934757869e16e6059910487f303d41a7834d06820a3486780bd005a02540b6806d0022003c15482a3055e0ac463683f918ea069c0bf822103a204843ab80710faa16e2483c34d068223de0d3822087f305b449783f900de0c4c47a8909025a24721fcc90711ee24b449f8149828e04b6177874707f1048e0398071120d03d686780bd016600c4016802f012e05b4007802b024603d449289dd132e43ac0a484f90a32147c5148a2d0aea1d1c09640f58246433c05e80b3005a00bc0368011001e00ac07a890300de01c44908927126231d4554817d02f61f5417f822f02420c6c1a950f98cf61772498cae302fa05ec11782ff11fb0ca41a947d3845e07ca3ddc3670775048e8678031005a44b4091890f00de01c4499865d12c1060e18d87d2824744c489690cf005a01b4008800f02460d1463a81830faa048418d87bb0002000c08f4183824644b4007802b005a00c405990cf04860c840fa802f18e6060c10d8c6e8fe31fc41bb412b8b3a174a091d12d219e02cc018802d001e00ac0918aa9048604ac404c23106a504ae015802d006202cc867912d0246090c0fa812b001e44c40088c75005e0be412b812118e61ee40c18c6f031e06ac40480af0aae0474642805518e20b14486807112b520261aa824f155231ec171836d08c22024287839d18ee131448b807112d920262e983c10b360e22171c5150961090e1718754824704ac1259131219e00bc0368011001e048c1a88c75034a1f546378121056a090c639412398ea2aa41a982f90faa0486091800702411f561aa845b0b3a093c89285d307a614541b6475188ce19da3a7cab706a50c2e1b38585081d04ae898912d219e00b404a816d00da0044007802b0256001c005817f046a1d44185834506360c84091875700e216e422d859d0faa31d41b6824f0e9d1f562ce845b068a15fc1e985d308960e9c899430b8ea2003c008912d226204ac0bf82350016001c86780b3005a02540b6806d0f7231d4554835305f6048c3ab824f00e216e422d830a8b7323f44a3895b0b72253a3abc8f5121624342dc89088ea300ac0078011225a44c4095817f0016001c00190cf016600c4016806d05c61d5422d8757068a31d43dd875086171674185475788b608d4008800f18ea2aa41a982fb0ea3048c2ce824f06171d4489242e380e601c487c412ba25a44c486780bd005a0254008800f005604ac194834500da1d5c000800900ae2aac63a830b0f760b8c09047bb863231cc4978267033a31ba3abc31f02391d4688f874f8a2a174a095d12d2262433c05e80b3005a02540b6806d0022003c015812b03ea08c43a7805500ae2aac0bf8aa918e2088463c81db06a6063430682fb039604843da85210ea220241e880711216243426489088e9f08c408e817f05f644d45768352825702cc03690ff0012015402b8c7502fe2aa4638823506a60bec090812b05c71674892824f8afa15fc1b6412b95520d4c171816d0e9e1eec880893102561e343ab87d5049e0b141428c85225319fc86a50ff823a05fc17d823521fd275e23091190b3a09461e9844a849f093c12882990d0e44a428d911a8eab244c037893686170c2c0b6874f0f76275c177812b0a361e2c894875505321f7e3ef833ca077175481d81ca8307099c0c18071129d44d61aa896f001a063c0df5133843606fa4ebc343061605b43a787bb05de04ac3c587550fbe0cf4147829913ae44a42fa86eb04fa06fa898c0bd225f003c636512588b644942e9492f921601bc497512d816600ac8894a3b890e1224341856093d328ec039807113d128ee507806f147544ae1aa836aa19f0cac867512992e201cc49f5125873a112a88fc35907a60db463a511986ae0df4006510f833a06fa880c16d13ae24c43a787bb0b730a3c2dc50cf82de02cc03685ad02c541f61338dea90ef0b1412448398eba20f23dcc18d05011dfe4a58945099225623b6d07d0ed91d2e3ab8876825b04b42de878b111e20ca24dc56909350fe6880812a82b7223c3dc40bd816600c4016802f012a025c0b6806d002203e409d80bd02b60d041a3834f221e0fe447a890305520a8c1588909121624743a384c902061dfc3a5876d017e04cc410c5670b06162448c89150937164424d44c9861a13223e9c1d1031e08821fcc34f016600ac867426f8e8e094c3e987550fbe21d419e826f0db9056e05e813b01f200c4016802f012a025c008800f005644640ad88f51206243c0b89125067e0d0c1fc81330b1216342c789151222247c0bb890505ea15c4894891b08ce17cc33b8623223d13ee0b8858d02690fe6892833f027600b4015800f0022025c07c80bd2232056c47a8171121204cc2b385830b1216342c7891907f2245224ed12912210fe6488891f225a1d14347912b0de21c6c44888930eae1d64411880d093a14c41fc449b89f611bc2de849b1066223c410475b8eb620e42de512da24a056c015802d02764464172912b863e2432892c13b005a00ac0078011012e025401780f9017a44640ad88f502e2240c8928301026616342c781771222247c482912185ea4482894c5710c56447a892c02b001e004404b8095005e00b407c813b017a44640ad890311ea)) (q (ReplayFast.packedGroup 6 0x1df62de877d029522860b482f300c204c23b3c29f0a1616f43b380e4826704cc0c4489f841e076244ec25902fd0a7614e81a28ed320ec3b4489b89c60362446c35707420da23c8c83b0f2121a633c85dc90bb0d5c2ee484386ce105a3b7c76f0cd520fe16481cc90431b2c2ee47ed802a1fb23fec05900191fb6028800c8fd70fbc3a747e182d615ec3c547a790be1e9a068c0d101790fe60b583f88faf19f4353477790f21dda3ddc7e106791ec60b580e901421eae3bb88790ec91e8644c87d68f270a7c36e80e910fa1dee41d877a8613014c184478b85ee04c2121c68b04851df63be88308eff16f43b3c77710f220d23acc7590ecd1df644c879287f303a41fc81308ed71aec3aec7c90eaf220c434474d858e41aa38fc1a902f91ace239907f048916e61da83688ae31d743b54503a092175227cc169222d132612990e50ee9127641f85d48937175481c83cc87f31e2c447877487131d6442e438190be1ff2184c01f00190bf61cc835d096d0bd60d1875d0f550bc60de817a85db02ac846428d80ae0032137c22d08ae19aa121c2f10e3d078e447888c830720bc3f641498eba1df20a3c5d50fd6220441f4135809e049a099c7a1215e0dda096c26720f104ae27180bc822f009405e410d83961ec43a6884302190446057810f809e0032086c60d0ba9042e0ed903a82130c7408b816081eb17c437640ef81de0bac17389a081df266c17a89c4817b0d5c1c4409788c21eea014c031005a00bc04a8097002200ac86780bd01de03d448180f5051a02cc0b6806d05520a8c158810b022201c4087889f129625844a2896701761d1c4b2877f0052042408689630a061a3413782f112d2163c095410d8b1204aa084c10d02120032095c3470269043e15882a305520a34059810f025a04ac099891b12a625244ba85030d1a09bc176892b120e0b940e8895c8267143c410412b85620a8c154834d06820a344a3894f12e225ac3a385030d1a1324137895b05da04ac494412d82e212e405d891b129e250c4ab85030d1a078c22d87470ace15c4359894d0b3a23ea087c2b105460aa41a683470166145409681331042228c4a9894912ea1d1c264810f12b904ce15882a305520d341a388a1128e253c4b887470992043c4ad412d8a2a162415181710176253c22d8910822301b415882a305520d341a0828d02da2424485891d0e8e13248818111122a140c346826f05da2414095c1d111ed044644d806d05520d341a3810f8b1205c4099810d021200340c1817e82170a8c07a8123125e1d54085806f017624cc44e893b0a1e051a085c0f502461d54151892f05620aa41a3828d016605b44878909123a1d1c264910302162454281868d021e143c48b849b03c624642b8811107f1043e22d889b028e04ac48b849b1231042e091875500da162428a875681eb05c405982af054a042c07a8a25017628ac28980f082170abc0b880b3220d03d60b885b881df02f4867802d005e00ac07a80ef120503d605e90cf016600c4016809502da00ac07780f5121e01bc499849d021500a61c0818f0051042e118817106520d4c17e830912d21d14096877e81eb00ac0078011012e02540168031219e02f4077817101660524180810f09f217042e3850f0a36145407a823111f903d603780b302da01b4121889d127624fc49c80bb0e8e24bc24d893d021603d227cc49d09f1246e4a880bb12e51ace05d89510936255227cc06f016605b4121889d028e24ec493893908b604ac49e849b0e8a1d1c4a0893f0d42446a087c10f093b08c41808920821f226c0b6806d048613e42e085c70a1e146c28a8917123a24543a3849b1232042c24e86b301eb249408783df01e91ace48e891712161acc48f449d82162454180817106a6442411e8905123604d4088810f121a275c173849c82170c040b8810b0265247e3a08c82826b05c409a44f988b6226c0a38917123e24743a384f8924f0c041bec17106f9249688c800d032200a248fc45b22361a8c09586a1122a246448f8745093513e618081710256246424d891506fb162409b412b82e204aa0a4c02b0022025c0168031219e02f4077814906fa13e2410c5a306f620841ad84ee924305c447e412b8b0604aa410c5a306f613bc27a86810cb6177227cc06f02e202cc0b6806d048624b422d882109f217042e3850f0a36145449d893f12721d1c14c868d0936078c49e8571126a23ee1e99125081d208622d806f113a05b4410893f0e8e051c49d88fb02e224462d485d291f7160c2c4893d093624e2410c06f113a17d40a386eb127602ec361892e829300ac0088097012a00b401890cf017a03bc0a4837d84620ca40b8912706a505264848171016605b40368243029213e42e3850f0a3614548918917123a245448f874705321a3424d830903c6246409985710216043c4eb89108293116c44d8171028e245c1be8821123a1d1c0a448218bea1b0c375437d9136051c48b890912160df448e874709922434410875785fa116c0b881330212043488c83c112de0eea1bec45b0bea0f041be910f046a05fa1fcc4fb122105262d488210ba5051e22d81710b460dec2e983bb0b1216341b640ef82e203ba096c3210f7103d651d855c817b433c05e8031005a00bc04a816d001e03d414683f9029224944ee899705560acc0a38a23025a) (ReplayFast.packedGroup 6 0x357673a8b3d84d61aea59cc3eb07de0f1c1b68f4112ea39ca596c61706ae43e435d826b159639fa435d053207e410c2ea906110821d5c4358b2d1e662ce485c83cd0a4210642118d5d126a04d40fa82b5039d2ce62ea90891082411c59c4b2d8c2e2b1e1ab90f90d6a1b4c79d486b8c2e414c8389069207e410c2ea90891082411c4358b39158e440a249d049092616f23e2c7c50fc52b1e2ea9061079a422423b8521207e212c4208757056a0adc15e8135158e2b2e36986b4958f11dc29185270a422cb4211841b15962b1c6b1867b16792cb623b85230a4e14845988b2d1eaa357c33d841d167b1c2435d870b04c2199631786b50cca1b643f34b3988ee0f1c1bc90f490d7175484484770a461484239848f0c2e40fc425904310821d5c1ab90f921d61ad43698cc303c243640e682eb056a0af409a903f1096410c42087570dde2cf46618d631672078443582610d7543ae1f583f507de0db465b5053898e130c24e883d0baa4184420884721d63ccc8298e70a1d741c4834903f208643ac881c247039a440612590ff83b605fa875c617098e130c24e883d0baa41844208757108e43ac73a835721f239fc36990ff0d230fac1f78e7306da0da4247838b0d2143ae15a86170986127441e903f10961754844906110821d5c423905321d63d5436990f521ff42e4237869504821ada87ac3f5197143ae33d90cf0a421c243858cb921b307841fa8632a19f0f3c23a83eb07de123c1b68f40a0a7185c25c8357004a43e405e838708320e2c1e883cd08de0fd46618a3b8da61a4634886270bcd259e20c83cc92874224239493388460ddc82983cc924b013c4a1437386e624861e6838b12070fac1b4488fa1c60f3a3b6c2450eda0302441c3a10036011a440c3f5079921e632f86610c6121ae0e581f90fbe078c38d863290030f34400836490cb14c416183d10492217e3e8880a90b3148449948558a6211da426c42306f120ee333882f871220d23ffc45512411d9e0b5876689f30bbc27c47938e8e1e4a3aac35b1475048e09187548fd3015c4b347b98a0a24923c5c7451205090e3a3824282d305a43c5471985461ee2370c7470dc11b7e3a386de825f05a4097413182d204c236ec7470db905b63a28718814305b4050409d82da0272335c7490cd503a60b580e881cb05ac07240e782d6039a38dc7450e351c763a2871c8ccf1d2433347bf8fd21efa3edc83b0ffd1e5641d87948fa31f6c3e847878fb61e1a3b9c7db0ee51e1641787848ee320bc3b8481390be204a406c85f10191f1642f87c4905321e4414482390f2208a3fdc8790ff520b6447882c8f0721643c1484b90d62152423c883109920f64408864906f220442545d5908e17522dec83d0b7920d641b85bc906720d42de4831906616f23f2c8310b790cf63f2833c8fc71f8c19e409f82da027a0a5c167029509462ce8250923f05d448f491582ea2452483c2fb120d09be3a4826e82570094095424f86aa093a04bc515012d04260b781088617118418540a982ea02a2052c1750149028e0ba80a286d30d541b440a782ea029a1f2c35907c9058e0b7816282bf05bc0af436d86aa0db2244c35b0911121e1ad8486890b0d6c24250b98c1a0f3a1c3c357070d0e161ab838489170d6c245448d86b612321f0c35907c10fa61ac83e881ef05cc07b40f182e603c2079c17301e50f8e1ac83e287cf0d641f3415d82de05720b0c16f02c116e61aa85b889f70c1427d50b180b243621c1c3570cbe0e0c330838b0bcd1e9643c87a4a15f09243e681cc9073198420c865e8fcf0cf42de88390fcd423629883d0a0970e2c1ba47dd8fba0cf2824c33d0fd21f9a820c249039e1f3687a87cca07b0534044503b889240e601080bc826b02ac0a68134893f0f3c23b847507e60fbc25e849e9f4b182430586031f4924d6027893494ef0fbc83648998cfa17723e0c8990f8129d629083d0913f014444f4a51898a412a519c53120ad28b682983d09457008c07046cb81ae1b2c06c4a2980a2024203cc09300f1289623790a90d2d288e82387c893ef092c0bc49dd827201ea4ebc521056a42024d0c3590bb91d8e4178762932f41441b2497589960de24b9c53308ed25c64fb807111cd25be00d800c92d7006400649698da61ae24b3c55507d125961bc89638d721fd4436c85910d9221e42c888692bb067c85f495ba07a42e24aac379208e1eba4a8c52108ed253e304853507a1253637c8885a0822212422c5331089251600e8944929707d483c49498fee0de24a3c6f9219211da4a2c0ab029a03824a1c0ab209d250612d906a927f130c422c84508ed1fc644187f0927b1e640c4493b84ce41aa49cc4cb04d6294249ac01d029a0242499c41907a124c6858818a909321242ea492f8c1a126a478c1fd2075237e1f5849a919f237c4788075119d24b6038807313d924ae29a860920b924a62ea904906e9249e53b8a330c5229d2477c9e911dd24960b4829b01d1248601d822900c21ec234dc69b0bb9247e11b80a6923b169427643bfa06e07221dec3bd0b9a0efa128c45904a1246e230857f0ba519a63a48668922b11a405346a58d4a242e2c3872e92130ab435086e8826f05c409b490783a21f4a482c23703e5240e17b871c91fb16fc2e1841291f7143c2d188f788b6174a451c01d010d11360b3844d00ea))) (q (q (ReplayFast.packedGroup 6 0x42e4331c4750a4f0fac247836c893f076c849869487030e0481f90430baa422483088410eae211c82386172272127c42a910f03ea086c10e81cb039e078415a86630d6a1d1c36986d90db61fac29389f71e12208c6ab838f07de24ca4fbc1db226205fc12b8aaf06a5149e59885271aad1fae35a86d3221e087410d913913ee1fac41183ef1c5a3fd46a048239fee21346c447eb83b6185c87c8009001644c40bf82570fd60f3c290812502e2208a4fbc1db078a2daa331d03f208621043ab910f03ea073c0e5821d0baa418442385e90e8e1b4c36c86db0cc5149e59181df03ba076c0bd819f1dee1a5415e83cf079a0cf42938523083a1d6a331c69103be07840ee866313ee0fbc1e783cd0a4e148c6748abd18ca0af468e49f78d2233e2331c69103be07840ee81db02f6067c34a83cf079a149c2918419070a0e2c2f58ce9157a198c15e87e68d2b0fac3158369071617aa24fc61720e241a424e883d207e212c82185d520c2060c2619055093e3b6c8549107079e0f34298846f08323c2477e83651aba1b4c1ca81db0d2a27dc5f550a98986185c8389069093a20f481f884b208617548308841108e3f6c3698a3b079e0f3423784190d2a44046ae4a3b87d60db41b4848f071628ea7edcf09165a3f6a76dd1390c2e2cc489890a907de0f3c298846f163a0d9476d839517d542a677e8b2d1f89127e82a84bf098e12f426184b90c2e127441e903f1096410c2ea908920c2060c24f906d220e0f3c1e6846f083235740ed91170da642a434a51179fee0d941ca817b035230b2883c3ef1c2941b62618617093a20f481f884b208617548308841108e41b41e783cd08de10646ae81db03c205fc682824b220b1b4c34a506d87d60fd41b68369091e0e2c51d8d04893f44e430b90f9001644c424f83cf0a42208c0b9816f01b22c1a411d13b0e49127e30b913116621a1c89c83f307de0fb45ae8b5f16b644ec41987251046148424f50558972127441e85d520c221044238691070e02f41c5841907a20f3423783f514763202810c9430ba93fd6211905507993b6e38f81a904ae06640cd832106a5368e1b4836d0716123c512c377072f42642394381944a0e5c1c091051082175482387572112443c42a821d220e3c1a1c0c397144a0f141c088410baa40fc3ab90892086443c0fa81cb03b62dac0bd81a91f9600446084b6b96d636462478472872f28941cb8edb1e0e340681f9071208641a45964397944a0e041cb4b6f85460a121cbc397144a0f1442085d5222e411c3ab90612112076c8878473043a123c5b58b6f079a0fbc1bc8ff496df2dbc24c91411fe92dbe81084231b452dae1aa836d06d605ec23081a90782171c2094381898612f425f8ebb16de2dac1c0913f0baa40fc1aa906d20c2410c42589251a02148c1e68d9103c210740e58631106a07e41c48668872f289430b8b31072e450c76dc4c31db6373a8a1cff51e0e0fbc298905c872f185c5988a2507020e5a8a0c4231b0944ee16791408e4b19ec30b87090e7a1c941a9513184aa069c0be43978c2e43e40058009227221042ea903f222e1d5c844904303b6443c23b817b02fe07d410d8521034e095c0e78353056a05bc0934381898612f425f8b6f16d63fd489f85d5030641841e683cf0a4611bc1b2844f002220d41c08396944b44ec5124d1d883a1f9a512d117097202f420c86912262076c0f08d1d0baa1274830883d079a0f443168a24a2830b541a9513f87ea340289ec6fb0bb944ee0f08c7c90eb21d40f1871aa273082c89bc1a5033144d61228695107a1f1a4fbc1a913ed44ce1918162a26312e405e8419226241841e683f518f944c63da81cb03ea06640d4912d979a003c63e5127a256448e1c58376a23f092c355496787220dda2f4c6b904b6066c0cf85ed0bd20e2c31589670709446601380bca22f210481f87572086072c0fa910f8d76442612d819ca20f0de42118d549d77130c2638ebaa20b130c7eb50f590aa0f44875c4b9083202f2867c531070a0e1c20c84b907a2438c42a50538a6221547aad0e321713cee10e81989073072c1e6863103ea20e276dc53110aa0b0c40c90812086096c0e781f50339358e1c584190709357e33d87230e1135760e5863103ea2ce6330865e96630d5487c46658cca379a596c2c322052c0e369886b90821d5c35c46918c2e0d5c87c46659bca199434885d5211221ac42a8ed295ff0bec0f94ac7893211ca435c49d107a175484490611082211c26184c7158e42e42988e5d10d63b5a563c4c3158e3b5c29890ce958f131c30b835710d62c0c57f46918cca1754844869110aa3702348c617093a20f481f90430baa41843c28841108e130c25e84c7097e2b1c1ab886b21f2397473f85310da61a441e74ac79dae2cc429882c3079e0f4408381cf07e6113618b844c90d712e430b8357004a43e41c380bd071610641e883cd0a6211bc51d8eda8ccb21ac8298665158e3ccc2ea90891082411c239848f06ee0d841c5912b1e612c0e3698690958f414c43586650c2e21043ab8ac695ff43e479d466590821d5c56585d520c22104823908908ee11cc2478757165a2ce41e685230a4e185c6ae841b0cca2cf473f4665a0e241a481f90430cf6440c2ea908908ee148481f884b10821d5c15a82b7057a1aec384826b04c21c2c5818aff0cc9) (ReplayFast.packedGroup 6 0x12fc1f983ed0eb5208e1aa8d371046249420c83cd07d60db42478473098e36c227ec0c909fa40fc8218805109645dc63d4e9f90821d5c42385d50fee443c0cc819f03523a7c784cb6b18360e4c1ba4e9f88320dc432f8ca98cc217aa61dd009002230ea646cd8300222ec25afc139018528ee21183cc89fb13f431183810cca07f40fa903f0baa410c402884b0fee42248bb8a3b191a2d7c42a8ca506ee32a41c78ca296bf40fc40284c3097a12fc6528531079e0f445adc3f307de0fb45ad8b5f1e11323681f9043100a212c8bb85d50ee21fdc0278c8d20a60ddc1bc8ebb0832024449a8139104e3a7c1c78e96a0a740fc8218805109645dc646804f1e0e2dac20c8091126a04e42ea87711d76209c74c4f079d763f12646c0f9207e201426184c710b22dac20c89351919216626384c310b245e47e24b538a62417a51dc8410eae17543fb84fd0c460e0433281fd16a634dc1bb8a3b071e35c475dc2691d5128ee51d86ba96a707f42618d3689fb188c1c084fd0cc92d3e829885507d6205c1b49047224528ee1348d7690470d540278925012204e44138c8d0986208c1bb4827898e452229bc4c306ed13f61aa861703ea188c1e284fd0a6e106432f91a306d60da42c28463082514de2ea86d9211240fc40283cd07d60db4247853708e6185c1aa90f9098642a478345378c2e0d5487c892508e641b475d44fd83ea188c1e284fd06d20fac8ce44fd8c2e468c32f845b2295032606484fd1206185c0fa903f20e2410c402884b20d2209c0fe85370d62360c7e4905522f63bfa413d03f1096201482183830a6e3d0a27ec4fd0191151622e838489fb07d41c18903030607f41c183570c2e17744818183230640fc2ea88412086201442590890eae45dc27e853787de2dac41c841903b6197c1c285f302f513f635884fd017a0e1425c850f0e761c0c42a84f10d7609a45a78d710a8a3bb227ec44918b1060e348903f0baa410c402884b030642248bb8cb707de463a1c1c1ab033103268cd81f50c461ac430b86911082211c3ab84cd030207f427e80c922c636746cf8b6b0da610641c184b90d6913f624e883d1082211c311919f07d60da48d1865f0892367451d8d9e899b1a4442087570baa060c81f884b0c2e13348bf83ef16d610641c280bd0cbe0e2c25c866106ca1ad4887862f0d123d9a266c69120e241a424e883d10821d5c423903f100a410c30b836f0c461bbc358919f07d60fcc1f683692346197c20c873d07a246940cc819d221e069c12d8591050a1adc059874709fa13344138825105a1f9429b8b2d16a546967b38a3b1ec545fe7a1900922fe40328d0c2a9037d466e31183810cca07f40fa919b0c461ac434891a1019246941f78b6b207e175420c880503060e1485c838b0a620d9424c8d568193185c2248385017a197c287875108ce1cec1e1823d047e13c402280c9011d46966a890f58a6240fc2ea8805211243d28d0c6910c2e467c31183eb06d2468c32f84490baa210424e86d9108e20f48d051a38ea208f411c817aa343355451d8d56a33707f40fa86b1233646841f78b6b0baa10640c1838507160d9424c869120aa35028d0c1f50d6241542ea903f20c2410c425917718b141562248935070a415405e519b83fa07d430b919b233f188c81f9043100a212c1e688390832076c1c2865f02f608f43a8519d8c2e07f481f9043100a212c8bb883918ae070c83d519b87ea0fac1b6848f0baa210424e9089108e20f423984b9017a11243488c81147631828ccc1bb232f09540be519588ca247a8c9c6d923231ed43e78b2ca31f330c65b849906ca11cc8c6c38b09720e1a8a3d1471015462e25c86baa2ff1b4c8bf51898d060d6c86a51878d06122c24484d10a91450621a9140a30b0a9c3745183886a0e8c1c25181815a36da4fbc3eb13ed18ae05e838708320e2c1e6862b0bcd24862118920a2ff067412d86b6a2fb0734893c7cd048d0a2e24284b9224d0a1e1458341050d24864908374a2f70b0c8395179856a41ea8bbc61703c20fd441c517584d641aa841c26b210545ce253912aa2e306840c4516f89460db28b6c2b10dd145ae1f5836c8a9314f42a485d292070e7c1c2903f0832240a8b4c39f06d1459e429849ca2cb40fc481c8051205458e7a181fd1b054586253836ca2bf1a0c24650518932358e2398819102a201482883cd1ac60d927aacf5508ed457630b90f89293108c4a4515b836209dc0cd5159849609122f4c0270da617a28abc3d122ab438c23a515386860d3410581ad050a065a8a8c617166106ce01381b307560e141c3804b088a144c278514f8ec61ed28a6c3b52255452e39d844aa29309c406151478ea6072a8a2c3a12255450e14f87e6a2830e6c1c2513f873e0e122a2c4d9026a15142e9490392060f3288bc45906d1441e138818aa2031e5419e50558a1e1cec2784ea9908235fe3ab86ba9287250c437426d83fa062a131c26d04c61f9a42ccefd1afe3aa409a885912693c26216881310693b6e1cf83869b23140c891912b091e40826aec50306ed34765b583791e812dae1f7849a964744ac1b4850d0b0a174a2c7c709024a05c42c785d2957b0e2c557c48f2255179635c85e5031127de29083ce88e307f40e543c787d60f1c1b6848f08e124ce1c9837690470e2c3f5cd9106d51b6684490610a62)) (q (ReplayFast.packedGroup 6 0x2bc2ab811e81931814064497992f2279407f89e2a38b01c403790a8a387131c81050918a5e0f2a0a3c3ef028d0f2e81f880520e2206c84883caa3830f44848c419212202f23dbc4b90f6e02f2316d0c72086073431686f6945f0b240e749df899609c409948d993be28bc03888d8a37f1d4c0e6517f8cfe45fa81ec04f20793c1e30f8f06a37b0b144ad51bb89d60a0a8dcca7101f62752442c70d110a1bda8dbc2c5208146d61629044a367138c24651b183c242a28d7c05103a946b62988474a3571d2c41951a9804e066a8a7d14f00f5469e50189f3017224328d2c05903ad468e02c81d8a33f181424d47178e2e1f9a8cec4231251466e2f588471081463e0cf817ca31b009c1c3517f86ae43528bcc26b10d545de33f84f0a2cf00640d4804aa2b30d5c4ec514b802a04428a4d1670c65451e41e849ca2470b140e7436586b61a042ee410f803e043a0a3c14706c942a630690a8a21f42cc4285109898e25a2855c68306b64432227c19f089d42a68a383cca12719f4836c60f0bb9417e1cb8378a0ab221c3d949a18c262682829c01b070d414630a85dca01b03340af5009804204427f9c2c520d53f6e8c685ec9ecf14bc23b4f09a0de0912783c05505ae076277ec25902f93aee1ea800c9d3f10641e54d9f9082211c2f64d1d835234726c8c61121f1347600c81989a330b148574d158c260f92153c2a70dd532362be8560987f014c0064c3b860a07ca614c02703392d6e19381609657010c15780f69653145428690d2963f0e748954b1b81220224547c233015125760fa91088bd30f0c2e184f0838707d40e185e89283288c122490383560e0c42cc19b02fa0a843f5c32105091c960bd817d03b6092c8be46d98b820f0235acb0d06a51a5628980f68ccb131c23944bf83fa12fa315c1e120cd17a64a0819c8b1f40fc82181cd03b641c483490aa8a47155c057915e899b076c849449382f210861a4834d04b103268c480c8883709ac124411186b60442189c6172145098617c82588307057c048410d85fe08bc1a9410b835205ea064c7eb0306032431181c1021a042c13082b78db20e0a130cf43207e410c0e581db02f606f4189410b821a185c0c180c9021640fc82181cb1bc606a41308c3b056e2dac0088c291d3e108c10e8c8c856f175461d87f71fe63a7c7848423043a360a130c8410eae211c81f88050d2230ec20d900d002230fa085c0c9021504360c180c9021a40fc82181cb03b605ec0d58de2821b060c064810d03c20adc67f85d50fee40fc4028921093a20f44208757108e076c0bd86230f9a067c0f08617166210840d48d150d2a0f3420c865f043a367c1308bb08843076c0bd819f1ec63d9c8d286d3079a1ad41b885ec856f40fc24e883d10821d5c423880503b605ec0f08691099a08c415b8d151a32106e2f486d3097218aa15bd1a50cc90436064810c84c31b4c1c985ec83771b4c2f64183819212fc0c180c9056e07ec261836f207e175483890430fee422483481cb039e076c0ee81df02f606ac0de81bb036e3474210841b056a130c42a817f0496163c13082bd97de0044798426188e60af4122826108ee148c2838b2b1652124c7a4458f8c2e19ec87c8009001611dc29087250e7617442e7858f162d20e624c8696904709a412246938da61a4a0c1c1830fd7032425f47cda34608f41b487c388c619da332d043100a072c1e681db083205fc1c282a9074206fa25fc95d0217042c0bd41838c46070415b8183097e199436cc1ab02fa05ec17f87d28ccb377c34884fd0cca2dac20c80bd070a12e41d5801120a22fea332d03f208620144259177196d12fe30b8b310cca06ac25f819a83070e0c33281831bbd19964818dde8a0f12646f444fd87ea0fbc65b44bf82fa05ec15082ff04b10e060be817b0496076c12287cd03950ade31183810cc9032627e80c9056d12f628c80f2856f07d415b444f849605f21f9c26922f60b0c3e490af206a076c8498188856f0adc81f9043100a212c8bb8ce307db41c48348841206a0f1e1348373831207de0cf81f6862700445fa42b7870640fc8218805109645dc65e4293a07e175440287f71241098e0de817c83f7130c6c841f7a2b205f2064c1f509fa0e0c30b80c9207e17544209043100a212c3fb90890eae07ec15b84c310aa213414981f70a6e35fc1bc8ebb0716113c138841908421ad436887470a0e17f40de83131dda0fbc1c890b910722a3c29181df04c50c4e189893517b60e4474b43139ae20e445d542938baa422426188551b8217543fb84c3109a40fc8218805109621043ab90890c2e177c0fa837908321aec35a8313052634bc49a837307de20e40ee84730402124424c87c30e961b821b9cf3104d639ca15bc0c909fa07ec81f9043100a212c8bb85d5211207d415b8373078e0fb4652853110aa0f3c25e84bf16b50fb65b583d10a623bf21e3c5d50ee234dc02783c7083224d40488139104e36c21e3d03f100a2dac78380f910b10dce1c18dde856f07d41c181fd1bbd07ee2ea90890fee40fc42588052086185c0fa835503f6130c1b98419078e197c41c81db02f617cc3f541fb8baa1b6430b8b31207e410c402884b22ee41c483488410eae42243b887f703ea0e0c6ef81fb03fa07dc4118b1f16363bbc7ed826920d609140e182b7049a1aec41c833d097a) (q (ReplayFast.packedGroup 6 0x5d40b78b4b01f623543d58451143a194450c4b4b82ea05c446387ab08a22744389c65113951c3e16485cb06961bbc398816f02e24b1445489d50e1e1c4c5c18b4b258f186c43452c581f615ec510491982de05c40b9891901f624028d5c747053e142c8d586dea58705d40b7816502e205cc50288eb14e226fc4af8a6f0e8a15ec14f850b0dbe21ec43e83890f5629b43288a650b3211443ad52c18ba20d442f88676a57f027c3ac87e2a20302d414891010295435e86b8a0a9abf15fc6af524ba55a492a0b3c16b02ce131405f52bd871e357295dc2ab2573146407b52b7a2ba1d0a06ac0d5256b169c0af44158c421052959c2ad0d461bb211bc23701514ac625484ab0ba54abe20283e6a53f186c94f52ad870e116c05e52ab92e614cc88a52a987ce11641f452a78c2219ec3908708a54b15fc20952a383c20fd483150538742414a950c5ad0e85084e2bf912b08c248d2102c213040a0d4a1efc615244d0f761ee83d307be23da94fc21703b1479e22c868323a61a0c8af91e709154a76250912aa53718641f450c988ea432437b5299933a16741f352978cf6276294ac02101114a4e1cf85faa3770d3c0b7834502e6009406b91bb01b14a46108865e942f035c06d802509d9244e0b78173122602e450b528f803a0222589c4c3098a2c4a946c16f02e6008c055827f01ad4a2e262826721014a260ba816f004210f4044489b82de05cc056889aa50f1b8c35451498e1a4522831d0b90c1a418a942c7770f754a0e17b871aa50305d40b9819f00720134541527f8832022293ec395071e2a6293dc2a5033549e615482a10335023e2eb82ff06061922046c08d0002023a09ac04f029a04d40558583823a160c09b52778756006c1c252758bf20ab434c8258a4e701140258469123d22f646980b5117949c6150817ca4df012c022850f08d2174a3d5c22d08ae19a22edc5db0d4e1aac18182a906a513de14f850b01ce1eac04f44f389ee1704279526d854608c40c681bea4d716b40b15269802e0382933c53308e9499628a850d070d498e0f881ef06a51a9618186a4a4c3014c21e83e486d70d5c1bd923306d216141b5525f817a197c30b91e28a8b1d442a28676a4bb009c90b80bd0a1e0f0a79dc01f1e75496e30c844307c94966011827b0339495e2628472a4ab00640d4810b1a3a44e40be821b249e0432929c1a900320e0c0be810b24a3066c19082a10219493e00c924d055605f2926c045122a459a925c3c3070d49262c08730a1a31184868841683a307a40e8524783ae07640f581e9041a0d4a922c1ab055a05f20e8c1eb035607440cb831902fa0a841a9445d88ba19540ea81e903da19da921c1ed0c8d49063108329063e468a91fc51b0a2e0daa91ec62106420c648d1522180b2188490e817f02f6075c17c9220a47716a491cc3250e8548de02c862111ee105291ac59b0ba6143c286836aa46723ec2d1836b0a1a174a47bc36d07ce0da428a859d0afa23da918c621082a42c4917c385017a47fe2cd91fea45b1194054522b8b4e2d6a8abc52f22ad48a62978474a44f0004404c1d703aa05ec0bf921d05f22022912c1bd003605ec02491830892247a911c61b03a9488631091a503aa202618d8808a43f163409b521d82fe0aa40bd521b837205ea433c47510ce441290cc1b902f9485e0138384a42b06a49085213803e08740ce4fd79fae0e447e5521182f60bfc0be520f89d60372906c1ab02f5105602c83e4882310542e48410835f00640d78194909f1b4c42785eca41714bc8fe51f781b22cae28e8b2a913f0144107801f0c3647dc44f5209860e0d4a903c55322bd48160ec82fb03a9480e10881d4a403186c0eb51ff8a1e246a8fec3d123f7438c23b51f5804e06648fa81d8a3f3100c1ce85d2a3ef06648fac1d506320a8c84e51f3864603548f8c5a702c5042630d82110b5a47c418e810902c60754011819d033209dc84e51f18c3608442d691ed03b20c8c02a8160a34b18848d2509d846a0bec1a9496d951a245e0ba8173003206a402248f382ea05bc107808691c7131484e48d985b60472144c17511e605bc469807511c6245c05a897101660d3c1a28289031a00cc46c491782ea05bc0b9896d117a01c448b51ef8c8a191c181858b0e5d213e3fb884ea3db08440ec8001033947ae2d3815ca3d3030c1bc87730ff1479e28685a30ba53fce3058ff2a35f154c1f3411b863a168408d815e814b02a40528233235d1afe8c286bf2219144628886eaa23702b4272868109114336158911a825f15ec0f190cd02b61c7409782c903c90a6614c868b0db9478e2d291e2a3cb023c04585a701aa0c8c027815ea3c70c9436687429a2b181c0e5499d880a345246dc3070c821cc2461c51f056603da035c8c300c601ac46d48c3933a0194461510f834217b48878188a3c3143c28e80dca3bf147c079464f8c9e17728eec73123b7185c87c8732a3b3009427580bc81bf1a7418185dd0c2e1cc206dc0db0006037a8ebc5530d060f9c003848aa3ab19b432f51d38afe161424551d18ebe444403d90eb01850b8616282c91b890b7e16f833f05c1473e1808258a39b148485851cba372288286bc0fd138913361ac90d6839313340e451bfa37e215a433d08910cd23fe4c580b511fd472634189d8a38f19fc4ec49e59392285407d8a6293c7) (ReplayFast.packedGroup 6 0x18944e090d708ae00b427b40b982de02e4502814514da103418b85978ca628da206c171017226fc0b78a0511620514536852523720bdc2bd817312be1034537850b053e165c36146e194ca195451b46c382ea23ac0b78a0502ca194c3288a3714ca08942cc84510fcd1a7e43a86e0828b05cc05c895f081a29bc2cb8171137e05d4475816f140a05941a585cb027e46e43988733116205b209fc22d0a160a7c17b869f028a04fc19e877b01c91a7e17b857b08ae08b4285829f0fce04f43b3440d8b2e02e4458817312be103414888288b2f02e4458816f140a026c0b8834b0b961d1454091db2371103605c882b0d8610340b9895f02e226fc0ba88eb02de281404d85cf069e059419e87df0f761dec0f187a50b2e289c01c87b914d21a7c37685df0345165e05c882b0d8610340ba88eb01364b042cb845714d920ae458816f140a0c54414c62514891b0e0b880b9137e05bc502834b0b960bbc17b8a430d8646e22cbc17312be05c44df817511d605bc50285cf02ca0cf43ef877b03c6209452f90cd0d3e29a42ba85050b2e1f9a412c77b0a121b7a34fc6870d3e46e42bd871a881b05d4475822b045a289c9608a6c817305bc48c80b901f622b420684ff0a16286c50f87dd8b9e17141a783450d821e9e95b86e8899f05bc456830d0c4a27e2206c16f017203ec0ba88d5115a0ba448c8165099e278401c822b05361f7450e8749081a0c344fc8625143e178c14d822b007203a43bc87a70539103614d840c8fbb05d40b788d502ca19443298a19011a27b4228892d061e29ec95f44cf82de02e407d88ad1232133c148829f13f2189450f46c38d421cca312c5cf0b8a0d1436192b72309133e05c80fb02de22b404d84cf061e0c3415f89ed13f206343298a1d0a4a288432e8625069e0d1414146258e6a2e1c5a686250c4e42c482e8b788a4b0d2c2e591dc899f02e407d817502de23542678225045a2e0a267c165017203ec29282e90f761ddc48c84cf01d11c5601680e88e2317441a885f30ced1b7e01d80e88a4b05bc3a48747143a4b0450f44cf817205bc07d891902ea00b446a440d807208ac94280e88173172c1a581710172275439887330dfa05c445490f884e700ac1e0416d8b8a0d1437e8869256d02e60b78171131a0c440ba88c712320bac05c89d302da177c267850b053e1d140b8834f02ca0d2c824887f0dc21a1c3458259135905b614f850b04e61d140b88175118e05942e883510cee2744116845720920cf43bd90cb112e05c41a885d10cee2744385809b02de172c2f089c70a4a05b438e86d30d1215dc5c289cd13ca19fc1b3840d0e1114960b883510ba219dc4e885e1138e05d446384570a160a7c3a2816f131a059431389e50a4a16f42cbc13f01c914960b885d10b9615cc42189cc84e717141a287430e8a05c40ba88c702ca1ac413985df0dbe21fc82484cf844a08b44d4865313a109ce358809b170e1d140b88175118e05942e883510cee2e044e8822d0bc618a48248999133e21fc14c8177135902e638585cf0b8a0d3c1a280b90e861ba430b867b0e1102e60b78171131a246404d81730d861b044d980db016a1cd458a409b8b8a05bc0b8834502e61bbc3a182730d7a1b0c36080db0136133c1648919017203ec45489cf136602ec29240b982de05cc06d88ad13f2286c05c8525a1b62c12267c16f02e6036c2e5834b0dde1cc40ba816502e217441a88a0511d629c44df895f14d629143a2857b05ee02ec27f859705220c54587870d16221b8c33b8a6d045a115c3f3409b8dde17141a287430d62172c1a5873102de05940b985250a6614b415d833316961d1404d80fd10f6469c50184ff106620a4267409b8e8a05bc0b980db02ea05940b88981118226bc4de80b505220c5427f84cf161e20ac412871502921f743f2809b01cd0aee0b781710e2109ce2e5834b0dde1cc40b7817104e60aec388c10101fe1bc44c942bb8dde17141a287430d6205d40b890d705761c4443d80fd1182115c22889c110fb19444dc47118666142c14f85cb06961bbc3988b4b0e8a14b4292817502ca05c42e8835123561d6c2ef887d0cee1b7438887e711f203f4460822d138123e60ba816f119608b450342bb8b960d2c377873116960ccc2e283450e861ac447c82baa1af05bc0b88a0901fa270a5a5c16f02e2435a47cc17502e221ec07e83171182269422b8653138121ee0ba816f11961c3e22b8451140e19444ff433382de05c40b988f901fa243215dc331065e0ccc296852502de05940b885d106a2142c8d5875b0bbe21f443086770dba1c343338a0701fa2702139c6ef0b8a0d143a186b10b960d2c398817502de05942e8835102e609cc33b89a3057628144758a7112be29bc536874505ee0a7c285822d08ae1c3c0a49049027a039215dc17502de059415d82c1123203ec50f8a2111aa21ec50e49a382ea05940b88173137e27544e988c71202274415d82c110f71d1414f850b045a115c824870f90fe218c36e870d0ccd09ce37785c5068a1d0c35885cb06961cc40b781710bbe4b0c16382bb05821c3c13987a193a603ec50f427392321ac40ba816502e21d1c14f850b0dbe21cc43d887f0f420e248248b4b23564b2407d85990b2e04fc46389cb139e09cc112865d0d9a268a964c17502de23543d582251707287432989ec9697))))) (q (q (q (ReplayFast.packedGroup 6 0x18411486870b9e172c3448a69096e0d74890429d8d0e05d447585cf069e0a743888335045608b45138a6d01ea1c3c345817714850cd614e871102ea23ac0b78a0501360bcc536863f14c6114c03183350eb2027403780710dc10cd60ba88eb01360a7438882f314da18fc531806302e6257c3c787e085e71d14094817511d605cc4af816f140a22c40a2809b0c46173c1a78165027e1c3c376882b0bbe09bc431904905df0a4431286fc853b04a40ba88eb013618f43208a6d14c6018c2bc829d0f1e04c214ec17511d6115c116809b0c460a72094c14501360cd419b82f302520bbc17b8a31148629c431e8a6d0f4e05d4475845702e6257c04d86230b9e02843d887690a0a142c4308a690e1e19ac2ef92b28f4f05d44758173005a257a3b7c22d08ae1dba3d2c17102ea231c4df8145013608a4116899f0c7a1c6a3d0c457105e09ba3bec73301364a9c0b8874b914e1c5a399c09b254e05140b7817101fe040445287168e3705bc0b889d101f6287238bc5c5068a1d0c38ac60f10d11c3e0a2870f14dd1c460a2816f02e2472a387c16f02e21e8237ec14502de05c452289f301fa26ba34bc49d107a1a5a36bc4c31b451b56308913c8cd3184433685dd0cb31bec32145b18c2a08442d8462980a24a7a2f1c6150b6307b40e945258d02138424644ff88864a6a206c22d0ccd0a761c48666853308b422b883a82db142c8a1409b813605160b7817102422b8a0a0d1fb079d037e297905c8173180c8a4409b81be05c405c8141020205d40b780ff117e05144c784570e9222940b2834b0b9605b404d87ab10c21d6c2b685691326262439887330dfa1a6a04dc0b90282040407f816d01be05c40ba816f117e05144c784570e92026c2e7834f02ca0d2c2e585df053a1ac439a8731170e264c2b682eb0c5220c4419897903c61d2c38d86870dda26442f1829912ee05dc4be429d8bbe05c40b788a502e623d42e785c5069e0d2c2e583450e861bac30b8991053e0a7427f856d0ad2264c206898889ff05b40b8817502de22fc22b874902e623d40b288330eee03a214ec17102ea05bc45f8173005a23d20b6c17102de22940b988f509fe142c4c587dd1321037e0b880b9028203fc080816f114a0d2c2e5816d05d60b944c9897d01be1cca0b6c1410172040407f816f02e2164c4c3865d12f60c3c0b988f5114a16444c587dd13220a7c2d88175117e05144c78457045a1d242e781650ba2432c19e85df0bc21dec4c1837b078200ac07441458172050407f810102de05c40b68593028905b605c8141020203fc334816d02de05c445285d106a219dc292899305d615b43a285df02ea22fc0b988f50136173c1a781650eb620cc44a87a90ff61c6c343829d130600ec1cc835d0cb2264496086e9009a1cd455246598d0e05bc0b885cf0b961a2425b8988853b05bc0b885d106a219dc2ef8175117e05cc47a86590e2226444bb803904560a72334c16f02e605c447a85090a16260c32c899082db05040b780b9020203fc0b88175117e11440a2c651130d05060ba816f0282232c387816d01720ccc0a290d70a1605bc0b88141130215bc0b286690b7a0a7c0ba88cb005a1a7e0a480e88cd302e40a290d702de050445585c5068a16442958593140627fc3288a070cd2195c350869f0e861b0e36385dc8d3f1cd434f46a182de0dec21d89fb0bc22dd234fc5cf0b8a0d2c2e584ed09ea1a0c0568709081a122a334c14102de02e42c989ff0ca2177c0a0816f140e02e4199814521ae142c14f8171130215bc0ba88cb1156026c29287ab1696216c17b81e30d3e1e2c344868b0c4e18a450089ef13fa19a44bc414582da05bc0a088ab01721a8436a81450b221b0a0b6c16f028222ac04d834b0b961d145408a0b02da1cca36ac16f028222ac05c833309fe1b0e3ee8a028cb317441a886588d4305bc0ba88cb0ba20d4422b8455140e27ec32cc5ef0ced051605c816f02e205044c0856f02ea232c19981650ba20d443ad85bd112a1ea40a48145140e19dc96085ef13b627ec14d86de828b02e40b78171028226042b7817511960ccc04d85cf069e0d2c2e885cb0cc208b40a286870e661bb45a585df0f16189c31489fd12f21964500866913de0a5c36f884313f519a62e885cb082e05dc1b385fa8cb305bc0ba88cb0d1e27bc0bb89db00720a6c0d1414582de05d4465817113020d2c2e5928314161ccc35089ef052e1c520a0c14102ea05c405c80fd1182229c2ca809b0b9e0d3c0b78165028a270432986510c9a14944d289b9011a19a45a5822500de114456c8adf0e8a1cd48ae8add0dd22b6c86b86d50dae1c5a0a2c171017203f445383330136173c2e2834f02de0d140b981450cb2435c31287dd135e036c05a8b150e6a1e9a32cc17502e203f446089a500de115c11687490b2a0ccc0b2850b0cb216f42b8802d013d19660b8834b0b9615b44e287310dfa19a20a2c141017205d40b880fd1182115c3a488a70b2a0ccc0b286590cba26e40388669028a435c31287dd135e26f405a84ff0ef9051628581448cd305c4453834b0b9615b42b489c51376103634d8732828b05d40b888c108ae08b43a485cf02ca17443ad87e50b7a218440885710cd210b404f85df0bc20dbc01583c1136905060ba8171017203f446088a706660cc40a0813d062e0c544d289af0ca6) (ReplayFast.packedGroup 6 0x270209fc34f0b9e02543be86ed0bbe051404d816f02e204044bb813f0cda263a09fc16f02e605c40a28095020223d40ba88bf007208ac14d809b0c4604a613782f510c502760a2809501ca0d3c2e7877d0dda177c04d8623013a433409f817502e20ccc46089c1025226d209fc34f0b9e02543be86ed0bbe051404d862302ea05bc0b88173020222fc47a898f130604a6116845704de142401d88610ed21f6c0508013073103960b7817121ae04044c8409d812a173c1a78171013a270c3be80f4813b02540a285cf069e05bc0b8810113221ccc07a4095828a026c2e7834f02ea05c404e88a9137e231c072822b045a266438d80950e1e03d42f887150dd5025604e80e5028a05c44df8175118e08b438d80950456266411289a9067205bc4c6817312020d14285812901ce02cc05a8719136504a604e80e50f4a1c440b88175118e08a44cf809b028a26fc116871b0c7e27242bb8453066e0cec0b7898d0c4605943ba877703c620cc38e8599027e272a04cc13b02861dfc073409582e205d4463822b133208944d4817312020d3c1a8802b0076026404a89c70be606fc10e8aa681cb05bc0b8809d131a05d446380e500de01c44d4865d139503960948171013a22a404d834b0b960394377812f8e2e1cba072c171013a05cc4808175118e00b409480e502e202744df816f131a0c440ba88c70136173c1a78165013e1da40a5815b0e1e1ba40978909254e26b454082e50679056e0b88175013a231c072816f131a05cc480834f068a13dc05980b5050a26ca0a5c17102ea027446380e5013e1da40b7898d02e624040a5870f09ee02d405b89b30d9a273a0a5c12902e202744df816f131a0c44454809b02ca04bc0a5833d05ce267c31b813c829705c404e88a901361b54540412f82e605c404e890111520a4431289b2825305c40b7809d131a05d4463812f139604a4037865d135104a604e8171025e272c38881290ae627340b781450aee27942d789bf05d61d14072898d062205cc4808175118e22a40b2910113661894387829f0fc60cf43ac8795013e052c015803b016e271c4e7837b012d04be0b8809d0e2204a42b989cd02de05142bb89e50b5e26fc175874501ca26341888173120205d446388a902ca01c488089b30c4a1c3c14f87e30eb2204c04f802b0076271c1858097078a0dbc215412982e202744df871105d61d14072816f131a0c440b9890102ea231c4548165025e04fc4e580710b3244040b68128827f1bbc2e2834502e2051404e87430d6222a43288657134604f635e85dc825f05c404e89bf05d61d140b7898d062205cc48088a90136188c0b2871d112e4124148829f025304f44d940e582e202744df8175118e051422b84510e261c6a04ec1450136188c0b780e5123203ec097813f02520cbc16084cf0e1e142c04e8711258a1e2c448877701d2051407280fb02de05d446a8919025e04fc094832f0136188c160809d258a1c443c58895104a28444498389061e27b418689f9005600e44f0926d0bbe17cc137871a813b0514072891901f604bc09f8129099e1c3c285816f02e20c3c4f6830d13f20afc0ba88d505d2026c31181650ca61c6c22b815b12f2190450a80630af20fe44308769101e1d6c04e83fb084a197450c43f982ea05bc46a84570819056e22b806103ca1ef40ad876910b60284335802b0072177c93689e0827f05d40b7814501ca03ec46a809b0e921d1438d8a210c7628540318a78825f05d40b7814501ca03ec46a8225045a27b4329871a825305bc0a280e501f622b448c812905220a7c09e89f88253039417481650fc61f7c1c48129025e051407280fb02de05d446a809b0c46199c38d86510ca624b450c412f82ca039417487df02521f8c1c4875902ea05bc0a280fb11aa026c3118171013a0184031897913ca18fc206871a825305d40b7814501ca03ec46a82e90136188c0b8845308ae279438d863b0c7e1c444bc8061025d039604d88b1053a05cc4af81290e1e1d1c0ba88eb02de28144588145013605941a585cb01ca29b409f8a71066b1b5439741e78cfe4432072c0e502ea23ac0f383351462018455f41e782ea23ac11285968253079c072812902ea23ac0b9895f0136188c2e7834f02ca20ac1fc8a7f0dda177c3b78a6d01ea17bc513804d00722a821fcc8b105e7026c14ed2a70e2d079e0b9895f11620a4414f86fd027b189438740e582e6257c458809b0b9e0d2c2e5868703ce29c439780e505220a7c37e86bf0e1d03960ba88eb053a28c4114812902e6257c0b280e50b7616d428588a10e1e1e44415833c81cb026c1a585cb0d0e079c538872f0c2205d4475829d146205cc4af88b1028a173c0b781710ffe297c07285790aea27945348367214612b2072c17511d605cc4af829d14621ffc52f806104521a1c094816f140a05142e7816511420fe43c6879100721ddc51380e5219a04f438787470679079e179870f0d1229a40b9895f053e14140ba88eb053a28c403082290d0e04a404d86230b9e172c25b836703ce297c41287bc85e71a1c0ba88eb053a28c411482f314da1d14094817312be173c1a781650dda20ac07a85ef144e297c14d882506791416343817511d60a74518822905e629b4030817312be173c1a78a630a0a1c3c37680f50bde4a04513450582ea23ac229829d1462)) (q (ReplayFast.packedGroup 6 0x14cc845440da3fe0fa21fec5c10abd0fee30684be87f306a492643df8c0e18b21e6d22524ed0e663028b6a87131834432433b8352493a109c35504250ce648b9254866f0d5491a433586aa48ca199c39b23f10cc68fa8c28865f23dc1f2432d8c0a436218bc7470ecd05ae0b58792861b0a8c938430b880a4a6217ec20d0331029611b80a485eb184c95742f38c364a42177c1ed07bd0bae05691b285cf183c8ea42c1913e484a15fc61d235d0aee02888f28567078468a410982de042214fc61d23ad0a7630d91ec853718341e6429986b61fa20b4c57b02d103fe31080fe8137008c04d40d586460352139c305243d09be28b92b28487009444d422d80a64a22115c32b254108a6195926a83cb245c92941e386aa48fa0b6c2b323bd056e2c588da829718848d141498046456a0a2c35921b9050e29b813f89860e5a09ec52109721232097c1ed02fd04a615780f281ff01641f340f5880a2232077c66d0bf1039e12b817881cb15942df8562813f082c0ce409d89960dda04dc27f033902661178220812b0aac12c407384620c840c6822080cb0ffc1b4845b07c9018638185dc80bf183c361403982de05c404d8623028a025401c80ff0202018402f85af0b66164c4c3806513260bac38e8893071205c40ba816f117e1944206898e80cb05bc0b88145012a00e408080ff0136229436a834b0b9604ba030c16f02e203fc08088a50696172c377812f0575017e0b78171028a018404a803901fe05cc08088f50a1605d445f87470136188c0b28073065a0c3c4bd809900be264c38e88950eb6115c329898e80bf026c0308747028a025401c80ff020205bc0b9817111ea142c039832d0132027c3df82bf066205d445f862302ca017c41a838901ca2614032809d12f1019603281e481cb017c311816f02e2039204cc16f02e222941a585cb0ada15ac2b48993130a262431a86d50d361cba039c16f02e205140308095007203fc0b9810111ea142c0ba88bf0e8e026c311807310c602644bc82e70452027c2db856d0ad6264c4c280e58c76199c4c7409f912e188c0b7816502e216f438e805f132502660b8817502de22fc0b280990b7a114c22b89850c7e263a04cc16f02e2027a039c061028a025401c80ff02de05cc0b8810111ea0a7c0ba88bf0e8e026c0b2809912f201cc04fc56d0ad6264c320898480e705140b8816f012a00e4080816500c21d1c07f8175117e05cc47a829f013225e4285809b0c4601cc4c9809d8c7a0a644c7409985ce08a4824407380c2051404a803901fe05bc0b98171020223d414f850b02ea22fc3a3809b0c460594175871d2092225411682290eb6263c4bc84530c7e261202fc17102ea05bc45f845308ae261431d898e807302540b78145013600e4953805f01fa22ac38b405f82e2026c01c92a70e9500e60308145012a0ccc14f850b0e8e026c0ba816502e201cc2ca80fd118200e44e0822d08ae017c4cd8099013a15b42b58b4b0c8226da04cc171012a051403980fd02ea2304016833280bf02540a2807301fa0ccc072809b028a025404c807301fa05c42b589b70ad226ec0ba88c10072270422b822d00c20ccc14f850b0c46027c09d80e70ef21d6402f80a081cb05c40ba802d1181027e0ba81711182115c11685cf0b96027c3b4886104de178425b8367136902660ba8171012a051403980fd118200e44e08457045a16540308333053e142c3a381650b7a15c40168099013d00e60ba8171012a051403980fd118216540308333053e142c3a3809b0c4605940728039132a03d42de88350eb615c44068895027a266c1148129136e18ec07787e7062e194c4d2413d81ca05c4311863d1696090c0bb89aa825305d40b888c10b9e1744114806501420ff4015803b06ba26d42f983c281eb02540a2807301fa05c40ba80f5118100e604d8145012a03f4072817502e223042ca806106660a7c285874702ca00e407ac45110f903960b8856d0ad62d2c31d89b6807300e4115809d813216f42b8809e80e705bc0ba88cb00e623e4112865313cd01ce04a816f02e226042b78175119601840a28333053e142c3a3809b0c46059404e80730bbe19b43d08a0680e705bc0ba88cb0b9e05942e880e5140e194443d865313fe1f942de89e71022052434f8073085a1b7c015836f078227ea072c62302ca0a6204ec16f028a025419980610136188c2d9852b0b2616444ff8a03013a1944503816f02ea232c14f850b0b9e1744350840d10c2218c412869f04e627ea04ec16f0b66188c2ef809d0cd619b4503409d82de14b40b889810ade22ac311834b0b96216c0f1878b066a2d2a030c095028a026c31185cf069e05d40b78173013a03f407f88cb121a22ac504806101ca433437680f513f6177c503826f10c20bbc41240e5812a051404e80fd02de03fc45582f280c302540a2809d01fa05bc07f88ab0136276c14e8145012a027407f817302de03f44868175119600e41158a091156026c31185cf069e05c437486ed01ca04a4050806100c625e44fe8639027904a60b7817511960d3c2e786ed01ca177c0b9890d007208ac2e587650ed21ddc3fd88610f7219ac5008a070bde27ec28482fc81cb115c22a8a070bde27ea04ec095028a026c072877d013a04fc199817502e223044ca803904560a6c1a785cf0dda177c311866d0252) (q (ReplayFast.packedGroup 6 0x8bc190927906a52786224927693b70b1476f49d5870606ac0be925102f524260d5890893a7118492e49b7a31e0622086d27902190356311835d01aa180447b89b701aa181441249b781aa180c00589d3136e000c0038afb0ae1274e302860312a2472471e40d581aa1fea4e8c011179526fe43a84478f3226fa06ac44701a9273e1ae85df1203186448049c7802631ba223c00b0006001c21d8619253602f424085dc81ab271c057800301aa3714484801103522ef206ac841138e02bc06a8011139e2f0c69981a9113e04ec22349cf800624244e6c1a91397004c0088b8a938f02b4057800b109242cc4e383ef13961f7c6e289bf10e9272e82e85350626272642490b31c2637b44df8dbe938f21248598db31c0e26fc6f049c38892087492f92128eb31d6412449c184ae05fa46dc17b24221f4c0cc40cf819e236a4dfc2671e12113c0c449af8d5a1a9c1568510838721243a981c2934b269404d89af23b216ac5ad45718c3215c24ded0430fa22cb2484c17d1212066a4ddc2c720f526e673582671db926ce38589b2830b41ec13482b51e12076412581f5030a05f24dbc61d214526ce12586ac935f47644d28085013526b6275903a819f000c067428f820a0a3c12349ab9f5a02b474649a584fe13ac4d284b49353076415a8248819f112410b903b019e28a24d2c19b1656036a4d1c01318e1267e1388e109337245c544495f802230ca46dc95f11b525de270903a888f000c0cd819904b625da21bc447086e174a3b2c765049126663cc826c932b139c4c9c445017926462ac83e6931f181c7bd49518c0a2542458c003000e22c24c6c013189926260098c76930b08a4090497da076112410e92131e7647944bdc041070925e62988a7692ef07d48e848019ac612e41c380bd0716106440049638a620f2a4afc0030c52085c22481131451252e0ea82b5129525463038df49287131c135894312d124b626b83a9070d24a609d890c92331b4c2639178921b445423a48b1a4c210f411688b09213096c1258f089203000c003843b0ae2174448b925c91f310f4116923091ef000c003843b0ae20f942e585d1082d0356001800720760874909844901aa0242096c2c3025923d60fe90788387000c16181c291830fa446083e491e721243a981c38e22070c0e748eb858e3e7a46dc003000e1124314903b042e024418e92b48dab000c00384430da9235608d8a28918f058c09048c187a6485c8ff9118917f135c1c348b1a45e0fa2455c60507de20ba454cea3015a3fa2453ce9b015a3f7a452ce9b01563bc2450ce9701563bb23f0c7e1015e02b4730489f9c1202b46d6489b884628b44264897815e371244ac2d303b1224e6d580ad1bed22466d780ad1c31223e6d480ad1bc5222e8c08e3e910b36ac0558dc28eeb1dd46d4487f8c0a212243ece91015a3ec243dc0f9016121d66f180af1b811f06061810104910a3e14784f884031f0410048659b9e02bc71f48639c6602b46d948619c6602bc6e5485b871e199a421ce41015a36e241dce41015e37423f1c7e3015e02b473347df90721f7c0568da6907303e405787de906b372c0558db2905f14c4447882a8733108c1cc482b893246b2414c01318d920960098d0a9027004c63c480f8c0638f2267d0b30fa2133a406c2b50c511ffe0098c728ff7004c63d47e983c243b23f2c96301391f8e76280ab1e191f8674e80ab1de51f7e6da80ab1b991f6e63d80ad18d5057e2d5815e8f7f126492b47bd9dea02ac75047bb8cce426492b462b8c0e18aa3dcc13b01850e5e2628499072e199a3d5c0131be11e9e63580131b5d1e9663f87a1802638723cacc850026388a3c9c533058e1e3e30188848f1b011448a804a8f17099c3bfc79f0f9e133a3bec2390ced1de624c8c808eeb02ac6e0476f98d602ac63644cf800e133a3b5c25b0c791d9e24c8dfc8ecb041c3c287ce8eb71b4c265826b12c91d6612d9212825b07f4096474b8ab20fa23a2c6030e9901de34b813b00ed1cce16190668e573e5c78282c31fa51c760ce82a303311b5636a83e88e370b1c955471983523cea38bc70d107101de86f80768e2736b40558dc48e230b0c0e6470f9b7602ac6e94291817e030c14880e88dfb1fe440f856a8ddb37440558db88dc336dc0558dce8dbf411c29b46d58c52085c08d80908d8709ac3b546bf8fee1a5a350c7d111151a7e1c98928825304a4024469b8c6e011234bc4c506f11a2e24c8e2c8cd70c9c0af4667898a0dda31ec211033918de88980f30a3a012231ac59d191918b61c584b92319189627183868be312e429545ef87d20f942cd857f0abd178600183ab009514262848d9b0c1635aa2dec70d0c061a5a2ddd07f08e516de18c83528b6b06745b781988b5f0c642d745b38da645e22d7c31b1851165e1358f088b2b16fc2e084b68b230c9c0b14581886a19bc92f457b8b021caa2bcc211240915de29883ce8ae708440cc457188760fa491783e48adf1c34864456d8afa16141f3456b86f2159620c895107d1158e0fa81868a5b154c15f91e707d114ae00d83ab070d142e88880c0896b13ac0128386896712d42e384b2899f133c12445098c1218346b745058a0a18243018d988a0b366c3028da489ef14bc3049086899f062c15a81f503b1114e20c91cc885b0b1c29990808857157c01c4425858e) (ReplayFast.packedGroup 6 0x25ec0454a6d883a34045e04a6b906a34046fa49038006240a534c55d007129961a2834b05ba075a3dbc8550a621eda44ec003045e272a430c61510d11f6630781ed24050ade40481ed06960d3c44e416982d202cc15b87d9001618042ee867f10f62182521ca431f4218247d94a438c16183481248618006001c4558af30c1215c443049bf95e620223ecc169016621ec3ec49b98276041a404c61510111f6615b8169000600445e5822f137d1de621c8fa51f7910e6305860d205910be29891550aed0c561638fbc856f26e415b80130016177433f81690166000c0588315085e004c1ae87950c1231e218ac0d10006001c72a8af50c1618242b887d8856f05a405980b102d2004415b80131372000c18a842f939624b4554842e862b05a44dc80110026002c2ee86790cfe0c543bc90870a5e31e2217c003000e10bc1c280bd07d20f94273891a885f10bc21c85d3080e150c1f34a33800614bc3db84768fb303446fa87d91c6d28665728808937305a400886010c1e0ada18ac00317aa08bc2238dec856f03440018bcf045e111c6f3427580060ada0b4c01302d21f6a12ec60b1a0105a613a91d91372002c2ee867f0cf2004c0088169049a0c5421d80d1058e14cc3c8825d0c1618246fa87d995e220223c8c35d0f490c5600585dd0cfe321213ac24d0026004400589b90bba19fc33c816904ea03e40058003000e28640098a630c12323a13ac00b0bba19fc64d424d80261dba0b4c6b1142a286c24c8169146626946f64169858e14cc2129267121a093440c881f0f02431c3e8810504920c5413a87d90f2205a437a4a1b800637a41178bd0942b000c20e822f0ee926e60688a1b145226e452191d90832180453186011caa184c50a4a438c0203445218a63858e14cc12ec013207e41c48359095210e1e04834825d092a041427c82469487180476686151a023a524dcca291436290c8ec89a5083210ec4dc4a4390f6286a519c0031d0608bc5f14a29801644a250dc0d10c1e1bb250aca331c79202600381ed1011284641a870f0c1214bc84a442b868a172c1a582dd0855269600180ab1349273e6f686091bc126e63008ded1bc214cc82b49638c163b0a46dc26b137122ae72380af1bad209e72280ad1b79208671c867b1c7903567849179091e0352400cd2b015634b23bfc0ab1bad08b61c2822d01791aee263826b20e241ac85d881b104e040423b43cb898e09c435d4381902e207c81a87d10312113c411428f88e642243bf41dd9baa02ac6de40d58da2447a068c0d50796077414780d107011f9e24c89428ebf18741f443818006001c572857081a3188c1ae8a1b01f211b41c0800b0006001c0d5819b0876034450c4381939e382c0ef8df8851f271c1c080b30016000c14789d503560d141a7819b050a10ec30c8821017913062e485c308c2157c1f1438180060a3c1c181ab0336096c10881f50e2622143038380851f0d7448041dd879603540ee828f12c6000c1178011083b2eec0558bbc851f03541e5841d03ba0a3c3ba860516a6201c40590690ea6376c5968dd8851f03541e581dd0eea002c06a83cb083a0fbc302800311562d4c4008807092a1e0c8348ddb00260a3c1638de9252e37b220ec1dd1bc220d45148e071bea077e3038d0083bb188c0018a03142a290c46d81ab034a15140018a43045e27940088003045e0fbc3028bc1150e2a2c4e188011746125424c849117a21a445ea852f058a284485c8f5520c6096c12f82650176200c26081dd03be30a43f3875f03ea107403d4a4387de18140018a431001297e32b80bc942b280c50a8003045e001c19880111511290e24c8de90d22000c5214a1587de18140058003142a12646f49297148742446f64a37898e16ec20d4a29800e2bc419849f993f23782501ca031bc12876236887a9407000c4fcc22f00222f22117c917045d0a3e298828f13f10cc6108861b06610f2e06a846d0796280c0018007146202ac57185709407186450e80f908da002c00180070bba289c3038a290876280a518c00b0006001c50f4a29944e000c003867f145241c4834917b145b2bac2b84a298006001c57b8570944f000c0038ae90ae1288675380ab1df5287e21d86190ae202f42ee85c50b9e1b1c2784a1d8c460d7450dc62111ed103637186aa845b08b421e840d24c1286621d86190ae202f42ee85ef0b8a173c8bb49fd849227260fa82b502950f2e06a800313fa258c41a860507de0f2c05589c92122375a4e4c0ab07de18140058003207e201450a84991ba643e430f888501920a6c6ea841923b10f2e4fe896301aa20d41f786050302286424c8dbb0d22000c1e5852f139128664fe896301aa20d41f78605142b000c400496381aa000c4b18812940f499c4dec819137a207a4fec0d50006281c30283ef142a2864302800b22521a444fe8e109433424470949fd93fa383a50ac0d5140e18142234a118a5e0b144fc4a078016281c30086030c0e381c6fa878b211238f489486911c7638e42638ac6940f111c7034a038bde02f24fec499238527e6001824921021f3c25c90611d3e02f24b1c60507de258a4f9c61f03b127be0fe91b69117000c445888f15e627520b6c1bd075605b42f049ed8a6a0f3a1e6c3ab079905b60b685fc93cf00445df49e580222f0a117d2151a3a06a4085819b02fa)))) (q (q (ReplayFast.packedGroup 6 0x91c3e487cb206a410c0e48186877f05f40bf819f03b60efc0c349a984b626a253dca7b1bd52a1e6f28263177d287e50f86ec94db37bc5368e0c943328646f34a7b9206393217ec2fd06a529b65758808943f221450f880901562b8250cca191bb129961c5866694c737240558db0946727541178c409463130c53d4a07898611ca147c4c304d20a3a0e1c1c30dab004c64245e18fee4224333836124ad114e22984768adf186443441c383861ffa12ec6210da9070e12e8a270c0615bc0e1853301f2000c5188dfb146608bc24c85e1140e130c23b8817208e259c5e04a33858e000c9338425103e092c3e8824904b605fc0be81a9034e067410d80111526498a2f0ca311bf915be12e856f144e180c2f08dd8944f0b1c299894c8adf15bc3058a628adf070c29982c7211e15bc07c8a630c06281e0058a071bfe1c546fd4a0780164b1c50f8e528adf09744d18533085e4254301879101f2287a217c0131901070e0e180c71c09070e2b7842f140e182c0e14a07818e37ca217c0c70ade289c5038df31bbe182c5198533018e002c38a86791c56177430c8e2516a60fbc4038a65085d281e0638a6d018e37cc3458a0694db182c6f94a65891e26ca4fcc6790dc61a9a2b7c0f9018e27e45188e050a66031c00582c71c56377c301907b1c5e4b1c345856f1c5928ce83d8e2e9463186c00180070af208440ec8a2d033926ce83488871366091a4b9c0bb12e526ce4d986f693f3188c06389f8945b0c6416e4a27858e0b247bc4a1f8c2a001c40481ed14c927e657788091c5527469098d30937f1834400497d8c1220024afc4c52042210482383610ccd2406307864891ef23dc80f860d1f3d23de30586091f3120062988801210d21ee3048b670582363a063c46d018d20061b1905c818f004c063816910022ad440440c7818e21ec05981690016000c0038a1f1c0d031e0b48def10f605a447b8e0b0022031c5e148f791ee376c400860d001621042ea8757211228cc709912914da384413891091c1d23de0018011045e2f0a2c0c4492076484c10e897d070a143c2c083c2911718343048e9490f705a46f78003000e21ec5168e0690f705a4389800311ed20ee0b4880181a238321c4c66d0bf50616354921913f105a61c480b310f603440c28169137e20ea0b4c1690712111c05981850016000c0038a1f100237da412c24b033e41da400c60d104905a60b48389016606140018a3110023d6c117895e9003061440080030022222c3068f25045e3012445c389030a222c001822f1a023012445d0831e4920060018875045e27420b4c18502d239121c4c0d1030a210c40088090712289c5854801830a05a441387df11260b0c445907b10022a1a445c1850fbe0d74447888b0bbe24046808a878c1a218a540c00b1c7a29fe94b8e3894f716ec8bd46b384d6131c3594a798016457206ad1c304d6131c06a4a6d8016364247bc60d21e91dfe3bf8dbe91630b0c45842758e421ab20c2c275030a0d740b488f70289289e055800b101207b415b83450696469494b82dc9407394c57b880893cf17142e784f1249523de3108003000e15c421d88f7068a0d2c2e285cf017a4a6c0f684f1234a02ac38382dc84eb061413a8a271003002c30085dd0c162002458c26911e9200600180070ae210ec57d83818e024a6a13ac275088e09d41c084c704d63aa21c0c275030a05a4059835d1bd6240c480427584ea0e040c288011a02289a400c26901a21bb44428613116226644004381830a05a413a83810c2622c46ff81dd1a861d9e161895a87030344729427584ea3764680877484eb000c117801114d9061613a8381030a05a40688767071238da3b3c0d114061d9c71d869d0932002c6fa8e390c16364471e47678c02002c3bc902b21f21a7424c902884eb0614304838102d20344005827507121d9c729869d0932395494b80131a3d1d9e0c28169070209d41c48169030a0e0413a80d113ce379a13ac60d0c1209d4878800b1bfe380434e8d910ecd09d6306860901a209d4059800b1bb237fc70089031b2237e43f38dfc84eb180400587791e523eec13a8fb521f21f9c7dc49f98a2e1baa1c0c9f9030a05a406883811c7638dc53c83891be929e613488350c02002c2ee860b22f620843e487cf093240d4844826d08e6004c25c903b18b90e064fc818502d20e041c480d10f210e063068609001643c44428dff1c0209a46c88dfd070220aa4fcc9f9030928563e8875300060b0c124824704b6092c0ce817f03ea076c0e349f9800627e40688a150c1a0e240018a6f9bb208bc0088bc0942b379c71b90f113cf001c57a8330913b131c3db84768d3b131c3db8472830b1a7422381848f6f099c1c0469d830a227406887b70d3925ee1f88cc08f6f0e246f3469d82d203446ec8deb1bce1a746f280c713cd1a76135800b12323fcc6f48d911bd90e261ae800b0c2a20240f68389056d17866f38ae510110e262ee85cb0ba205fc207869d0c9105b629882c3071243ac84040c782da14ac0de80c70bc106160b4889d109242cc2ea908901a2000c003897b142a1edc71d8de120f6061416386150c3e40b250ac8492166001c0ee86ed0eea18540c2497b8baa42240018a6b00221edc53688490fa21d4c001800703ba2854442882307f6092c400817f02fa076c0e581f50892) (ReplayFast.packedGroup 6 0x14841f590d308ea0e2c4cb881482130b1c299868b039e19e40848357081a123c35086010bb91036163853324ce109440c824b218e10bc38586f4821319e407c846d01ca0b1c2998b67081a1d6424786a10c0223dc2ee82c1021221ec09d88ac8eb30b1c9338821103e363c3e88758881b1b8c33c82c701663d3c133842d049212e43e786cf21121d049338281091e0a8420641cf9c4a1e2c4378027058e499c4108819103e410c3e8824904b6484c614863d1ad607d40e7478b8f1612647ae8267085a12e4295801118691e2e16392671042207c3e8824904ce3584224927700222fca345c3590c3221a430c868b08761e2c363c85d0d8e44623c5c43b24ee11b407c861911f2259c24c89f904ce1e2a4fcc2c70a6609243e787850022041c09d8bb492cf0b1c9338821103e1f4412482671a5d1a2e34581e503563cec4b38499002230b24b3c8211a6d1a2e34589029253004c6824903858e499c40f87d10492099c6ef48f980a610f42f7875c90df126471c422d80a610f4010822c839f182c0e74821858e14cc49446a18cf210344fc824b0e16091c35086f686130d64184478b80222fea3aec43d20711bfe0f28c308dbf14cc1639267103e1f4412480bb12191ae601088f8899f0044603442f8cf24a1a1dfc7210dfd0ce60fa819482931874005800302910ade134826c82930524481428f8cda17da063c0c7067209320efd1291c21031e06387fe829327540d58149069605f487c8258838707b40a1c7210c89031e0e180c70c02187c30e8611100237d40ef8e36818f031c217875d09860a3c15b814310aa205c823884d10de070c005860d1bb234c479d90f90356287a0a1c28f0eba10bc06381c30dde002c6f084cf1c6a050c24c88210bb90ade14780c70eba130c21786b912f2215440b904712ce21340e1800b056e4a5c00383bf0932050c6f287d91c910ade0e18a79056e2f3c0f28de68d73070c0058de1099e38d40a1849914fd133e0018af113a90efe0018de91a820aec160428f818e1d74261842f038609a41478241091e126426783bf0e1d133e2618855102e0d8436f43bf8dde37d471c88210c0e1ae41df428f8eba09a406384c3085e070c005828f099e126440f885522ba38e23aec42f03861e2c437800b0eba18343bf486f86722004535478b885e070c005875d12f244a4501475d80161d2e8948e3a885f070c00590f9085d050e1c78142885f1e2c063875d098610bc3a58a1f144a0e3c4378de9142a286c3fc8966944b392c6f2849908e6285440f4a1f898637f46fc8499071e28923a5c78b018e1d7426186b100061d2c48189d50356052450cc34b1df91d2e00585dd0386001c6f484990e96106482f478b818e1d7421781c300161e2c120849921f237f2508c38f0a6e26463fa87f920d2242685983c68483130c120478b946245ec1b086df0f911dfe8948dfe8e971c041f4442f8386002c94b80c70eba1d2c261877f0f160e3c217886f893228923c5c4c31bca392c24c8473102e411c10889671a3a2f323bfc0c70eba130c001877f093211cc40b904712ce1e2c4ea81e515111e2e063875d0e96271a3bfc0c70eba1d2c0088a1a8ebb070c514850a8e97130c0038269099e1bf2285c013190513263068d0086731ffc0088339018e1314264895f0bc21e7c3e7886f0eba1804285874a8ebb000c30681c5179208bc6f0450b818e13242f087cf12be0ce4008801303861bbc003878b0a160e3c1cb8c6f0fb231fc3028a8085fb485448b81a9021607a417e450b8166001c53d826b0836091415a824b13e6084454343398022004c0e180070c3a031c285838f072e426c2f085210f3e1f3c19c83e88e972cf46ff43398c3a002c4d48c6f08860ce487c8b9c8a1713240638011002602cc4af85e10f3e1f3c285874b038a29ec135824504962a1c3ae817d03522e623aec0c7016613244af85e10f3e1f3c285874b038a004453d826b048a092c4818a86838b099c0c581c504911d2e0598df91352240c6ec450b818e02cc26485e110de13140e1861d0f162cf453d40e981d2142a063c013018e31da370c61d13211b6e30e874a8d731c8471b45bb898a09ac1b085e12136199c3e787f5083642ec08080c2899328a40e143bf8d5a1a9c12586d1048a1d7435c41c3838616ec264877e84830efc2398817103e40d43e88241104513262dd8e130dc213142dd84c90c024af47278003088e24246f644c98b761b84262800b002217843cf87cf10de26a46f68a11071e216c1cb87bb0fea396424890bb10d2396c13586b90836030412286db05ca13240744a11800626de1178aa514651b860638e310b77070c06385bb0e2638144af860b0c0629b22ddc5bb0dc21c5e30582c50b1d1b860e180c714c6221450f86030e1e077430d86e08e1f17543fb84c306ee0d8481046e1838600440638a63143e180c24e883d0baa1fdc442841d00161c5c370838f06ea106496381c3143e180c442870f1422473484a4717801606f4434817d0e1e092c38b45bb8022031c2dd8601136d16ee00880c70b76182c4dbc95f00062f1c223822f1bbd16ee00980c7000631dc2dd85e10f3e1f3c53789a984ce0dca2ddc0c7002631dc00180070b76180c2f0878b14321f3c10889a90c7916ee063801312be31da120c24b048226da1dfc4c30b7641ca0e4c3bf0496)) (q (ReplayFast.packedGroup 6 0x1fcc3fa8601092a12442dd85290a6220dc3b090bb20d2004c3e0801104b6097c03b81030032007c5d74103891e040c68788691a21040e0cd819d045e067c0d28baf153630d42f682190da2176a074c07b01e61314074838f10b6426c2f087f50a621f3c85d81b30f8101ee07984c5018e01ec06a838f10b61eec1cb909b0fde1fcc3fa8495092216ec29488370ec242ec83480130f82004412f8309189a01de0b384c5027601dc05f8291083e05ac3bb85e70e9220ca06ac0d5002631f203dc0f3098a03a41c7885b257a1eec84d83970fde1fcc3fa8601092a12442dd8521106e1e0482190bb20d2004c3e0825f04ce0994008807b0586091c12584f902fa040c0cf813b02fe17ac2f681db0dba071c4398227040101ee42d87f521761fcc3b087ef106e12441c780c7040600041f4841900ee2e4400a8c5280ef131409d807700f602fc112816b0f62115c2f34203825a32ca074c0e901e504b61ac87fc81e7080c0968989004e0354079835d01f20d5c063800d071a016a101c989018e04b4013801100260354059846d06ba0c240b68b89027610ec084921724ba12e428785c30e3613c439a8ba082db009c117412d81e62624008801302da006c0108b93172204b45c4416d81e626241ab801301aa031c0068203041a05b465989bf197505b607c898906ae031c00680f300b6004c133903b097210b426782c302da24ec1248d130c021f3c87c9089158e343a267c98901e60d5c0098cdb0c2e43e466b87e707f344a466c420d81aa004c4c480f306ae031c006820300a60834629813b0212186425c871b198e43e466187e722523312106c98906ae031c0068053002603cc13381090c3212e4216820d027604b40618cdb222243e440b8cd7079712643ac420d8c320d5c62a8c69058643e41248c650f9e12642674203997e334c13382c304921f24888816d1a1a042402984b90f723182079c98906ae004400980b3018e0f2c013800d1716014401381a91a3a066c106820306760fe4142892d01e50f2e00983cb18de0d744bc852b0f490f2e00983cb18f114ae13384fb83da10360bf882502f50f2e4c483570022004c06a80c700b2003400d835717222e64541826705de04045cd860317421a445ce87e722522e7a1d5c2c70c1241aa103c20706a50e3601389c31e7616041b9c23d0a890d8633d8372857308d418381f284a70b0c47941b384ce37820d1c62100b2252c8d24101909241ac8598100821310ec05e41019392062a06ac01100262e2c0f285df01aa03a64e38011098a099c2f0879f0f9e062c0c48249048a088c15c829503461ea43d1877b21ca094c3df8397102e0e3407440d5816611b408480d500260044080802703662a0c4ea4101802203540f28bc681f70d641e540d5821202cc14380fb081a0d5c27d8361098e09ac21683ab0a56040433d90f90c020352295c3571bda0f2e30e90f887571aec300835721f209ac263842d07960b0c700436181660a1c6f5835704ce0d846ff82c322ba03e423682df01ca2914299853120650d861338011018e14ac1b1836107562f4a27dc357002602cc14392971906131c135842d198e031c009801106ae4a5c263826b085a1edc34e885506c60d8471e83ab1741103623680b309e60a1c71784c704d622bc216915d1c610f2e20d87c90eae0f2a080c0f908da3cbc16f80e51ec20b0c2988a4481f70424206849901f6004c008810109f6126435085f1103e1f4435c82671ebe3cb430689bc8d7309241618dfe8be3126441584730be230da350cdeb0a57099c6ff82c304921f3c267d0890eb1040624c80c70202133c27dc4c704d611cc6bf8816899f3444415881f0fa2133c125852b0489133e0be81bd173d04061ab80590d72003400d8b9f098e09ac51b8473056a205c0a59111206a07d4061813b220e2e9a07dc40d093204240598287002603ec6838a3705861a7479040fb802611b405984f301f20d7468384c704d628dc2398a53056a205c88880c3020203ec52a89b10afa12b42e085150aba29348d2835f09f6293a206c109018e24a400980110d421b1c20686df099e3d7236fc4c70f6e2154687440d9ee240bc7df8c4704ce1032363c0b3050e395c6f4826b0022004c063869d06c60d845ce83ab86ae49dc1d5801b1d762922350c3570d42003402c8d0f1a4a330c298889c8d43006c5ce452b84ce3312084c7350211133e5fd8f2b0756006c30690ce881b006c0b6437386ae4432084c4cf06e6009c00885df136e25f40844373899e042400886c70d42103429583731bd914ae2068855097214ac5ea437384ce205c40f90350fa20dca206c53108191b1e08480131056205c40f90350fa225f44d48cc68d4339640098531058e182435083630aee201c3c190691036041c4b982488d431b7c21682671985133e08484cf002225f437f44cf8a621a84718840d8c12103424784ce8d43004c49484991056207c3e886a104920b1c68446a184ce240c7ac44cf858e1a82084c10922fe042421784ce8d1700144ea44cf802633f2217c61d06b2442a0e7c70b103904260848e3d06b2186443486191c6210ec93b86c7039e126421741cf887603e430c81cf0eb2207c34582c3099d1d6621d847508e6148425c86f5a1864a6a345c7d10492099c0088bfe885f004462441cf88da016485884150bde) (q (ReplayFast.packedGroup 6 0xd2c1a881f3113a1f5a050c06f014200142e285cb0ffa0c4c2ae40a1800605bc0b8834b068a048a037c06315e205d40b7817106960d14043808903ea106432d806f0142048e01c811f05b102862e285cb0142429c3fe40a18a4205bc0b8811d056a42d4582889d056a14845a4928b168101be031817502de021c044865b083207d457885c5069e0d2c2e5800b0bba1f0403780390a42156c87c912904b205f40cf81870f3e1fdc830837907a22c4c3068b4880df0d3c1a5806302ea05bc04380890cb6002c2ee87c1083207d40ed82b5115e1cd487c825902fa067c0c3879f0f361fdc8218379038e2c4c5a4406395e2231433485c50ba2112c1a280991586018c2118aee80c718340ed88cf00de018c87790a905364714174830f03fa07e44018b2f208e01740b7817302460dd453e817502de05940b9838b0076115454880a1009a1da40bb833d052e27c2031c06f02e605bc09181db00c62ac455c847103fa1ebc8239035103101be0b78171134e01bc4c348cf82ea23840fe88d8918b19a42e285d108960d1404c8b47168a2b3446e8b45084605c40ba88c502de0d2c1a881f3156623bc03488ce91df183c45648dd91ba108c0b7817106960d44037898703e62acc3078063115a284a46ec42302ea23840b889a706960d440f98ab30c1e018c52088ad8c7e197a40cc18720964a023d4c0ad10e519a633487fd06ae0c4c4194669868a0d5c2e2834b06a219a40f9860f0bba1a0434187428cd30d5c4579129115e1a4445683570b9e17141a585d10b960d4440c8001000e46ec0f984f10f5219a476d840e8f5317142e791bb09e20e1c3d488ef103a2372477cb27167e2cd459d8b01166e141c4a147a986960d441a787a91df920661ab88af0d22236445685cf0b8a0d3c1a5835103e61f5c00180ab09e209641c3817d0f522374063881891bb2d841fd8b4291b30d3c1a2834b06a243f2457c5c50696172c1a282db0ab600e2456c8ad000e013c8dd8acd15aa2b245678ac50c1a111a456cac302ea05bc2249294906717141a585cb068a20ca3ebc5c502de05c42e5811f0ab61f5c886489d82de05c41a58345015e278c46c487ba21a07ca439c5c50696172c1a280ab106521be1a78a1890b705bc48989f48ffb17142e585610ff920fe2e2816f02e2172c08f811d05ae156a419c2d914d120c601185cf0b8a05bc0b9835700160d6c2dd80d904fe13b2416c017025920960ba816f251d20860078aa88fdf05d40b787ee8f630d643d8481d80262aa240cc16916a91ff601c834b068a0b6a3f9d27d153e0e445b647ef93d21fbc46e807511991fbe0ba816f11dd1f9e0ba816f003e087404347d78b8a05bc0b885cb0aba156c383811c8f830d2c1a280af09060b6401c47bfa112418400191c08f73009490747b7846a06fa3d8c015187d1ea61d0839f037d1e8e2c284b08f1705f40bf81a524111e062d184f08ef7078c3754777813e067419383528ec305f484e817e8eb3014c04845118dd6144428b84888e5b1cb492484a50e611d261b683b8847708ec054472f82ee1ab238dc7150ced1bfe28685870ba51b8619180dd02b91b7e181872e8dbb1f5c12c46db802e035a363c459081e10442c58644851b0d641464539906220b429c46bb88c6103a24ac23303a911ae23584948d7307a4350c1b502f51a7611a8c3a8c8f16242584137860204da252c4a5089916de15085b68be30b0c89387108bcf007c2f345ed8c1e19c48f745e7841244da2f2c757206a411c26182690bca14da2f0c21b24b1177e13f80230335033e02880cf001908561339134835b082c0d68196840f085410345db8bb614c429990068bb7404429a8ffc8b77008c06b458180b2188492343dd8af20f74646836c8af315fc1e985608a5b016431081d48a5300942b843fd8afa0ff425845079bba141c6f144f9849e157a279c2ab01ad133e27984f10a1e0e12260c5c709e912460d2849082bf021c0af808a892b08fc053449183d205ea22bc67d0006068c244444d8cfa122a21cc2450f92411c04e442d8a361b9a1e5c66d060f191c321830712150e5e33e84a709110e362be850d0b36174a0d1c1a322550cee954891107d1071642a90e30aed068e1b691ff09150406139811c81d31e7c3e789a880f703a4008801304ce01ec5cb85e1038a0c2c5c9407b81d2004c133807b018e0d6408081c5194a015c82681a2838b17844af879f0f9e07120d1cc5b03fa09b483c879f056a0b143b18d090ab20cec0b34101934603a4009826700f602cc063835900b20c2c29587ed0bc2340c65281010c06342416b89f30ab2059c10a8127087e058a074c35d0346031c074843b0022004c133807b071a2e4c5c48b8f03fa059c83c82c517410e3606383590036003402b8c9f18a23fcc1368cb10f3e1a4484483cb19590cee093841913b9068e21d826703460c2c858841503da4224290857f08ee105c25c846121a50c2e3cf87cf13fa062a17ec59908990b0600c82fc8577116c26042918c163462117c019045d099630e852c84bf0d3419d421384260db2113c60b107d08963038438841b007c4e142038c3615e2100c60b145d06ce309830a82d7015c370416780ae1b6a081c2c1003e0aea079c09311cd03a61ac8021187d03561d3891a80ef03cc262807b01d203541c7885b257a1eec1cb909b0fde) (ReplayFast.packedGroup 6 0x36a10ac00b01f64a5c3d441f98b9e17141a7816f068a05cc2768283004603620dfc009225105960b78171023a275c08f413395e62bbc09991bb122e048a099c17502e6031c57688830247208454440f3873e44aa05ac07300aa0286039816f02e20d2c1a288af05b6015c08e40738b8a10aa038c01702de05cc36d80d904b609fc25c84eb166a2da4037c17502e60114023819f071604ca031cb690056173c2e883bb16c60e44099819f034217f45bd40298052018a035c3f503fa46c2017c3f503c202e2014c0092252172c1a5802f20da1cc42e880290ffa104c2ee804f02f605fc00380010b8a05bc1a8834502e622bc16d803900d60884037844b00e603640384073869e0d2c23c87dd0db901c61a783450502092c24486cf091e1934368826f0dc60bc42fa836900e201cc0078a91152a2a3410a8aa080e70d3c1a58351068a2a0c55c83910e9d01c63f7807280df138452f406b82164a3403584e10cae4462035c3510ba206ac33b85cb0826173c2e2817502e2112c1e08369007601cc3f7818d00e201ac55d8aad1572108c037407182ea05bc4768a0d00e229ca039c17502e22a9c56c806b124d00a6014802f02ca018e39a80a0805f1a0433f88ae805300bc014801f00c601cc08887fc80e7018c341835b024501be0b78173141e292c05a896080c700bc0148833009e1f9a01dc29b0fe62d72014c02f007600a44188023214200bc011883110e60032014c03b014200bc48b81db0b9e17141a785cb068a0a1401480271852066c0fa81ab0c2e1a4485284f113ce4464258841906da0fac57490a915e100a61a2834f050a00ec05081db0b9e17142e8844b09ea01bc0fa8617214a018c0148ac516122c14585842321e62c4c4aa4029805e245c0398a95159e2d64265802880e700bc48b807315462b745be84c5005300a41444073922e05d40b7817304d6132c49c895311ce25c40168a8480c7173c2e284f5068a0d3c142817502de2d445698b71168a2d9c5838b6904d6131c4b8806280df0d141a78285005e245c0798aef0b9e17441e085c509ea0d141a7828500de2b145428acf15ba2b5c13584cb07262932037c07308462a6c0378b7481e706ac0cb40738b8a174422585cf09ea01cc1a2834f050a01bc5ab8b0d12722dfa039c345069e0a1454a8a8d12722a8a01dc02f122e0d3c1a58351068a000401d8073070603cc4b68285158a1ad4614806f160d03ce5748af1000205cc0b7800701b212e401785bb04b601cc1c18aeb122e076c2e785c5069617442e583510c1a03cc45784ed03e60d8430884b1037e497420c81f9153a00445b141f98c1a42bc15a80390a4247f20dfd12b06da0dec45640f3800205cc0b7800701b212e401780730706245c2e785c50ba2090c22583c115de03cc8b981be81e7173c48b85d100020e0c12183c102e605bc00380d9097206fc895800102e605bc00380f301b106fe2e785d107820a6c3f78ad7257a2b42079c0090b9e172c25b847b06d207e42ee40738076001c01780f300e605f41a7834b04b2059433d867d115d03ce0b781730b762b82037c5cf0b8a17441b7839308960f043f7403b869e0d14059828515d602cc004802f122e076c2e785c500762bdc13580f315aa2b4c03781bf09e103ce059800903b6173c2e2826b01e613c457881bf95d2183485782b5058a00e457d848121a903ce135802f122e00ec0ed817515e201bc5a28a990c1a42bc15a82c5058600e45b98b1d0aae2da455c84c701e501be13581db185244640fa841915d2018e30690af03960ad43da803920c229d201dc0b30b9e17140ba816f0ba20dbc22584f5158600ec2118b7704d6132c4b8403b8b9e02cc2e2836f09ea05d40b9885b12722a8c5608093117602d4472402f83b619a4031803b005e2ccc5928b2f164e2c04306806f167e09ac26590af056a0b0c01c8b170a42013c44d8ac88077018c004800700020d3c0b7834b06a20d140b980d701b20a0c27286cb10f622ba017c0630cd2076c2e285d1068a00bc5848b05160e1834187809908962b140fe8423007500be1a7834505020c4c037866900c62bc400081db069e05d41a88173005e05f40cf81bf008e0e2c14b804f067a099c0c4879b20860f444ef8af687a32d1458e860d0e210cf65a889df16b101be031800906960d4489488af0d0201ba14bc29704ce09c45ac429783121e7c3fb829713be0dd42118adc852f2d1414b8ad2805f05dc5758173000205d40228a8904ce00ba189c6690b8a0d2c2e88351068a0c3c04c844b05ce07ca187c06300120d2c1a8804f0ffa20cc0f980338d064432017c17502e600bc46b802d124500be0ba8173006600bc45c42e98da6443a14dc7f316ca0e4c54b42978c1a09b201dc00102ea05bc0b981cb126e23844f587af208e0dd41bc838b007602dc0238a8c84db11c481b826c83f30d2c1a8863903e50596004812386960d44037d06d03e5018e0ba816f00c601bc45188250cb610640fa801d15e219a41a7817106960d441a2817301424294439883301ae036408e811f04b612e415a8521216a43ec4988b4480df19a40318af103b601bc592860d0142185c09190a51065048e5808b27165e2c940ba816f02e2227459a8735167e09ac85782b500720474290800324fe238a050c7fd113a22ba037c66915de01bc00180050142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3e17c831b050111d6834881b110e091c23a868f0ded1f76013925f03391f5e0138199235205f40bd832186420432198c05506611f564ce82f505b2018a3e0c4a105111ebe0b3865d1e0d1bc60f0832d0de207323d4c5030a6d1e6e0c5903721e5115e25384568f17117c11d46c38d86106a3bcc45b05111dde135907c8ed330241c78c0a8ec30b1c1618c068e9f1d3c6048c0b071e30423a7cfd70e230e4c1ca8fc48dff099c1348dbc8dc338547138db11c0a01dc6e446db9cea3a042618e78886b10d414446cd8dc20582365c2390cbd1b16205836c8d6b1834837468b8cd233b41618cb08cd30b241628ca08cb74464956859d051110de2ce857d094210dc14482d9222d19360298c62816b03640708519016918e600e814d01b1189601286248c6b099c2e9c18b217a030a2e8c47b02590eb622c83ad06d1173e2d1836908b20d122e5c4890c6a12322e2c67d094e00a22dbc50d09d916662979056844b08947d287790c0a3eaa0fccf0f058a3bca0d1c42303f100a6244802903450436014810c840f00a4103458180521e2a2bac0290dfd0cee014833a88af00a422b4571805216021eec02907b90e36014838c8a9300a42db452980521d8227fc0290a5113be014877681ab00a406a44b780521a2a24ac02913a90cc6014833088f700a440444718052230221bc029086d0996014826488ab00a42b8442b80524ac21e8c029248d0eee014926285df00a417743b9805249ba102c02904090e0e01491fe842700a4109436b80520daa0e8c02903a10dee01491e686e300a484e433780520cda1a9c029244d0cd6014833486a300a4910434f805248da199c02906650d2e0149230865f00a4197434580522c8a19ec029230d0c5e0148548862700a489d430f805223ea16cc0290fa90a6e0149124851300a42e9428180520d4a137c02903660f941f48367071a434a0bac029036644fc862800102e906ce1cd83ff06d105d61c683e882e710141b6417180a613fa0b7c17b06d218fc2fd416580a606ca0a9c04f02a62c6a099c4c31fe9048e053891f092902ee06c80b5854a03da02ec3a10c4900e630e92070aa6001c1f440318d061212016c4050c26190a014c029024605940ba8173076a06f4026402982ca00e42e785c502ea05cc0168aa9001e2a2444180b5006200a427a4031816a003c544817302ca05d44418aef026600c402e84cb00522bda02ec00f1512245c01c834f068a017205ac00f1512245c0b9816502ea220c57781330072173c2e2834f068a2bcc27784c500620176140817502e226c402e88e6806304cc0ba816f02e205cc05d88ff00ba22f2014c68102ca0d5486d85dd0c3200a2016c26f005a2aa454482d902ca44ac1b4817502e6220c48b8289008e000400a803115de2b9456180b5053611e4187841908464a6c578430f95de04cc8f4826715d502d657781330972132c1b88af7016a1a04128848c85b305d40b78171119a01744c140b582ea05bc0b8898700ba2342018c17302ca05d444181330072173c2e284ef06260a6a016c16f02e602d40168031121d09be55481330b9e05d40b781710ba2003c18782d90782245c575826f15c90c4e57784c515e50b660b2817502e60b62187c039069e0d144cd828085b3220c544429b82ea05bc0b888d300ba262a144c17502e6000c023426f84ce25fc02e88c88487067c82d421580a6496a0fcc609241505960b2801315d906fe309864882cb207455b41498422488a099c03915c102de4ab80b714ad02d60ba816f02e6233401a88b6814307b40bd40738c0a220201ccaeb02460d3c01c80ad02e605bc36d8345002e03642728917050501c63f887c880df0d6c8944063880a0da201dc683028900e601c8017024500e601c803b001602ac137403b807205bc0b980d704fe096c06c84b902662b9403781228073018c099836f0b9e17140b7817309da090c06d883104b607e4055803b15e6031c57985cb0b9e12c403985c500e2092415a8aed007244741b6407186960d143e7908900e21484050403b82660dbc121803b02e605bc2e785c509da036c0fc80ab00e60524099836f02e605bc2e785c509da036c0fc82430b9602ac03988310f5215744ec8703007100ee099836f048605cc0b785cf0b8a13b406d81f9015601cc418834b068a00ec050c03905b2187c030403b82660dbc0b9816f0b9e171427680db03f202ac039800704b6090c01180630166148401d80a1056a27cc0c6886e80770d2c1a785cb0b9e12c4374836f02ea05bc0b885d1068a05cc16c81650772011c01d80b513f6297452d89b511d229844ac859908a215d418b40b5816a031c58c82c3168505962e585cf09620dbc2e8912b122e0f0205acb2105862d22050c2490f9e4224579807188ee130c57b406382660dbc2e785c502de05cc10a80ab0512018c002912902de05c410a80ab00c6000408f85c50b9602842ad80050c4221a2031c2150cf202ac03180a1016a051441f406382de05cc10a80ab01ae036436284b904b64a34099836f02ca2cd40388a9d052e018a0b2c16f02e602ac06b80d90972096c0df8164852f0d54894426fa25201ca10ac07302660dbc2e785c502de05cc10a826f051307e450b426f80e609bc002912884df05bc0b98073042a035c36680d88487173c2e2834f02de0d140b984ed0506) (ReplayFast.packedGroup 6 0x6c60d886e50bf217642eb864f11f1046e02c8171042a110c31482170236488c11b808c943711041444a198006001c22a4a17873a13441c34a1585921e3a3ccc79922e1245e2638916942710fc14448bf873a22fa507d1eb02ba16ac05e4a0d855e49ea501ca031fd614d47ef4a038a6214cc7f349fd9c8602bc6e949f9a0060d2c7c949f5898e09ac06146a98c16183480345178a760a22153c6a90d5a145c15349698da63f6c4b449f18cea17e24f5c001000e03724c2c32320191a2e05589848cd31a2c3348cc9058e336a4f4c27f145519be3078289095e1024337496d835646a249bc02711a3414c1d0914111a20e123c5c01d0f151ff61ac87fc91b71a1c4b6472f91b61cba0eac61b03a9020e2ab80828ed310ec49b428585420a12194c1eb0651037e30480de8e231c443b441538b86054a067c021019d0f2e30783ca838718440e148db8166236a4f3c60922ad1a96352817e93c7187442e465b804e196a2b7c3590add0f762ce83dc90671a0c4194639815618e22e8c2ef0ba1017600d805c93bf185492145798b3a15e24c1c4491305234e2bf88d28fcf14543f3492d803624b2480c2ef08f60032352c36d0d4a24024eec003075927660018007100718f410881490c36066438e880303b1275e3059122806f205c82384c5126600dc0078003092a31f201bc817098a00dc05fc00f18dd00de81a9111208e000c003837706f200dc01a84190312061c05f826703ea04e403a80911a650f4e2bf859d07a6156c057857888d3143c234828893871cd4267466f8cde190a36dc6db13863d5c2628f689387131c2658f508e5f39741348e6a8dd70ebc20483688bf70c5c8af45518aa20a22195c59f0e1109d66c882750cf61c8435382ad06b20d6c19585fb0e5e1baa207c5c70b9a103a375c6110e12167c2ae85c70e6a1baa397c67b0e4209d435389c3055a0c7c1dd45fb8cda19ec39082750d4e0ab44e1835506b21844321872f077617ec230840f063e357a195c67b0e421a9c13a82ad13860bfc30889d70c86002c00483bb243e0c7c195811c93af08e44df49d584ae0a024e4c57f0b360a224e1c7210cf61a9c13a82ad02f618443908645047a095c4dfc73d050126d627090d292ab25544d8c54b051126a61d9912b0a32011a19ac34f07fe100c19b8335216109e613e82790501269e30e855307c1267620280630a2a0db24cdc053004211524cbc6810919262e02684bd855612f24c3c2d30501075610b805103aa08dc045498380420e124bfc023092925f60de83b502dd17de1cf85f70a2e03ca391c7210e46104a383c1710e0e18a21d6c39f075919ae044866b011525d61ad868120d90c9e00385c481070d6c02a82d71e0e00340938083064e47c24b9c3e107ca015c2af49718dfe36b24b6ce091c1e126470149678c3a0f824b0c3ff0511257e216929d0dcd09d633d827492b30f841c680bc9237009448d4957894e11320b2c16500a610ac219899c813f027c0ce92790d1d247e17c80270b5e027c48f4955891a122c4a9c4db1297128c1444941a28e4412485c70d121524e64e58c00926f1864084800121a61f9c1f2491fa4f20a021d6c387070a0eb44684781870e1e041c240858b5602142c848c38cce0e2c55792568b3318242cc407f80fe247a367c0dd11861b3a21ac445086924c62c2828892530aac157817c924f0fd48cf49238c12108c2cc4921898625941bc905f0d1a250248dc4eb0211245e09d891392d2030c3b988709223066c0be8199032605ea487c53514ed242e09d8a0a9207086c47fc325033910e6135843891f7182c162917c91f3069c13c81968fcb1b4c265826b0fc923ce290878e8ba709c42e948ef97762ef44928ba291db06dc0bd48e793962f140078c74850b0a1419f825891cb1a3c0bf48e39d8e3af40648ec491bf108c46f836c91c31fdc830892091bb168446e855f01ca014c042857f07c923762d08b5a91b3138424688d7891202f4956859d0afa499414443718a3a14642e685c72256103a18dc31b06e1152617c854891a7167422c8288865307a4140831f06520762374c51b0dd123462d18344886f0e7c2708681070e434c00180f3086e1232467c4b70bb90a8e18c817f02fa0a8c1b848cda2820a220e7c17f0c92092c0e74349867e0d2411048c992ea288c20d44d38d02122c244853b09a60a22462c13b098a4aaa460c6d31b3d0d2e21d834a8643012c25e912a8327064c19048bd80aa22ee30a81ed0142075c0ea88b982fe4874118868e916f21bc08b839d09d20a22457d21d115b081c911489d880a3ab244dc7d5080a08523f7d217231a11641b5408f811e05fa3c5c8a30f1602422ddd25904f60c9c2dd411f823e1fbc0924883903a197a440c6091c610ba613482e890f718247e040d381a6049a439c217126921be012838490b7108c8cf483f907e3b04271901c907f13842728eb89067154c245425184a20db2418c3f5017120968c580bc90430be451647778dfe1ddc6d4481d86521d0a334cc9f0cd232c2404cdd31b9637446368dd71012370a40cc43b0c3206cc25184a104de0a2400084db02112026386860503c20b848df832c90070c641b842fb85f60a0416981f287630ec489547fd8ade1d0a3f9c5a102c11fc608e812100ae156a3f7c31d02c51f9e2c286f788c20a2211bc465046d)) (q (ReplayFast.packedGroup 6 0xbde303870d058a299c5059041215e01d40f08c5082633c6478b8f13195a3bdc774826b0c06078468c40fd9336026430c843b05320ba41378a19089a04ac24391eb25360f8426884db0c7600041c283a70512162c2c68567097214941b7801321624a6c1bf82df000219a407e8d291a4e31a46918cdb116209ac3038cc7160600444db40fd81fa186494d83c5026219343868c64826304ec4c08a0b13fe281417b81310b261e24408881d0852197c228846b11950dfe16f80130cd2339c62b8ce9121633b2174c43b025608ce1ae87a681ab10ec06a837f04de0ba40d98233075200041ce8401253509be21d8b2904de000494d854708f21da2174c0990876186417485c3074e0e144da800107060f921d3c5c3013210ec30c846108ce0f9432f90c309c22072174c43b02560ea420a82e908020e9c7574415887604ac30c82991cc6026475b8a191336121c85883e1089a136c26891eb05be1cac31d8eb305123ac4386858d0b1603f650589c501fa29c2200c5470a2d0ea621d8619070a434c00084d1253627241f242e9871610ec0958a190a8e14ec26982891d6a13441d4911909122f747398e970cfa0ba4759437f887618641bf83e101320f9400081090b3625cc2be836d1c310dfe06a843b06fe0424869811700023ab494d859f06650dfe06a837f1d5a06cc2a085a506890dfe1bf83eb013210ec30c802510de13fc48d84e90696150402b8f8d201640446798eff0c16078416490ed0f5a214c43c437f81aa10ec311840709e2045c26c86f681ab03541bf8415080a33cc200856d021110064cd80d506fe1054202843b0802017c05984b90dba18ec4e484e721624a6c7c6800100ae0e142e9816d07851b7606a837f082a101421d8cf30a1e0e142b6c01b001e306a20ac0d506fe026421d8619133610541f283e10002015c29081090b3625cc2be81731dfe360c8088f8d0276182c16481070f0a222437c437f813210ec30c856d070a042428784e109b618ec1f0853b06fe0a2231dc4070f6515b62b686190876026450c800125360f942a3853b0802134c14484d121a6146c40e87430cbe0cfc1a0863f0c761b740bf456d88761864594826f00024a6c1f2856d0a8e1ece200828884df10ec30c83850212136c23c87e707c1035621d861904de03540d9823300024a6c1f285470a760ccc14484d121a508ce40c843b070a04242a0836c81ab026421d861901aa0f941f080010a8e14ec1c281090a1e1384119837f88ce220a06ac099143210ec30c837f0212434c00084612536151c06a87e709a6274a1bfc0990876186427084db09a20dfc1c28001253627241c1c46311050dfe26d84e10166266c30c843b053247ac04c8a19078a0dfc23083830fce0d2c20b844d0b1a162c3d9872b8e56227416482c51dd922768748ee28f67227467d90150f663e5a44ec2df113a361c780901319ee3e447e6813b04d6182c4c08067215d227644e8c590f66359a44ec2df113a278c3d9c1e10f65278e4fc890b1dc52276651890b19f11ece87687b320d2227243cc81d10f12276710841b1c0509be21d826f113a4a6c00083850212150470c489d84de026421d86190afe22742a78e19036605d4199828921a6135c4e9c81d0e86197c1a187c2913b09bc2bf80990b3e157a137c26f013210ec30c899b082a0f941f080570a42227477f8d8320223e34679813b0592078487b489d887618641f0809907ca0004084859b00ae13e2137d00b1a2e09bc446800f187909be21d900b04de0e1408485418b4a0cca137d00b08761864000929b04de167c199912a89e3227476244ad975a09960078c58813310ec04c80010ebe15042a680251432099430c83e509e20a242568b1f01321df600d88e68eaf272c61147518036272a278c5cd08c21cd427890d2813318641ac90f9087602640ba927711cd08ce14484170b360f82110cc7b00263862086c7571595026621d83850212143c30c89e30e020f842308099080e1cec144409988760e1430c89e30e020f8404c873b066502661a5843b070a18644cd846121a202643be86cb02da08ca04cc17f13c60d2c21d83850c32266c21087510cbe1cf4380809904420f840bd81a913a5026608680988ba73ab46c1900f1dfe3d0c8b185d291db23b414046f790de045c27486f687030e0466544ad88762ca430c835900020994137856d22ba12b21c0c00f1801017e21d861905ce19b437a805f103a278c37d83810c8600042008407070a1af61d3828880bf0d6435e805f02111af621d86f50c320d64000929b07ca41b406a86bd051d1bd621d85a50b3e1bd20bac39f02ea44aa365c7d30d9607ca0bac619087605d2517c1a5034e0a0217ac39f130505960298405133a0bd41b6824f02ca12c2316c8c10c5a2c0a510c3ef0c65280e89587a306d122965018a211de614bc4524a2da2320d5c32b886891f705ec0be81db049623ea0abc053042a05c4221857f126a17640ab855e945709a4185484d89862132512c13b18b5288e301893c922b0e3c3d443498c122122119c3490cbd01f6000804b008a01f41198914943f182c3048cce908b130c42249efa3c648ec05e495b8c16256a37ec60b04d227ba2e9c13b0ba51b9602b80af04c91a3e26186fc8c9f04ec320c4c50185051e30281468573190415c45d9803a0242154c2a90d1d) (ReplayFast.packedGroup 6 0x128c2be488980a2085c911488380a2413a080c0ad020121e6253914490df0dd41c5916490af132c581484f858a3fcc40cc95d2089204633686448ffb25242ea43a98752113217bce6b1cca2c0c734420d804e260c10682f71e751fce01389ef0c791fbe78886d31e311f9e33082f28f671ecc84347c186aa21a227bc52f09ee1ece247906506d91eb627086810a4a12242cf8c8c81db0ed4076436381be0d8c27b478981be149c27b45f7a52642142fb916c8efb0d54828464d8c1e439a20ac01b11a10cf620a833c889b1134326477986aa44323b4c3ef14751d4605682868e6305a477942eb804a138c17580ad11ad1c162f1882102fd1bfe142817c8def163417346f581ae48ac06e46dd8fde0da236ac22f13951b360f289ca89cf1fdc84488c2870f0e8400d838681db11440768a02870f0e1c8a084e706891b2e42785368483264412046c989860e4c427893284830904360cabd0a6d06c6340835b0bba06ac24a81b102fa484422b82588d7b167c3828c8c8d1302b41cb8259012a0a8406e404d84c6453425e81bd0b720ed44be88fd09e21194026466b8b4202d2326c45708e2458450b88d30179113627084db09a2129c2268415051117fe01384948bf7138c81d453d8a7a12921d2c01b051210d41d283848a33181483843af87660eba20bcba500223542023c5190a2a011a19dc4170826128430e833a88b3116449845f389c602b4243439587260e5467741298252011a2f7c5c101ed17b6162895a8b07160c09345d38dfe267c4b845cb8e56004c33445bf84d226622d4c5a10ac1165616189da8b271b3406c458d8b520a6208cc32302321fca18ac58d0b260c547734593858a0b0c78a458d9f023fb41648ef480d301a4082454383da1a92152c4e3015a009405d40f181ee03c415285428afb18641f0856d8862284a2b4c46700c5159e16382468867184c183423f8866286a054c36906da08bc24a851507810236010808d047e02a493b85448a8702b485645418b7e170425845398946100414483e706e6001c24645178bae197a27fc4a312a617ec4aa85cb21a502ee05d80e0869702bc1a5846106ce0e744d8848689e316143e044d9803a40f21a5c57f0b0a121a0adc15b06961cc222ac4551ef223ac772445589b211541648fdc89b33bbc1628f0a89af1084269c2ff03e512be92087fc88e3129c33e848488d71234243867d0b2909860bf921d04c1115616382c31f3d114600b804a847308e42ff43e38a1a252a11ac23515fd0e8e1d1805308020a241f191d3015e060a226c67d135e162c8b044298b9217342588415873644aa1d7c3af0511101e1c184a3134e1de41b443a9873e45ca0c1c66b01522a3c1a181828707100c4b043738b36168c1f0434b860605fa18bc5690a7105d64a08abd118104c62538274822f102c8b741018d060a2418b84df09190356247802881334ab435e838680bf186421d805f004a21bc48d834b0262026417b82e8813310ec02f811709b213a4437891b0262119c14484b909fe015c012834b01aa026430c840712b205cc0808df10706388a080c09901aa017c48d84ff0876045c26c84e910de04c423382890c32101c012895902e612e402b834b00261e54638826f18d9017e02f8a19020204263a8812c820304244d1805f820205d40d9837300be0e361c68212874f3224199c00f17b105d60ba81091be105d608080d508da026421d861900b242c42f7805e8203042406a8099143210ec30c899b00ae1154238929b07ca006c290854f0a8605d41d383a9082e118486984b908ee207c40d87d10702040400783328203015c65b810119b90ea630c81090876015c94d84550a9e150c1f2817500360e0402b82ef08a90e9e21d80572536150c30c83e50a9e05d46d74333984a307c30190708493272c6d7410988761864199929b07c200041c281090a1e09242d2863a870709bc6e3424981aa186421d809904920ccc94d80570002042425c837307060f841c2846107d60704236899b082e16fc2c58585099e15bc1d3860b04de3c0c6518f0103c21c3431988570ea61cac0e643a7899e283c0e090171e0a363409d86c10e560b7c5048a0b0d1228021c1ceb704de398a1b9c43b2536000408483850c3215041f0433386660dcc02fc43b0c32042402f800107ca167c201817486e70ccc290824901aa11b404c843b0c3212e42f783d9070622346e383730f290e0e19980d508da02642cd84f911cd0cce21d861900ae153c2a1845507ca006c0ba88e6857717b48d042998d9248e20bac43b036605d4199828921a6135c202829884930aec02b8248857720a404c80d506ba017c25c86d504df14cc1b9405f81aa11b404c843b0c320424869800100360aec94d83e50afe157c20b805f04dd0dce30582c9128d03f62c284ae81ab035407e87fa85ef17cc1b942e982f6484436542498ea21152080c26704920ad48d2814b0b22040214cc099087618644e9426f8b82166c1e190d28263026421d86190cbe1bd440e40fd86ba03f4098877d08a904c621d800121860e1426883a7080103f6174826f087604ac30c8299013228644cd848721624a6c1f08525089a136c26891eb000218ec1c283a70512162c07e813105ee004c65542f785be0e0c17b8013195d0e0e0098ca085ef09ac1bf82f70026327a1bfc0131961))) (q (q (ReplayFast.packedGroup 6 0x174409805d1c2d17ce2f9860b0ec91bf67e390070dfa3e2a3b2cc390caf003c68945f39806003c667453f845e239a292c0111819142615f92068a0b182c8da44e18c16213a244cf8b0026333a22ec535142901768c4805c81a3058c8f9833f09dd017602e84e10d020f1422e801b017a0d5c2ee811f11b2106430080af01a21e54701899f1b8d034634083570bba1804270801b017a106446c801301a231cc057848912ea3952244c99f18d911761e2805d023e239a175c9cb0a0904a64e58380823f1a042708357023e1eb400180bd0cae177208fc4e10d020bac05788d90a4a1224000853f0a96128408f839b086a26d202ec12908ba142402e898c8a3b42bc0ed840c8a1304a41e280f1095a117609483c501e2117427185091c06138c2848357004a02b4006851d00aa1e543048dc71376388228ec4e30a120dbc2fb8795237a24c2284c0130a11124e6e18dff09263802284cc7306ae0094056800d0a1201546368c850926320a284cc8519061bf463844e389c605b46ee44e3802605b4637445d86ae04a401280ad001a138c22e85ff231a492c932851d23c217cc08c80d888bb0d5c0948025015a0034198869d0eae182422e899b04d21bf41c080550eca14164e2800f194511761f689e4889b24f42278f088663272c6ee4129825234ac4f9841513e604a419885050f3211346bd845d175511362828446866327cc0948d2f1a8634cc36e838b0fae067c2ff844d0662182428449f3825227cc0b68d2f0a0a111c502cc57002635c24c6c98d1a6927ce09484ac929f35c40088baa892718244dd412993e6006c24981290f4d1d96163853520e641e43b287cf00ea41844a74a019d0e00445ec49f3892622365dd800f18d521e6134840c8a572f5c0078c86892727cc00d852b13fe04a643c83a1228a2234250812908ca029c8ca81b5092527fe3ff8e0293f33f440088c1493e714ac4f6d0e11785278e4e5899a93b72fbc0078cb4933730240078cdc8a5714ac4ed899b0036099c4f18267081a111c302860d13da07b470049ed9a46004c80a49e38742451444684a10252465420649db93b6277e5ea89dd801e32124edc99b0a5527165f48013171d266e30484468a5714ac20a852b138a0cc64ed85ff0fae1b74226819f07160cc428489b718950cc61e2860d13360cc470049db97fe27260078cc6938b271429547998f320eb24e2c6090f6e17fc3eb86dd089a067c1c5850913872f4c4dbc00f190514262848bcd11822f42284c00f1902142463e490b97fa003c66247eb97ca003c64e47b798de003c5df479988ae0d2a295c52b0eae05b46f647579396388a295c8e70a5605b4363cf4b00263312295c26b0a56006c1ab86c7138e3b54057800d00aa3fcc78f46c7803606a412f8d1d0fd6066a34ec7570ce700447104625801e004463a452b82760b1c29a87648a1309ac31640f189c600944c980f08a0b0f1430485090a0a14ac6be445d9aee09c43cc43c382fa1edc0bf404388ba164c28e80a100860f0a22ec05508ba07b436389de85cb05f434e817e857707b4177812f082a0eb415d817a852b424c7c041ff85ca0a540ff45f78c1a18247cb429b8c123eda095c6091f8503c60958625004a02b4271805d142e0a6c2c980f1121603da04cc5c70b82134404c434b8bee03cc1a586730b150d2e2fb8673069526c63868a20934f18343048f2e934718347c0499f8a6a253c1638807110e1be2382c60d0c123e1a198c02703da084431e83310e09266e3f982248c5f182438683f50c5d1ed63e787b5058a440a203c4a1080d14e625085388e63031c3984999880a10ca19ec9dd0679118e056846292a70ffc1b644ad939612b22c5c4a112a5056e2c5815a91b31a0446c41bf880a06fa4c8c35b21252606201836c91330d6c44c41438c22050a430c35710c11bc630489ec855308c415445898c161be2222c6090de10d2e8629169088a13c407942a584d61d1214dc02509c6017450b834b054a16ac14d44a5815e129208fc289015e14fc2438589023d129629f84a4853745bc14d4971821a21024b7c021207616944e14083815e020a4b0c05113e5033e1ab80ce92bb3f7c74d85fb1fa9256e30687b38a621eca267c925099d25561ab906c9297013c21347c59c4e05a470c41ff8f8a07fa4a4d1291fa1251e8c48e32909b013c1ab9058907f251c0774501a07620fc75e89ad2045109e1aa904c883f31dc6388b8b00aa25ba18bc41f084e140418b4523a25230ba041c2d700aa0d6c2ab80830a45140e2df8c8285db0d5417640d38a062132041c08301a600324a3c6a304e924ce8948e4489ff002c0ef44638d061bac08b80290942040221bc7f712650cf63418437073e0cf425384a10bee13fc2319168926337c402e8df2912b132c13889128ef318143d94769840e2254140463b803643d219dc6050ed10c3e33f8778857f1a0c2a9861d000e0afc1f4833b08061214187912a838f07f48a781c6807300e44d384d509be18ea0eac05f1ddd046e08d801d0886075410a456b80b228ac84487f7098615aa48dc60703c223c2485c34102c123ae8948c8291af45ec68d48d18c0e390240fc54d0af91b0640f87f907c71b04503433b87fe1614202855307c6001c19d43e3a40e16941f147078c3a0d6438348cb871606ea461c54d21611c1e38385dc913b) (ReplayFast.packedGroup 6 0x6c87a86051c190aee021806d80ba3822021c3cd01f2006c02e835705760af4036816900ee003417b892d03ce18ec3008609132a0e942e4805b1b7e476425a84eb00850bde07c82bd06ae006c02e806d02d200340ff824b057605b440082f706220c7c050819f0a6213ec134833d093220ac8458817056a40d42b185e2867b004c692431f81f20d5c00d805d02d2016c006431180ba03e41ab801b02d200340ff869104aa095c18886b9040e0a0418f85e28623183407c834a85ef092c29883cd05ee0c4424c8013198a219c65f43118026330a17bc6090d2237b2036c16d05760af4036835703ce0bdc3048e2285ef18ec15d406d80da006c87a860d1c4209a427d8df085eb1f4448442e784d213ea036c531079a03e400d805d06ae3d147a590f50c1a182478f8f4d12024a5c0ff8f49049601b215ec2bb057a25e43c842bd803643d43028e1c8577030c02e87fa852b004c68b4271889a09a468d422d80ba378a0ffc17f03da016a061c05d1c3101b6283886680bb01742fd806c813313f44bd406d80ba25dc036408d8a6a0b24951408b943e336a044c05f0d5101b602e80cf00ba0224036808b05ea27844fc408b80da022402e808b05ea278474b801117b5022e03680890116017417a89e113361494044806d0186026402e82f513c240ec22484db03fe022c112899b00ba2784116805d207612e40109183089209c41a4893d10d61dcc859819f0da2441c2fc81f516be0232116c011182d026615d808900da017417a80988187022c19e80c31396278402e40c3879a266a04cc9e1057901b602e808905ea278434e80890116017417a89e1013201b4224903b09b646240ff8a01044a0084088907b058a0b0c736406d8132017481d84db01120bd4224808b231207fc112806d00ba0084088837e80db022c8c4822500ba40ec25c806d15ce030a04cc05d0112278417a82bb0926017404489e105ea0aec04c8e7300222f5a0ffc81d05cd0266044808b057602648c48de100ba278417a802108920444306826b0b2a106c82087cf0f9607d483082e703fe00445ff8be506222fe20ffced51e9a3d1c29a83df0de1026602e89e105ea04a2045c05d0042026421e822d0eba0e1493b85d709b60e8a044c05d004202240458e8523120444753846d00ba0dbc02f895d0c1a07fc730408b80ba0084088808a844718343058fe68117022402f808b23120a5477c8fe504463fba0d0c1a120e10a5615d805d00be02240459189052a0bdc7f3860b03050bde15d805d00be02240459189052a18340c1c4490042060a14aced31e6a3cfc111c60d03ff41c416485350343221c2c4418384e241c443688248117022402e903b0972017c15d83571e3a3dfc7c28f7b1dc209c48c48f8703061c1429a8f77160629dc14a8f82811307fc8c480890116088c0d0805d207612e402f846d06de0bdc2808ecf1cd618341d0c2c70a6a253217bc26905ee3fcc76142f78c1a0bda111c05d004204448c481ff00be088c1d083a98c1a182c81943a18446022c1339189085a07fa111c1ff00ba40ec25c805f0446183436182c31b95088e0ff808b2312022402e903b0972088a0c1c05d2076136c2688983089200848a083a10b160a240c1800700520db42eb840b13a5088e133907b1fe621ac16187ee811701740108111231202240ff805d207612e415d822300be017481d802101163b747ba8f5f0c161b1c8a087b50b1641842f9836c8117165402f826b08361ad44a84089a31207fc02e903b09b612e402f898308920aec01083570cfa41b411283ab0752013c2528469011602240fa81390c6a21248598753031609a44eb8ece87530aec0ff918900be0d5c33e906d044a0eac1d4805d08da0dbc2e5907120d21b142808eb51d9e39ac4878eca8d8b09a48bd88771cd9172e02f822506fd10b68358ff305863c6a1bfc26720d63fcc161837f0e550eae1d4805d004204446d486c70b2a45d2188c3ef0de10bde134907b05860bda111c05f1d0239ec73b8e7f0c1a25c20ffc05d0042044402e903b0972017c15d918903fe088c1888e891d223a4c746888b04d22c0a188c2bb00be017481d84b9050e46240ff8223130610b426d84d10042099c18891410b160a242e58eeb1f860eac3a645cb80ba2b9c03680c307571b14112431184ce0c447758fc307563ea2188cae7097201b4061831105370a6c7d1431184ce0b7c57384b900da030c15286d30b96291a152c87b1f4d088e7918f2b1cde3c9c79689a70b6507fe02e8ae7207612e402f806d06ae19f48368225054a07fc72f8e9313763a520ffc26701863bac7e187451f75030e133907b10d624f42ea8f0910821d1c3b890350186062c188822303fd0a967978e6f1da23cb41528f288f33099c7f9440d881a076c3cd45f387d61bc2249cbfd00223d2a1a5c4931bb10aee02e8021242646244f741a1a012017208fc81920d503c66c680111771017602f811f0f3203c402e8db2823f01743cc9189023e38ec3cc9189023e0ea41a5841500ba17cc3f982bb12623f9c7f08c0d1e6a3f8c0d08271144524c63cc9189023e0ea402e85f30fe60aec20a8931088e277c3018e36926332ec0078bf28be7017470387992312105402e85f304d624c24a8cf231fe63d82498d06b1c7a0b146fa48d99396385a427c68121b51eb64a88e368f33)) (q (ReplayFast.packedGroup 6 0x23321bcc2931ac906ce01291410366499458f430b861613141bc46fd82fe05f4172823502491bde16287e8864306f41da80150641149e83090892172149c91446cf858a0bda362c4c3169d03b60de80ec8d6b0fd4495425d823609743f6431784ce0c5c074469d840e186c02a82d1915e07640f482d10501198e0ed8830848705fc0be81db0485193e30189b081330d7404c442980ba10a231dc05d0f01094602e825087bf43c43d6411d81560472152c5cd07bd033e15280ce80db017403646358c0a28820fbc3c503ed006e1e2801a8c27128c4c0455d8eaa1572239c61b11310686297860b0341114e304843c86f342243fb845306f10c5e26287f70ee2422434b86670c9e11cc18b8476808f005c02387a28bf7108c82b45f9887e42c2200c05d08010f2e20283ca8be7187c3b4413d8c1204f221bc5d5099610da2edcb2b14050e561ca8cf48117287c04585cb8c1a344a1d4c1fb1a8504ae1d4812b1f5116b630c929b07ca167c4e945a39bf6180c7004071899601c420d426f898609ba21ec42308790bce33b82f28b33207c1d74595887e0e0a249c6210925100637584008b17162c66a860319b5162e30586071a450af615e8e068b13384c3058dee8ad7108c039450991a237da203c5090b4a101a2b2c5650c0a268a2b2c98f1fc5158e1fa885a854b0f1430682a48803018c4ce84050e92100444e42ed80aa0bb22a6c0570fa90f2e1e5836c8a7333b43058cc8835b082c37b81ac8a4b359c0088ba8827b108c3fe813d20ad14761c98ffe8a0f34448948d128877017c02144358f8a031c70a41b3886a22da0b9c611004e06cc202843b02e514061aa896a89d710140b544e5833e232a21dc43b12b11356307864d029b163432f411d829a0472184c4d50611138e298877889b715dc29886628657184433d82750e420cac21544d9898a175481087f709b108fe2a6823e8187091c84587cf091e418406144d9891e299489544d5803e0874909817108861d6408a85ad1309088e38282231ef513461c98d5c894b003c6474493898a41c4528881b0ac912262e485cd0961110612b86ac80a7157c02985c308822c6a1e6c0ad07990e16056838485c70b8c1b6446584fe11920e0c1c112690a2e253916113ee0a2a206c35b015a1032234c4d50511119601189e901ba283427740bb8b82168c2d580ba889314bc3bc443d93ce123c46f442d8c4215aa20fc359081b014c82743df88ca234c26c43cd89ca265a1c2c681004609fc27286ce853f10143098683053e14e42e18406827f130c202813e847f014c11f875e86ff015c176434b815e15544ab4311800e05943ea42bb880a458209fc06306da0e2c247813f06ed0ade09d889483832a3c26c4183861e2f3a0b4c9a504fe1ee2061d16b079d022600083ac80870224703801b882a07dc044804300ba006c06180c71c11030e0b488a100ba3f24306835707f617546b8818301861efa0b4c05d1c06031c41d8731117a3df200dc1f70112010c00d8357001a05a40e08385009e004c1fd8c5683830d5c00d800d1dda013c1fd8d7082d3010c0448357003600340b481c1070907de044816d1bb5070602a8dee82d33bb402a8f76818714bc15d4089882a030c02e81690186204c02180c31b960d5c00d800d009e0c441a583cd1ffe33c46c0891b2002070480281e7200e02248de41c183820d5c13486fd056e0bd46c8879d10a221c4801906903ee25a21a5c05d069605a60b48e168623030c188434b80360d5c00680550911030e20a837f0186138c1ab805d02d2006c00683fb0696013c4c643ab86ae079a1c2c04310510dfe061834b06ae01740b4802b06de004c20f434b808620a4061c4e306960e141bf835701861e541ef892507550f7e3cc8dae87570b14306859920f60fec20c91d91b150e960fe81c8870b0e141e68e1a870b0dfc1a584e306ae44a41c243a384ce10321c2c01b0c1a0d5c1fd844720e22104834886d108e0e146c589251d690e161ab82691046092c0be819f070a249434889691b110e1602e806d1a910dfe1a584e300360d5c6f88055117a003405587a50c0a111c3d3434b8086371a1a4c3f501bd0cf61028960863f0fc406f422d86ae4b1a021c415045a010c70b431182da378217bc2670a3908b60218812819f3e9c305903080db11244b74043882a010c11680cf00da18ec15ec60d1bdd0aee4a48fd280db01b4116c04306ae08b41e6903b019e12e442a8817057618ec30680130116334c348912919ae043466c42bb90aa205c1e683570c7618342fb8f8f0d2244a47c9810d1f2908b6021805d06ae08b414a82bb0c1a37da15dc357052a340415e429588f61fb2116c04302da0bdc02e80cf05760a541168311135a0af4161831f03c21cca18fc93b19210c4602e887f0fa2004c46b8cd085ef017406782bb06ae3d0c8058f8d058641ec8078cf3254644a42ed42bd80ba37da15dc60d0c0a3eba021c0f900360d5c02182bb057a0bdc063800d03fe0c440f390f50c12384a188c24b00360f3487a860906220c7c24c882b0026205441e8ceb220a339218fc01319d10c463488e1285ef0af415d804300360d5c87a82f70c12079c7e942f780863f441ab82bd057635c40b68f31079a3f2c29880f90036017487a83fb0c123ddc7e98901252e07fc7e7824b11b6219a15ec2bb0086) (q (ReplayFast.packedGroup 6 0x391c57c8afd1b7e0c5c6a241a180ae0d2a08ac2c50d9e0e940e481f5022a18ac6dc411580ae313c2218171002a04543d8411d809201a435481a1023a38f46eb919305860fcc72382f71cb636fc1e683650d7a446a08ec0490d521b3c0e08d0108da012408e87df0b8907066808dcb09ee37320d0c355026a06840e081b581f20d54492894b1b7e08dc45541a1858a0e940d08c4d1a7218ac69f84f71a7625d483d8d4283431b3c07c894b0fbe13dc41a41359c620b1436783a51b62249469b411d9bae0b14305880912ea41ec6ea41118c3205c439f836509f101b605785c4809301a421d806d0c1a180414180490222068470d8e1706b244a4710811d1b8e22c48bd898d0f9205c42f285531c31047637280570ed23862036cd010222371c08881a100da0d8c0d0811100d206d412582cf03b645f415a81351a6a16fc08e41b582fa486412181b5131a0c4c09a406d85d201b41b1c4471b5d0ba617f82cf90f2047639a8e2080db05fc121898d009e0b3c08e4049850601a40de921104c60bc40d081110c2e060c036915d107e0014269890505d227c402484190da20e2c1ba87f51c4221b420742839c2a04460d08989002604443068283102631f41ac9129190628443fd86e50aa631b40b888b113190a0e0888607034201a40de826303fa1e92088c0131312068403482830c2e0d8c1b2850302210d8e3fd8c7d14221cd4641428380d20bc413181db049617c403481bd2422098c17881810c2e46240c1806d2332457441f8359000a134c022890505d20d0c4f8851f00921a6c14183b70e7624742258945105107f641f8182823b0c1408e40fd81fa0efa0d0c1fd03421e54034860b058a0e94088c98d002a04446808c6c83fb068403480130f2a182c16283a5131a0054088862b1b8e1e941f989751c4106860d081fd18e9045608a809083fb01a43fd8795018e182c16283a5131a0d8c3d888128343004c3ca860b058a386436783a503921e9c4c681f502ae068470b406d80da060e0de82f104c6484426b8259055a03ba036c1bd05e21b8c90889f101de07ca034c9ed020e2f04034918900d2041c4738b8b1796136c5e3806d00be2f22036c4db178e18348c98bbd03062eec1d181fd00da2e8a0c1c355124a2e8c2df891b0306270a26dc35509cd01a6083806917810d2e44d834b026f02bc09b4069820e136c5c58bd50c160b1436786b7074a22343c2906117460074088840d177a2f2429a80690de1136e08388e706aa2f2c5ea860b058a1b3c35b83a5039222348309089174607d44928157177a136c5e446b78c161ed2356c00f18f5041e4f686ad00be041a356c1070ee6239c356800f18f20fec62646ad80ba0d5c0078c7918f618348c98c6d088e24944464107820e27b2203c2bf080e20ca2fac405133a018c1b684b10b921c9c1e0866d005917b61fd8d42820f041c4738355001e31dc89489b70482462463d45cba25236f209bc61300ae155437e84d7026e098409242a587f634ca0e0cd4507f638f2083c9ed020e1dca0afc443042a05c415281c0820f239c0af810704da003c6408c8518fe0b143c785ed0a4205c4626426d880a26741e5806306da0f042b48432820f239c1aa815f020e08940078c79088e0fec680888d189a2494404410786aa003c6408aab18ee172c6428c7907f61b3c626888d124a31b408383f318f625d44e1415f82be1a440af89ed04da1dca28dc0ab051913d620584ab06d909b6473805f001e172c02e8357190a31ec63c82c50d9e464c1d2888d18da2494626415f93da057c47386b704da0d540078c7718f6139e1208441a252270a136c67b094e17148b0912b015a0afc47e8461254a104c39184710b8e1a9c27a86e30781057e0af8772846f139c074409782b6025c353415f91ce1adc0c087790cfa115c19384a70b8a458489580af015a056c1c584610d5a1104353824b0a360f0437185f521ce05ec30081db046e134c3e985f106861cbc0af826d1ab2351c21c8d528ef3239c35b87790f02181c0078c85058a1b3c1d281c9111a31340fa81568f23319c1208c5e8f03003c68b8d03048215bc6904779844a003c6428c7b09ee31e235bc6b713d919be39d866e8df71704287856108e11ade35b86fb11cd1dce0078c708df704c4308800f18ee31ec12087c113851ade0078c7111ce0d54642860b058a1b3c1d2888d189a249430787c118da0fcc4db440f84d21ada07ec40f01f91aa6305860d1c79172e30585ca8bef38043048df48bb318641b2404582f648444828044897717dc3548f8a88bf258c744435383b60d4a168c055040e0b42052c2050502055405242cb80aa07ac1659200814b01442ec88a308be029224bcfc10c063ee21afc42309360d7c8ce446f87121ba4077433d85f60cf20a3c38f0c0a4af40a3846f14ed0f3e66680131f110bf630b873d0df60eec32241078a6226f48c882c310aa46b43c290610392041c25d8497211a0bf41e7476985ea1a3a3afcf9d0c1a40723aecc2b001e340a3acc00f1a0d1d5642484bf05ea3652384c60d065b21243a987e9056a0acc0fa8617207e212c0f083f520ba24bc19686310a42106438586610a2e1c2211fc5c1047d0c2e133830a8e9b18140fd47498a6241d23a3c3bb11d91cce378885f0acd1cc662d8d931aa61ad46cb472b8a1e0f02382c8bf132a) (ReplayFast.packedGroup 6 0x118495280ad08261304018401b8306006c0348049082a27fa00dc01b05c201241e1823918e63814704835922523844009813f1c050f0e00d82e1009201a44ff81c108010b8602489ff00360b8402f8e0485c33834303801b05c201a4639840703c2382447881fb09fe1ec469942e186de38343038e13097e34cc81f904300d231cc11c914b05c21fa2196c32d23410ede70487b31b89077e06481de865b0d3421083c2854b0b14112c60d0b1d006e00d8183809237ba00dc01b0092381a00dc183003601a20c1c2250092060c03442258092381411282a5065a01a4024860d1c1e17543fb9089076e38240098e0306aa0f8c0ef43b792ea0ba423183798026380a174ce110ba6215c6d641838306382a152c225047201a402489ff0c1a384c152914b05d23712196c04918e508960248def009227fc024856500d20894703835506f20cb4706437999ce44a467584bf0192005462b4225844a01244ff422580d2010c112846d009208e46f74225876e01247be8069008608940248f7b1ef233247c38f8106f21ad48a58ee0876f01a402183b7047101ae211806a876f07041128049097e21244208753108e34cc8a583b71c26381c70686b510110ede6768ce519c2339c650892b093e089a1d9c00f18f10ea61d48d3687470e8c63f40ed81da03a2190c6ad179503a619080e886e3175471988e11a75085600783b318f1057e95d80f706e20db2029c61902be05c410a81570afe2374029439f978e0b8e0078c76851f0b8c1b441b78cea06dc93a41518a66372a043c151010d041620586a481e710a41cf80f322d2280c2c281e3051e104a033c06702090ece3d98c6c874b0df463c43a3801e2f3a11ac17f046a05f21d0c2e506020d8a1cac24f0ab50df60078bc886eb150447e836c86c70df490f836c86970c5c640402f97aa00bc5e7433787ea127481f905d10a6410c2224317801e2f4217bcc611282319a174d03f1256410c1f5822703b61a92167c9dd17410a1e3b98bc085070e545ca424385020eec3504239809201a44ff8239048614e466f8283097e315a141cce313fe13640fd8c8b19d60dfc08842439c0a16247098243097e34ca121ce090f620594706862b09b20b243894239809227fc1118e131c0e13dc70442379902004c70f41fd847e071a08bcc7700263852024c0690876012403481c9038237cc08b823703fa101c20085a283fb0d546fb82411bfe08e430181fd1bf508de08b804900d207240e0823708da068420384011b8638046fd82c720f624ec6ff88931b5617141e688f31bf908de6f981c906aa37dc1208dff046e08e68948e00846f37dc2238dab06fe289c6e141fd9bee0c4444d840500c6000402b836d1b46370c24784b9098a0b1c2998425121a36ac125813923ee05f208bc0491be601a40e481c103fa0d540c085f707be37d46fc86eb225237fc13482411bee118c09881171b560a1c6fe895f09961b4c3ad8a5707920cdc52c41fd809201a40e4835503fa08dc11c844d04d20fe211ccdf5047237ec1fa8447089a41746d582690a420f346ff423988c6111c6d5423783fa01246f98069039208dc6678cdb04720e8464f4239a2960a4c62a42379bea380411b8dc3137637fc4ba86b51bf508de8a582931a6107f60248df3039207f41aa8df704821dfa0fec049039237dc6fa84f71c0107263d58c70838f0db489583b3070507064be81bd05e2098c1da914d09ae134c351823882d726a41c1411d837a0bc41319211008a24141558636822b06f40fe826281d306f41788263076a16e48a69195131501fe00b851a809301a421d8049022a0474203807f0c0e03a40b581c10482373472088b102ca34ea0e0cdc91c5622c40b28d3682d7101c2758e2b04821422074c07f0c0e01a40248115023a101c1aa8933026a03a40da82c306aa44a4729899d080a018c0b283111b4616646a184b9098a093c39388f51b7a259c0df825b0832076c9348139038d03a6203835502ce0dfc20c80e880ff01a40248115023a101c03f816b04d221e40ed90af058637241208dcc82d701a40248115023a070403fc40702d6059c2ac837f00ae0ffc2018419039209a443c81db04e642bc15a8121024a16ac001828900fe26a20e4c355026a03a649985cb0d7e03a209ad1291c5d047608a804906aa01a408e81c90c0e183471b8e250e96372c12082c3026a132c36141c9823a045402483ed03830d5468081b5a252375208ec11500920d54034811d0c0e183471b86eb1c4a1d2c120813501d21fdc04e838b22560da4719873b09e104d671984631b65047622380690092045409a81b507da452c2ab811d07f638ec1e68db2836b06d412085bf1072252c69d41b586aa0a5c6de8e3b124a17b209ac135088e36c209ac355124a0d548948754823b34e46958297002e118c6a180c91a7d04560248069023a045409a86010c16181c7188e5512fa10042028e4706da1b5c72d856f07fa10cc32883e0826b045408e804900d204d46eb82c30ece0bdc0e48d451b7e07d420681c0826b0b1436788fb074a07240de81f5036a31ac09a8c4c836b06d42368401046e1ec43158d3e846f18ac42141b59a0206d20e0c7b102ae02c20dacda702ae34b209ac40d02ad045608e804900d2015c44d81a1022a182c3038e54822b015c44d837f078a0d5409a8115036a))))) (q (q (q (ReplayFast.packedGroup 6 0x11c00d89ff061603fc063812d002e08ca07fc01b008e020c4ff830b085a0d647108daf00fe371c3c991291c4500ee03c8047003600ec2e887a4814f20b46dc403b80f2011c00d80a70246076c07f801b00f2011c01d822081ff006c09a83eb01fe14840888e2307ee321209ac0b90f29048e35c852d234a486c47241118c061c3481f90c70de5029e03c808391ce011e00d862100b20d3c1ff80831c1e029c72187690616395c6dd834b06fe07f402340a799020d3c05383168107006c1a881e903d60d3c20180591136020c09a8e0d04820c2c7298db90746044439b8739055e0a02088c37f08da0ffc3108059008f044439f8123008e071a09ac08300360d3c1a881db07d602e409a818304820c2c0b5835903fa172a0c3c35103d207ac1a7840300b2226c3d8823f01620abc19e416b869e0ffc02c86211cb636fc1bf801702221cfc091816a830711b40768e131c16006c3d78dc506b207f4894825d1b5a174c70889171a6504d600d8359069e0fac1a881db010627b412080b913be23ac1ac9129001e2f4a041c01b069e016444d8083026a029c7204135810604d40c18e3f01db06f413183b501da0ab42fe41838106006c1a783eb06a2076c05c81351c8e1ebc6e6835903fa44a46da825d1c8a0adc69d41358036044e1a780a7879202561ff84f1038d020e00d805911360e8c00d834f06a2076c1f580b90642101c4ef407980f208dc04180791c5a38e4707801b06aa025472182411cae029c7288295238e35042298e58814f01e47168083012a390c70783671c71025671c8e0f00360254728812f117a42ac1258dd30a860b8472c409586aa383c00d8605088e0a4c6dd8d41015a060a041c34b00f3020c03c81170202006c04a87a503da185490e817f04b20c0c17c86450ca6074a04ac46d0966006c31186050822175483089ff088e025463a8daf07ea15ac03985771a6a10644398dc6812b1814063849907de0d7c4598183131901e60418079012a389470283550036029c71581ed117a37243d98879026a2202053c6051c0a006c3d984471b920bb46d84095810611b403c8095014e044c71b40a79c0e0d5400d86b903da11ec30a82ef0dd6028445e829509f60984053825b04ce074c4d48db30bb61bd2089ce07048238ec1aa801b225238f41fc879309b2372c1768db2812b006c04a836704820d54236801b0d72186c0898609081e07b423d82ef025e25f437580a1117a0a5427d8261243a067c053825b04ce074c12c89a903ea0c0c50181870c8a0e2c59587970cc21bd441b85eb1b6d044e120801b09b21ecc14985d509ee1fdc089841910dd0d9e12083550036181426c87b305261754830833b00e613dc14bc41902270d5408983a922523512089c61b06aa01443148217002a060c902809103ba0c74089829705b90cee635876f07e502561aa80951c1a22f414a8dc51a6614c44918423213e384c0f38e10812b11b430284d9076e0bb46d64083810631dc08b8e271c0a389400d80951c5607b43be868110f238ba04ace271c0a181483a84470a4236c41e683ed1c5d020e03c8083012a04064098e16812b27fc04a82210036186c1b281010f4207b443c82e980263882080c01b18fe0b9c64140b78a16388204ac9ff0a3241a430285d520c22124859844700360f1c110861b06b60d94710833b06cd020e03c801b016e38cc70380831c6e07b44ba88791c75020e00d8e33012a38d430d83651c761b4c703826912be188c1aa86b90302113443c83f903d6020c0188dcb0946128417487ed1a720adc6d981010b8626fc157c0eb055d0ba63a8886308fa42da05bc07905d2006c30d8355016e07b40508261033e074c0fa90bf0c12006c0f6861b10f20dc44998e4686e30d948558e5a816f0dc400d8e41012a392430d83651ca61b4c134895f06aa1ae40c0844d10f218240f58e55010600c46e880b71a7e108c15b89651b7212e400b8689243226fa05bc6d30c360d9435c80510fda17cc05688430ea211f490c84bd099602dc489437186aa006c30284470a320a4c83483af0036186c302884921660a4c1aa83c706ce0d9489483711c8e1fb435a87de86cf350c41387ec85d301e400d8e09012a382c1b38e0d0efa42ac3408e130c120ba21b3c01b00f2025470583550c0a213c174c35500360ba40568883052634ca03cc079073e239c1d289ed0482006c1b383fb001e0ff2207ce552252394a1fec355179e2f4c09788bd03ce150c1258bbd05c22f521fdc3550c0a111c3d9829307c7003c477436786aa320c8948c8508a618242978c4d20e2203423a407986ce05fc90e825906060604210817b2342067c130801b0c3618a40e981f5102201e47028e2710f20d947174079830e1e7c3b183e31c6e2f3c63f8d3f084601e21f1d0bf0c0a251c1fc43af98d631343ed888286cf006c0f681db06ce0e8c190801b0c360d948c483af07c60fe6302880e87c741c48348841206a0f8a1f9c88318990f8e00783c719050ebe5e48b8b10622f521b3ce071c1a382463988312312384a157c1b9075e11420fec05906a207a40f585f3069e100c00b80eb037249cc228836703f905e6157817883fb07f408d43c98a8e17e21e1c8e70086045a170c3eb0e65025617881bd04c60ed402681eb012a11420c1c8830fda2232018c68300ba44ac1b6802911fa) (ReplayFast.packedGroup 6 0x1532016c9c71bb200b43038de6805b025402f83591bb2182c0168d910ade3d347ac813f1ee900b66ee8157080a02541ac8dd90c1600b45ff86d7028500b6236860b0c0237b4202836906da26742cc8727020e1944016415780be377a04acdd90c0e182c30080951bc605ac44c81571ee60a7c7a4415782ae05ae7a384071edd055e343815717fe3d341e5840082af0a7c6ee40959bc637648c4860b012905462ec8dea828f10142dc8400828744a45fe413da2620eec0bd817f04ae28ba097d131041604ba09ac4f50dba009c8a0839d051216944c9412f84360eec4e08280825b13340d5920d023605f490881b703e5046e0d5817d06aa41b40b780ef248a1a64374411784ea12ac39084a90cdd045621f80570a9e4a6a088cf3f1e3a0804769410789621e8c12783e08203241c45c817a81ff1adc297852681eb2f5c4928be4816f0a6c30680a78536182c81340958026331a00ac2170c521c1c08d844302e2055c00a88d4811b005c041c9c71bb901ee0a5865d216101a60078bf48093017469d4047843e0c74451401b8a5e054200bc04700361744024801b008e005c03480f513fd005e0248def00f6005c11c867b099a006a03dc0470036005c15d89fe808f011c02f801a808f011c00b807b0076006c02480590c420ca409140478ffe011a03dc9cb008f006c00b807b008e18840418e031c2a388421688991c31020e00d8017008e01ec0414047811a01ec00d8017009237bc7068e051c06384430381c1008e04b2046c07b11ce006c03480170107020c33d835103d607a41a7840307fe01642f98255232e0ac435584a9085615b4461408386a2188402c808323320ca2041c0590b5a10fc257407b802e15bc00d4079840a0242035c00f19bd019e1a8862100b200ec1944047807619f48b084a7080e02540ad85470d4e11c426e877a8037011c7038049003613ec1348e3b0202006c30a87c1002d011e023805d0302005c021801b00d20444053806710c20b9c05b406798e63824701831f1c25011e0238117002e019c00d8047014e22ec028806b04422634491879480d7006c0338047002e029c00b867d1176014423d898d027a1e52023c01b00ce07b4023801710f201ac07982f1138501ae033801b002e04bc12b824b03da487445e8047030203f4375824300f2150c1f5808d002e006c0c080fd0dd607b490e812f04ae090c03c887900d501e6169832a80d70d5403586090e2a396a035c8bb00a211ec2e2806b1a86391421e8e5a80d70d5438a40678092011e00d80171c0a011c4ff847b06aa171445e88bb1c12371402885311a66108c84f87151c21011e00d80171bde01a4023860f022a226411c404798e60de400b8e0500d200ec15e8def18e6006c1aa86eb0e2a38440238e090472130c33d872104ea0cac5a781851b8a095c16a8242808f006c00b85c5026201ec44b8e130f0e1d4c164853500ce089a00dc01b18f2011c021837c808f006c71281010036381c02483550036381c00b8473258e38cc1208e3a8037006c0218047074601ac024805d002e003c190834917aa19ec8ac406b8c0a005c5c5810710920bd41168c828037006c3d2801b00d6045c023808307ea011c03c808381fe0124302801718ea31ec400808318d903fe07f83f501fe01e600980490c0a005c70c905d10b6239c2988d35007601e46e340ff98ea31f40a38c7a80d7006c08b804706b601ac0248605002e4b1c1f682e880d701241ad846d0c0a31d41cc8447075d006e023801706aa006c715804908e6390412092c71ca5006e0358605008e012400d8e2718ee111c3d98db11b92003c1768bc68037011c024806b00360fd407f813504820fd402486050692216c8cf84470f660a5a09ac0490c0a0d5400b92c707da391207fc321009218141aa885b088e1ecc1f1833a811b37243998e3080d7011c0248473002d011e4ff806b008e3812035c0ff1c22383400b806b08e61d34704406b81fe38446398e0d0c0a005c6f7806900d634cc046812d83f63822046cc731c1a452c2538dc50062023470940ff802e0d549638e0d025a03fc702412d9bde31cc00b806b00d234cc8a88e13011a0d246e2914b1c11044617783ad01f903fe021806881fb07b405088bd02fe468411e8257068608c40a182dd0bc503ce38a80091175029e0f6827501fa11ec0f681c30a7a1aec1df40838c36466416582d080f7202c3fc80170cfa0a2a03cc88903d61a7200dc355002e4b1c00d403b8372465a00dc60506aa09c412084470f660a4c64c8caf124a1e4200bc01700be005c1b783c300f2005c021801b030200ec1d14079802e0dbc1e1801700860e9400b807900f6010c1ab801b0c0a1ecc22380a7111a0094041800c814f015410a8bbc81071ecc20e80ab042901ee00b805d00860c8203cc017008f010c4f6403b83da010c02e80f3025e0cb40bd4017803601e400b8047007611b400b8e0500f2006c04180a71c2a10d403d882d1b61029e00d80790106048c0ed80171c0a00ec2368e2d06b206041a780ed07d602e47148e310f5e37240c381fd225234dc6d88777122e38ba041c017073d00ee00b8079003600ec023c5d11c5500ee00d80171c4e38b403c8117069e0d4420383eb03b602e4718401780f2011c11b8079008e006c01d80830ba2005c70e8e0d00f6031c05340178106)) (q (ReplayFast.packedGroup 6 0x37dc01681d900223e3a03dc07b00021254002835903ce07fc067c039005a00ac008800f13c609243398283058601c203dc005005a00ac175840500f5018e031860b13ba00b2031c2071be6081c030802d00c6003c64f4063840e06dc030830906b20014836802d00c6226c07d4063805a000424a8063019e003c29c40cf807203f466d866919123154462807119a21a0466c4063800a00b41c583910726018c7c740a7836e081c002802d07160e441c984bb014e06ac0b7408b8072117a030c08b00c2058205bc3910a39022e030808b231200140db8207007200b447b822312ea2644095811b019e02dc0c2845e81170184103802d0116018471981b7000a01840168601022e123c13a81070297052c0078cfc82971bbc703802d06aa00e400785071a1e323c0c28d0c822f059c0db800506aa079c030802d0c02041c08b814b072638d20b3c1b7000a0d540f38061007200b43008107022e052c3dd84a48297081c01c8eb91faa406c3af8943029501ee1b4836d0a2a0014016802b0c021934083807b0781018600280571136081c1078061005a03ee008802d00561d5c305838080c30d64002802d0dca059c07d841903ce01840088e19005a00e4015800f049219cc67c826b124101860308e14841f00b401589e2836f081c00b8dd9002e00b430589c9036e00b400b802b066207fe002829f03fd081e10381bd041700140f682ef092205fc2d885490c79081e2e8800482f3031c4494161805a00ac46c40bb8bde058201cc005017600b40158017007218343db877303820b342d84145a25237aa01cc03901ef0ecc01640bb802e02ec01c89ce8177001401c802d038207c40bf82f90b62022e007808a80f7001430084670cb1014e49480f680730014016802b007201ec202836d133a0da402f817907820f2c01c807b000a014c202836d06d205e40038001005a00ac300842b01760dcc0a24179800a101430085c90b8615a422d8999057625ca0a2c66b07c1023e0e0906d03e2023a029c039005a00ac0a2801d081a014a0a2c005005a00ac3ea88e681af035c0708695055605e201cc005028a00e403d81bf0e52070601191390bc20a0413b81c0840b49b43c54039805a005c0158145007207fc19841c78e6a16da01cc0050aa61a0c056803922be122c1bd843f086215d4328864a828b00140a28683134105160a28001000a071c0ab81f10381080e6aa8d531aae1b246ac41c7838e07fe002802d0056017c8a885f4838f00b40158017066105160a2800483831784517819a830f18343b9414ba03218347cd40bf802e02fc0164145913601ea094c2a109e501ee312802c800b052c002812900f605120a5c0170252001430081c7022b052c08a81868297016410882030296490416e4129805a003c094860718fd04a6094812d802e3762094c1290d0e07040d5817b09ae05f2094c1c1000a0d64016802b0c0207fc24b8869025a04a20ffc601119e0d64016915d0cfe04b40088f92838300140e0805f1be507060e0802d001e162a0e0c1c101fa334a0e0c1c103a301846f841c18382074401191891bee18040028359221600b48a88911033e07640fec00f19b107661c986cb001e335a0e8c02d0726462400280170c023c940308f1f16623cac2178f2d098614dc3fa886d1595070601681c1001e334a0e0cdab005a0e4c300800506b243e40078cd7199210bc3f28cd8830b0e4c3f24005800a0f7a030c011005900160c28601000a01840dbc01701fa32ea030c18500c206da07ec00f005901863008005842203f440181d9000a018207ec2110922000438e890303020a040f581d2805b070400b80fd139e180401680fd0422074400080550ae6240c31e871d145e07ac0e988210a51074601682110c02200c0a480230652070e0d3913111f21bfc0cb41c18382005c0e180fd038f379c3018dec838700b402c80fd0c0212440e181490422061c0a585c3087e074417941c380b21f620e0c5d10059061e02c81490422490419488f90e8506161fc8e370c1239520c1c185092206042b8417189220d440b882fb0ae105c60d38910828706a40b882c102fa083c15081ae81fb03f4016860106b2177403dc7030e0201ea07ec0fd030600b40a18187037b005c6f04187837202840db414381fa060c00b802d17e618145fc81ed243903f60c1802d01fa061c0a141b7802e18146f341878c0207b42f182070e52040e329864481fb00b40c086b9030600b4166818103d2061c00482d705a60ad408180170c022fcc5f7860517f207fc3a386712252092c5fb80fd0c8a2ff41238bfb0e161f1c41e8692830f22b40164183805a18042488183030e06041e84187805a06160d3821124e2065a0c1c02d0002060c0d38572830700b40008601092206040c181d303d6240c1404183842200b20c0c2cd130d05c612f82c0820700b4081802d111207b40a1c0171bce18146f0402d802e050c0168bc10c0e2f3a016c22f0059050e0a1802d0612133402f8171080a0db444d899d0a9a000405485c90b8615f423f87010abd05c6016822f0daa2f120b5c25f04b1059602f826c828700b40a1860d045e2f02083c8cf0cfe041a0abc30d04f60eea0a1c02d045e2f2209fc5e10fae06cc0d3840b0e4e0eec3244107919e06ac33d80ef248a11ba016cdd90c1a00b46f0409582ca) (q (ReplayFast.packedGroup 6 0xafc0988030839b0b1c0e642559bc20fc465e4253802e3cca121c6170cbd040e14f81028483093c2a8423f844e34ba11ec75301f50016002891482eb00140ba4239800a419a11bc0050bf508ce00284d08463001419b422d800a464a113c005052508960028596818700140614223800a3aa2110c005127d087e0028252842b00143d9420f800a45d2069c00501a5082e002862c840f00144a041ff800a28ea0fec005108907ee00285b28267001409941ef800a1a7a0ecc0051181074600288de828300140a041c5800a07120e6c0051365072e002908c838700144de41bb800a34020dbc005105d06ce0028918835b00147844197800a45e20c3c00520b90616002849a82cf00148574161800a41c20a7c005207d052e0028b2c825700143184127800a18ca08fc0050df1045e00281cc820f00140e54059800a01642494103828e0aec02e826c81fb001426c40fb800a212207bc61f166103c60028d5c81df08a409340e7800a0d7a06ac0050e1d033e0028436816f492c2f4863a814f0e3432d40a1800a1c9204bc02301c203740a7892902be01aa024c6df02ee192a016c0a71a6e012401681ab033e08bc3078ba31a7a00141c9869f08322ce40674049805a069c10d83bb02fe00b40d3821b0776183c5178303020500b60029211045e00b42ef80d5009205ec0ed81ed03de09e40cd82db0002000c0be824b0452160c4f682870be223ec6ad402d81aa0124307802d119e06b40778389248a1ba41dd80e7050100b606a80a7009208bc05b864d02fa05ec09e80a12422244412583bb1a8205940e083630002000c0e182db0d0a03c407b802d091e0db4895848708121caa016c00505ee00b404b40f788fe1204127836d2256157420486d881e3160c092854b0b21035610d8325032d033e002919a814f02dc3eb819f026a1b741c585ff0c1e2174013805d00921a14382840b1a7a0db405f8307108e32a204ec6850e0a102c35287410775022e1ab81b30816023a024c0050c1e041c8c4822f011635d46ce8bb1009234dc39a83931b4202746c191511a820614460903f1a96067c82180a68093022c02440b98dba13943eb408b8c1e041c04583610756350405b86dd0fae0e2c0cf80b9017f001442040b9908e350c0dd8d3c81171cd405c8d370c1e041c117808b1396362a045c00501162eb448a8bb28117001404587a8817334dc117835503ce18440838d431a7a001426184d1174502de11784ac813b00146d086cd1b3a0e3c4209047013a352c002903f20862734053c005004602840bd8d6d03b6055c19c81ca812f003c5db407b800a07ea03bc005093901b600285d480ab01b402a80771a8202e403d82a50a4901ee02a80be80db253c02ac06d00aa34ca036c005002e34bc03d83c52312353c6ad80631a82127481f80a710a6201462880730c5e10643f34055815e005c697835b00da008c0068055012d01b6002806d015e17146a091891082411c44680cf091e02dc6a240cfa25600a41c58681013a270a036c0cf1a8201b403140cf80ba35cc8c48d97019e0a946b440cf80ba46246cb862306b6033c2eb873118b602bc02a883106a60032067c05d2312365c3118731016e02bc06a40bf800a02e4386849d10a6005c697807b082e015405f8bad0c6a076c0a440bf8022099205cd18901e102de2de824b02fe198c6264097a31235146988097058a089469c40a780f646246a68dcb054a356a04bc07b095a0684696407b812e001407c8d3300f6029c30c806320e241a46a082c70ace1e3c125852107ce0fac87f80b8814f029c69c407b800a000469980a72312005c697807b1b360b1c08f906b0ed635aa03dc0050002005c6978d33016e094c03d40b780b2005c6978d33000a0004129800f045e2ea2053d189014e35f435a8c56814f03e404b8535058e018c3c78d40812f46246a2407b80b2315203bc063015e01da031c0171a5e19f48c4805d00c6001c001849500f626342539161225611841e085c703c61bec44d809681170e441c98d8480f7005c1178d2e80ef171425640638b8a28142e28005002e34bc8c48d351a8a34b41639071002241a45d1824704961c7a030c26b0ed900e61178384805b00144a08d3c80374af4002c005003600b405f81ed00c100b601c820b003700b40c3801a80c3487424881810b6100e6016801b0c12005c4e4401b81ee017c1038005005a01840318dcb007223dc111808b014e01dc038812b12ea290c84d801b0cad01de16182c71f5500e603d807700c606dc01c8005005a18040838d91016e00447558ff11f8e40147ff8185200502de031807b000a06dc6c88601020e052c016407b80ee00140db807b04961cf4035407b805a00440db8063096e0d5401c802d1d563fc47e39005016e10e203bc063000a00b401581e706aa2362035c17d02fe07c4517406380c206dc103806300ee01ac03d80fb000a226c1ac81e70c02041c06740fb805a001444d802b05d501ee002807711360742035c00500ee226c1e78005113600b401582eb0612001444d8039005a00ac035824880ef01ec0028039215607fc370406b805a01ac016800506b2079c16180fb00ee03f420d87c92222003c51289f481fb07fc7fc40fb800a00b4008800f19fe0a7c677407b80f6000424a800506b2079c01681ff23123644488819f03fa) (ReplayFast.packedGroup 6 0xc24a80070382200c53c9211033e06ec4d5826d10f9034e05680030156001c5f6880303763012066ca29010e033410a81dc819b021c0698a2900ca29e410a841d038248440cf836f0006125405580070406484c0668204818b000c0d4810b242a01143e980c5032905e6514889f010e01ec70841439f8a05b44f14087810e08bc4f14087828607140438178828708040a188e6840337c40e2c1bb045e019405582ea82b71d4c3e8814a823f026c0fa811f20aa080208fc533023d019603281c4810f050c4e5406580ca0934043846d0062056c11d8e9b1d0a1f84454845d23123a9a11dc24d1b56021c23681bb0fbd056e043846d049a056c0328ebf1d421f8c2648e8e810f005c126815b00ca000c13a8271010e238c74540878506093403280871d1206ec41a4087850609340ad828b1d1e08b437640218dba0e6c05387d700060e8411d80210242021c04285b48517093414584e311090a2e1388275000603243848c98850709c413a824d02b601940018e9b1d423a140648ea484e3056c0328271049a01941418e8b05163af2141c24d00ca0a0c74487171d8509d61268065145209d473b8e791ce23a0c07f8e6e84eb09d41478003049a019474484e11d850a3e13a824d05063a2c145c2a51d910a0e3c48dbe84eb056c03282719d363a8474e84491d4d09a61d08375118d093600b89d91b5109262d585a72231029e36e839b073a093c053424181de00c4058409d8006002c8368911034e017409a809c82b7001c45d815b048208bc4464241802e01946f08e711cde3a0c07f888e82b703bc8c480b080cb01940e28007002e226c73e8c95045e0922032c1c50482000c003862304d2093424a8903045e24440d38a2f0ef6019464b800f17c1019630c832f00ca454412b815b0b5a1abc21f842a84d3093402f82410006125448189d9045e16d448881f5033e36c413480fb19323a4c3a982b284d303ec3a9826919262e34136c39303b109a6159833284cb1ddc3a2424d802e36a2124c00f17bd09060e2824112ea0c42120c5d9002e0714005912900be15bc124824d1ce23a74645822f001e0902126c1c5000e186419783eb00060934117826509c2326a132c00309c2003c5f1426380061382126ce831bd239f464381278e1a078437b90c1024d09266d48619022a08bc1d341c5838a092400b8e72849308bc12441c5838a0932130ce9d00ba3a620e2ca1d1122004c50e87da827f04fc0ce41c383b604fa0d1c4c3034621540e28d2f03863c7c02884fd11763d1a110c5310441097e02f8de084bb07dc1984245938627b4112888c8483302c07e8bda8453005c6ed41e7802e079c0a9421d9e6e031c79841e7845e03bc473415381de020a010c02100ba0d5c0a984cf017906165f88013172104fe0a781f52086041a099c25b035903d620c818481df42ac0164097802e0d545fa80fd01e900b601680970262005c07783eb09d637841aa813f2252071c1aa8da91bd624940998d2e838f005c6f1413f802e03f46f141259bb637ac0378de481df03bc04b802d002e0d5430880f906da0da428a824122a241b4894828f0a82191c27685870c92190c33683c1024a252c49286db0262368c43a4131802e377a092c70302421cf4345822907760494075830d13d503be2e4840922a20a3a04bc02d09d6010c045c0170f6d00b61aa861103ce193401680270fae04fc0d38260805b08bc1cf835503ce022c8a8848901de13ac2a0873d00d6071c247822f005a096c09880ab012d04c6125822f13da0c844e186b3111903be1178355003e179c492821d015216d49168086805b08bc1aa81e7005a1cf4035824b044e381c12e82450fa21ab436089c2811708bc1aa81e722a2046c27580ef124a07042f0808b005a4844035819f0496097c09883b304b9097e12f81d105c5097e0e88bc681df097c0d281a7062619341aa81e701de098617e873d0ca616d2077c0010006007c38080ee84bf0db4204912b045e0d540f3811b0c9a3cec48887d72422000400183c10e7a17040b187030b05097612e822700f630ca12ec227186d01de03b8837017107ee67581d919c9073619f832309dd021e0278219010d05d612c871e8263407480d8175203104460098ddc80df132c0fd4063844e3782018c05d08ae129c03191610062005c895850f04ba376a018d16100de018c25c8473006219f4253845700ba171489580af0a1e44ac1c583eb002e09746f081111da23b5c1bb87f70d6d044629a813080df186444c4063894e11c41b6806f094e0db4238857f00621bbc1cb80af22e6115c02e86fb00c6005c12e8de080c70e5c057917300621bbc253867d06da11c42bf86fb07d61484239845700ba018c098801704ba044476841318de207344034111a172418435b4063872e02bc8b980310dde129c1b684710afe1bec22b805d002e018c12e8ed280c700c42398397015a02bc253836d07d6005c23886ef0afe15842d091730df614841e9832708ae0174378880710161e0c3a9825d1e3a39c408882c903ea26e404880628063171409884a708ae01748959161006209762308495045e0f02018c4a7225602bc12e80310b8e1bea12ec131006219f425384570576184c44c912b22c211841eb84850a1e0a2426e815b092a26ba098c017006237b2037c3d7113100c603785c5094e)))) (q (q (ReplayFast.packedGroup 6 0x2466f481b31ead021e01e81308097012c00b803d010e3d4c117875c810f005c01e801b00e2031c23680871e820c446f080ff045a3d640a98ed6810f000c043812f11fe04f2043c00b003611b483680870d0a006c23680150166079c0584087810e00f4038801b08da10d2043c00b225200f400d807108da0c4471880ff1c49012e0258075807a37ca025c017007a000c003880311763d4a01ec0750096029401e4075814a006c01b80c7045e01d470d80150036131411940758036031c5e2404b8036031c0528ddc806f02e401b804b003611b400a80b3000603b44be80f7023900de048804b003611b40768017015e2efc043801b002a030401b8074818302bc00b800300960eb46ef40b9802e02bc3db4091802a005c057804b0166466407487b6810f02bc00b8dec80eb005400d84c50096005c057800724ae3d9c23b848f1bc214841b683b10b2a4a6a025c01b018e02bc00b8ddc807b01c400a8267010e062c0c4806d033e07d400a801b098a01c413380c70006001c3fb877106ee1a5c32080c10716106409c807501c600f4048804b1759021e81a80be80e301c47058015003602bc0018087075a03f412940af80061252043c0710036031c23680031f96005c24a821c80e3000c00380711006021c05780170036005407e8f32810f02e400b825f010e02e64ec8070815f01c400b801b08da000c0038803043901c6038801b08da031c00b821d0286005400d836f00e211b400b821d017e411c333822f0e21029600a80fd003501c600d80711bde0294702805f1c0d029605280af1c09019e00d846d001644a403340af803600540598789042a02fc4238e13015e38341d580ef0482384405c8ef6815f002c00181de814b005c7998087802e07dc4ed407181fa005200dc0170035013600189108037013403c80a5015e002c038801b13b2370c0da82631155006e026800300f2021c24a807110ca029400a80af099601bc00d89fd0062371a056c24b035901c60528079010e013406182c7015a000c24a801513b208bc0628df91bea2f0429a839300e237fc4ba8dfb0e8a425c12d89d0818b01e402680a504c6030e001821f018902b606180ad058603164ec91891c01030e16380ad8006125400a8007099a176430c822f09060fa420c88c917a607bc726404d814a01e4043801510ea46246f682c7009a083c0a8404da31237b41638de10a6a00540598c6f0f6e044402680311bd21e3c09289751bcd02ae04c84fd1e8d02966ed80a1845e27b2043c05d1c0a01746ef808713b237ca043c05d015e06ec6e44079807e071a033c067013a08343eb81a7014e0054059800301620e8403c8121039a09a203cc7d7034a08d42a4891e80cf1f5c0d281a70dba0e6c0538003092a0054059800b0e3602c44ec8135132a0834516836b01a20e843ee8101024101961258132808f05dc0cd819303310106265843900c20e2c0719166807f08bc1904015802e0054043888e802b005c01f8087002a010c3db403f819a005c01f80871bb100fe00b8087002a37840ad80a1018e00fc69784230396201c40d91ad091e07446ee403f82b6005c04380151bc214c406280c700ca377444481e90c520ad430d8007042e481400585dd0156030c125817d054600fc38182dc807f186c0038217240a18a40018341008e05540528041007e01e42e780da802b021c00b8015019a376200ac017018e021c00a81791bba048c0f586b900ca03ac140923d00060cd41a7919513520e0c0ac80db015a05f40338258815b01940568b2b00ce280a075c00301d606e43c64179810e022a00ac065015a00520adc017010e1dd2066c08700ca02ac00b8dc10376031600b80871bb502860988087814227640668df300ca028406680ab010e3294007822f17d5021e04380cd018a028403281bb1fb2034e0f881c0810f019405080cd015a389c05089d9019a37cc0ad8065015a021c188810b014203340698e05045a38920adc10b01420314066875c823f07ec67440c580ca02844ec80cd0c4603141cf40cd93b2021c49b828701a606ec4f640a193b2019405680cd010e028418880c501a503360668065015a021c050831102b6276406282c7015a0c84143826f023e270a0b8c34d068e07cc90e415b93b20194056808701420c4406289ec819b276403280ad010e028418880c501a60194056808701420c4406680c513ba301c60b8761188a18ac5d040a193b208bc14380cd00ca02ac0508dd702b6019405580a11b96021c07f817082b71c4c050c22f13da028403280cd010e0b0c0ad8179045a047c71d417980ca021c066815b02e30a94431415b815a391c1168e3c814302840dd80cd0142056c7f381fd114d056e04386c50376227a050c065015a0334055815b1de607e465380a1001e06a45f6415b82b601940558dcb015a0334043800b098605c44528f5507d6023a0b8c0ab01fe375a0adc0650156372c05680cd010e056c3de8f0d01fe3c520adc0650156372c06680ad02b63bcc1528f0e82b701940558dcb0e9a021a066c22f019a034e20e800f0edd03360328a2902f20334069808702b638ec069807b010d056e00380ad00060c4430e8171038a1dcc0ad868f13850716001817103762f02069c065015a0c82066ca29019a209c03280ad019a02ac6e6806502f20334069817900ca) (ReplayFast.packedGroup 6 0x6a400c91890e3e042c90a8045097a02140314061806608bc8c488e7006200d40398287005e17641d2402f805e0a94167402f801e00bc18b40418066079407388e6806b25d401980c1016201cc4c89189045e018401a80410156033c63e40ab973201bc5ce4061806608bc4e14035835605f412581e51396018421c838b006a05bc61280ab12710106075824b02fe076c076800f002602c401980c1008209ac0398939183a0a4403780e9184103b600780b1006603040208031062e01bc5e640eb844a02c2020c71f04960102074c03123121e52073c073035606c4906817d0236454c26940e5827627ea060c033045e0302071c50f0091038610482190501037600c80c180ba0e7a019c017018201cc0198cb301c237b420380dc81c301cc0198cb301ba01cc01980c10206068479485d904ca3b4206ec0131e3d036e0dd8c9c81ab06ec76c4033818202c41ad80d50206176406d80331bd9036e7f9826b0d8d0356060861901aa37b41b280b1029e3fcc821826b198a1bdc7b640d58c324292068c05d0261030606080c780e604b2060c0171bc20a948c48dec80c3132c03040b1911a005c1178da8815706ac47d4097812e00c429f4099802e3cc204bc083002e00c46ee40838026005c6374073802e001a00ac05d1ae5001e003801500e6069c0be82a105390056003801500320ad403981a702fa092c07d87d1048e27b2039c0150002001c30d8329029101a62a482a280c7011c357405584ee09ec1404015800e124430d82110c7a00540bf854903a5005600382110e3a12440f580150501014626f804a809b0d54006403b9d3630347f08fe5019e3f52016c5c30ced00564818006801301546bc4007801200b400382cb0d3a00ec198400980c61eda003c02d000e37b430f9151252e0cc400486b9007606042f981eb03ad001e003804d0f6d001e01680c7002a1bbc0728de100a214bc00380690d8e03cc33c90db082202ac45a406981aa3cc40d18ed4809b014400380151bc20d5402684531a5d01460638de2805b053c6f4802d018e01a47a1801504aa001c6f08805109607fc6978051042e222445d81db1eca193c0958cbd00e637b43308419048501a6063802d197a01a4031c35500c6001a016c0831bd200b46e0861b002a37842988097093206dc1f580d1039e026204bc0151bc214c400380971e8e07b444482371a5d025e65b80150e923782016c083005a003c00a80971bc100b604180151bc200b404bc215193900b60168007002a37840f68889047d00b61aa8083000e031c00a8de1005a34bc02880b101822fe400d852b07ea13140a0402d805a001a041cc6f001e020c45e80f9000e031c00a8de11bce158c69780b3012d03668948dec81af01ec66240cd8f1237b2003cddf000e377c20a87b6818f031c02e8dde818f00546f080cd047e031c6ee40cd86b601343db40c7818e34bc1ae835b0199034600a8de103da0262066c04d0661031e00a80e71bc1018e0268d2f005b018c00ac02d018e044c00a8082818f00543db402d805a00546f140038006043a062c0030251030e00180d68183000c44140b98006107a05bc00308c902d600185008167000c4a540b18006109a057c0030b25029e00186f4814b000c235409d800616ea048c0030fe1021e00180b48053000c014408580061cb203ac0030f6101c6001896a80cf000c288405980060a32026c0030fd9012e00180dc8093000c24340438006123201ec00301b100de00180e0801b000c006402d805a00560c18014805b017c6ef8059000636a441687b68043003c5fb401b8fd614c46f140158c320452008c3410399002e001884c800f37740088003000e04246f04007878a010c0c24003802e000c003825f000e000c00b825d000e002c1c380030115002e0058003002e001c21d890a801701c400d80c50029000e003801b08da000c29f80150166002c01085b5067e30a418c8323014e02c41b181208043001c0b688e7005a001c1068007003611b400a80b301622764053802d009a0084154805f043628bc12b8268805b00540598007006e006c236816d005a000c00580b70b9a497404286550b8e013401082a9034e02c40f3803d239e01241e98120807b01340108257007900b600d846d000e005405980b1005a0272010c04d004200f610d8a2e8043006c236804d034e05fc18d801501660cfc0f581f1060a14fc0588007014e002c0b6801501660084090824902c5002e29f89d9000e019c02f8007807a001c01b8e28800f005c01e801b00e2031c0258075014a3d040058f59058a021c7ab80071bd215bc07f8de0800f00f400b801b018e3d04038800701fe378430c832f015e32e2005c03d002e006c06380a51e8201c400a800b2252454404840a5803600f40388015001608bc05280b9018230c42919151036630b2060c01b00e2005406180c1018b131c13582228187029401e800b225238c2060c03d0eb102e6052803d00e2006c063801500163fec8948a791ff206cc7fb40a580ea012c03882c5010e029405c800f007a31da05cc01b045e00f403880c7000e306407f8c270c320cbc5cb80af87d6049a052c01b045e00f403880c7014a003c60c8c2d185e03fc2b78c26814b006c01e80c719de006c03880ff007a3414683856f19f9021e038820f002901d604389d900e9)) (q (ReplayFast.packedGroup 6 0x6b4125817f03b601040b38057058a0dd4144824f024247cc88c841900ba311c0078d2480bb00ec02e800f1a4e347c0648d0e80bb310c5ce8927186901560398009002a1f5c0d2805504f609fc0138495005200340ab806b060606fc02d81e70d0a1932029c015004e125413f87d7033e05b412d89c3041644b2020c07300be016a01cc009001a00dc02b8121072a166c2ce9118806b01cc01384950fae06942a286dd001a00dc02f87dd00b60b6401a403180e6005402f87d7031a06940cf86dd0716009c24a800d006e016c018854500a601043ee82e505b2048400880290071014e0188073002a009c24a87d7034a1514006805f00b606340cf86dd071600dc0b687dd05b20e840908011005209fc0078c111826076460a403180e6002400a800d00be016c3eb81a7004e079c4aa81350d0a1c1413e8030808301cc00a8027092a1f5c0d28545001a017c02d818d033e1b741c580370fba0b641d0812106460044020803984fe047a00ac22f13da096c00a80ad02f9005600a81a9000e00241b6848f06d20e2c19086d70f76270c13f888c802b0634029806502fe00548a8863f09a900560c880530356063402680650f9a018400a915100e600240c8804d02fe016c0d281f3067e06ac3e682b904e601a40c683950242058c13f8039054e018c2eb84a908b2197a029c25b015a05f40bf871f054606ac0c8804d00a609cc033912b165611841e085c70b82143c02e4067801206440268273034e12242a087a30b0a4ae4286805d80ba055c0578057082501760c8804d031a06ac899805d0f9a104c030c3d507b6197a02ec0730012101402d81e70121014e004836d091202a2027c33f013a014c05b404980762f0c10f8bbc808f48540ba4045925201f40d740438a7e0232020d13113a900361ab8027001900f601d801701b632d201dc073025a08bc14340398ef6078c89886e680531f5c36e8b2b034e0e6c0138029013a1dec517825702fe1604031842b049213a401e40378fae069c0d280270b5e01a404f8528806b0e840904011804e09240088162806701b484484c704d6065c332868d0359001e1cf8017045e377a002c037006a005c01980391bc200ec5f78f3d000e001404c4007800e3c74059895b1da500ee00b8ddf007300e438c8c0a807300cc7038035006e1c6400f8c1504422f9c027804d000a302201bc0370e3208a201bc01717de007c24a8c10806b002400b8c0f00121c6479b4033802e01d41848bee80630eec1878104805312d42ef8b2b02d1006602f86911bc203fc6f640158b8623f4054401383b6045a004c0130012020a009c009002e377400a80170012004c6f08d2f044e002406840138062004c03981370012005c2038ded003200740148009002e0064009802d81aa3ce2014c009002e00643158c6e803b0b141648ed2803300240634015802e0064019800900e60d6c05c89251bc200740148ed1193a08c400a40298012006403981bb1bb10076004801300e6035479440198012376a00ac7091bd9002600480390051002600481ab003900268c4822f00ce002426f85e10e850026033802303820d1c00480430092244400a818d2572012a00ad1390026011c01680368013004c2908015006a007c0118019006600ec02082370011010606e803580c200562a3853b006a005400c81a90772066c0658040802b00d423c8213097215542a380150066008c3ab89cb09c2011200ac05d077a01cc16f83090e9e01bc0119139014603c422a80151816337c04988e880df0574078807305be0174236845504c2005407281d4806b15542a3803503ea347401b8001004601c41ee806e80e3186400989d307c900d62aa85470c320c2400980970af608bc266847f006a00dc000802300661d0c1a180710a2e1f0c1f2407180e60b7c009805d04a215e432883bd0e9e28f451f8a351472189c18a403792061d0a01ac22f003a49b40c78034803b00740be40358aaa151c1848b5b099a11fc117835b001a00dc01a806f8066278a030c22f012e004c039828713da00bc2708764808f06742c68516803b00748c4822f0052008c023822b0185014605d80a6805300cc050401d812e0a8412c82ff050a008c0099189045e00742eb8029092a05ec3e6926d029900a600e91890532478c2cf80a4803b462400e91e3008500761ad8097050a008c00684cd045e462429f8029049e4aec23c803d003a18e42d4403580ba44ac1b6895307b2038c1e0401d810e010c08c89ea80270074028801300c2239c855803480c3007403981c8806b06a447d87948027014400e8061215601cc00b81bd1bda00d485580171bda01cc00982a51965018600b8ddd006601cc0b080fb20d21d4c00989cb1bb2052c03f8c9c80a327fc00ec06100a200741c28067806627b2028c22f00c100764f6803100c200cc00e805080a7144c0294051a15600c40b28023009a0d6c0e0808f0bc20d1c204840b00d6057c02891e3045600f2028c9eb00a211a2030c0170116376c8558ded028e378403982a51bb100ee02e8033007500761ad80710e3e48540b581a9003901160398380806b1c5c78f401d803a05ec908817d02ae06540708081018900ce019822f0069010600c81a910b2347201ac033018200d40208061008a02c44e1834b00de44b2022c0310cfa44c403388e700e6) (q (ReplayFast.packedGroup 5 0x41aa9129047a003a002c00b007600240218005002e000c0008355001a0dfc0038f371eca18ac16280d8801b00ec00b8043000600043588355001a078411c801d028a37b2006c03b0086005c001802c800f001c0218017000603f46d4400b8012010c0028007002e000c65e80fd007a0dfc6434005802e010c00187b680030014003805f008600140038415002e000c00089db0076001c0088003002e0062000c043000600140038415002e00048b4800b004231ba005c017000637a41b4838b06da123c005801700061054485400b840e113c0ec4001808600140008007009a00941f5800b0022005c00380031b5200ec00181bd042a005c6f4841518de1fac4ed870903ce00cc7b6400b8012005c00181bd1bc6037c6f6400187d6010c00181bd01ea010c00280070012000405e84b901120fac00b80031bd206f405f8187001637b42978f69021a3d8a005c07300760fac000800b017e02f425c8089002e000c6f481bd18de016c38481e71eda04347b5400b8012000c0de8017030e1054005801a800b010c006801100f60012007c03b0006005c6f6800f080a007400986a4800b00ec0018005002e3cf40088d2f044e06f40dd80fd1dba0dfc740400580760044015801706de000c00280b300ea06f41168dc0801f002404a400d808600240018017001e00345fa400f802e000c00780d70023002400b80031bc5003603d8bfc800700540068003021605fc1258244801b000c0bd800d02fe095c517810b2262004404e4015800605ec006817f04ae1d045174003807600540038003038630a200ac03b0006005411781db027e008c446401581fa002401f401196564ae4895400d8006003405a81a9008a011a006c00900060034008800712da0d5400a8321069627b489681b30076009c2708bd322522f5200ac00f001200ec0088007000625b4013835518f631cc63e8c8109c2005422089dc80230024008800d801201cc01d8003111a0c84011897f001a01348968171069600544e1809b009e27b40fa850501f61d4c08381db0186020402880590e6a27740178c38802b01ec03b8006801b034c0bf800d06060702006c073243a008c00180c302fe01340df815f0096169c909805b03ce1a9420584090512143c1a2400386aa003411780a10006007c024803b037644ba008c0fd0641003600a8035026a01cc00a8035006200a400887d7034a00340b6816500b600e401b827d04f20c040354037801200c43428954806b00543eb818d0052004401a403180e600340b981e700b500a6039803b001200540138495005200c413f800d0dba0e6c1ce803702da096c02a83a100a6) (ReplayFast.packedGroup 1 0xe010c0018005037a005c1aa800122520332003c00900f1001602f8043000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34557 : (runProg 6 (evenMask 217) (s34557,get4 s34557 0) p34557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h70 h74 h82 h89 h114 h115 h119 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s34557 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3661,Z7743,(R u65 Z24 65)⟩,⟨(R Z1173 u55 55),Z5261,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1953,Z6819,Z1953,Z1953⟩,⟨Z2681,(R (R Z7237 u10 10) u74 74),Z2681,Z2681⟩⟩,⟨⟨Z340,Z3866,Z340,Z340⟩,⟨(R Z1407 u89 89),Z5951,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2121,(R (R (R Z6914 u10 10) u70 70) u74 74),Z2121,Z2121⟩,⟨(R u113 Z2933 113),Z7330,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z634,Z4916,Z634,Z634⟩,⟨(R u96 Z1557 96),Z6242,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),(R Z7003 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3143 127),Z7448,(R u127 Z3143 127),(R u127 Z3143 127)⟩⟩,⟨⟨Z936,Z5062,Z936,Z936⟩,⟨Z1809,Z6670,Z1809,Z1809⟩,⟨(R u112 Z2377 112),Z7129,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3445,(R Z7638 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,Z7784,(R u65 Z127 65)⟩,⟨Z1195,Z5305,Z1195,Z1195⟩,⟨Z1988,Z6845,Z1988,Z1988⟩,⟨(R u113 Z2726 113),(R (R Z7255 u10 10) u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z379,Z4092,Z379,Z379⟩,⟨(R u96 Z1440 96),Z6018,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,(R (R Z6935 u70 70) u89 89),Z2164,Z2164⟩,⟨Z2985,(R Z7348 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z667,Z4938,Z667,Z667⟩,⟨(R u96 Z1603 96),Z6322,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2295,(R Z7029 u70 70),Z2295,Z2295⟩,⟨Z3189,Z7569,Z3189,Z3189⟩⟩,⟨⟨Z999,Z5100,Z999,Z999⟩,⟨Z1848,(R Z6730 u70 70),Z1848,Z1848⟩,⟨(R u112 Z2431 112),Z7156,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3506,Z7660,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z186,Z3767,Z186,Z186⟩,⟨Z1255,Z5551,Z1255,Z1255⟩,⟨Z2018,Z6873,Z2018,Z2018⟩,⟨Z2780,(R (R Z7273 u10 10) u74 74),Z2780,Z2780⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4757,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1482,(R Z6094 u70 70),Z1482,Z1482⟩,⟨Z2202,(R Z6966 u70 70),Z2202,Z2202⟩,⟨(R u127 Z3031 127),Z7375,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z738,Z4977,Z738,Z738⟩,⟨(R u96 Z1644 96),(R Z6450 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2329,(R (R Z7050 u10 10) u74 74),Z2329,Z2329⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7588,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨Z1042,Z5144,Z1042,Z1042⟩,⟨Z1869,(R (R Z6752 u10 10) u74 74),Z1869,Z1869⟩,⟨(R u112 Z2473 112),(R (R Z7189 u10 10) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3536,Z7686,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z261,Z3831,Z261,Z261⟩,⟨Z1364,Z5714,Z1364,Z1364⟩,⟨(R u112 Z2067 112),(R Z6895 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,(R Z7296 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z564,Z4818,Z564,Z564⟩,⟨(R Z1518 u89 89),(R (R Z6170 u10 10) u74 74),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2229,(R (R Z6984 u70 70) u89 89),Z2229,Z2229⟩,⟨Z3078,(R Z7423 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z774,Z5013,Z774,Z774⟩,⟨(R u2 Z1727 2),Z6538,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨Z2345,Z7099,Z2345,Z2345⟩,⟨Z3385,Z7611,Z3385,Z3385⟩⟩,⟨⟨Z1105,Z5203,Z1105,Z1105⟩,⟨Z1918,Z6776,Z1918,Z1918⟩,⟨Z2645,(R (R Z7219 u10 10) u74 74),Z2645,Z2645⟩,⟨Z3616,(R Z7706 u89 89),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3668,Z7748,(R u65 Z30 65)⟩,⟨Z1180,Z5265,Z1180,Z1180⟩,⟨Z1962,(R Z6829 u89 89),Z1962,Z1962⟩,⟨(R u49 Z2698 49),(R (R (R Z7241 u10 10) u74 74) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z348,Z3871,Z348,Z348⟩,⟨Z1411,(R (R Z5962 u10 10) u74 74),Z1411,Z1411⟩,⟨Z2133,(R Z6920 u70 70),Z2133,Z2133⟩,⟨Z2958,Z7335,Z2958,Z2958⟩⟩,⟨⟨Z650,Z4924,Z650,Z650⟩,⟨(R u96 Z1561 96),Z6262,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),(R Z7008 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3156,Z7458,Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5066,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1817 u115 115),(R Z6713 u70 70),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u112 Z2387 112),Z7134,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3451,Z7643,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3719,Z7809,Z139⟩,⟨(R u32 Z1215 32),Z5375,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1998 u55 55),Z6849,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2749,(R (R Z7259 u10 10) u74 74),Z2749,Z2749⟩⟩,⟨⟨(R Z405 u70 70),Z4172,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1450 96),(R (R (R Z6034 u10 10) u70 70) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2176,(R Z6940 u70 70),Z2176,Z2176⟩,⟨(R Z2994 u114 114),Z7353,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z679,Z4958,Z679,Z679⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6409,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2308,(R Z7036 u70 70),Z2308,Z2308⟩,⟨Z3193,Z7573,Z3193,Z3193⟩⟩,⟨⟨(R u82 Z1018 82),Z5110,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1853,Z6736,Z1853,Z1853⟩,⟨(R u127 (R u112 Z2435 112) 127),(R (R Z7175 u10 10) u74 74),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3514,Z7665,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3774,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5663,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2022 119),Z6882,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2785 u114 114),(R (R Z7278 u10 10) u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z545,Z4772,Z545,Z545⟩,⟨Z1486,Z6118,Z1486,Z1486⟩,⟨Z2208,(R (R Z6971 u70 70) u89 89),Z2208,Z2208⟩,⟨(R u127 Z3038 127),Z7382,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z742,Z4985,Z742,Z742⟩,⟨(R u96 Z1649 96),Z6466,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2333,Z7058,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7594,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1064 u17 17),Z5160,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1885,(R (R Z6756 u10 10) u74 74),Z1885,Z1885⟩,⟨(R u112 Z2478 112),(R (R Z7193 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3555,(R Z7690 u89 89),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3852,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1375,Z5733,Z1375,Z1375⟩,⟨(R u112 Z2074 112),(R Z6900 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2865 u55 55),Z7304,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z591 u10 10),Z4849,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1522 32),(R (R Z6186 u10 10) u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2233,(R (R Z6989 u70 70) u89 89),Z2233,Z2233⟩,⟨(R Z3101 u128 128),Z7431,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5019,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6574,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2349 48),Z7109,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,Z7616,Z3397,Z3397⟩⟩,⟨⟨(R u82 Z1122 82),Z5225,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1923,Z6783,Z1923,Z1923⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7224 u10 10) u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3620,(R Z7715 u89 89),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3680,Z7753,(R u2 (R u1 Z39 1) 2)⟩,⟨(R u119 Z1187 119),Z5272,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R Z1973 u70 70),(R Z6833 u89 89),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u113 Z2712 113),(R (R (R Z7246 u10 10) u74 74) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z352,Z3876,Z352,Z352⟩,⟨(R u32 Z1419 32),Z5978,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2138,(R Z6925 u70 70),Z2138,Z2138⟩,⟨(R (R Z2967 u50 50) u57 57),Z7340,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z654,Z4928,Z654,Z654⟩,⟨(R u32 Z1575 32),Z6282,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),(R Z7014 u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3165,Z7478,Z3165,Z3165⟩⟩,⟨⟨Z970,Z5070,Z970,Z970⟩,⟨Z1822,(R Z6718 u70 70),Z1822,Z1822⟩,⟨(R u48 Z2402 48),Z7139,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3456,Z7647,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3758,Z7816,(R u2 Z154 2)⟩,⟨(R u96 Z1232 96),Z5459,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2006 119),Z6855,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2757 u50 50),(R (R Z7264 u10 10) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4536,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1457 96),(R Z6050 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2185 u74 74),(R Z6945 u70 70),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2999,Z7357,Z2999,Z2999⟩⟩,⟨⟨(R Z697 u10 10),Z4968,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1629 32),Z6415,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2313,(R (R Z7041 u10 10) u74 74),Z2313,Z2313⟩,⟨(R Z3208 u128 128),(R Z7578 u89 89),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1024,Z5132,Z1024,Z1024⟩,⟨Z1858,Z6741,Z1858,Z1858⟩,⟨(R u48 Z2457 48),(R (R Z7179 u10 10) u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3521,Z7670,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3800,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1332 u10 10) u18 18),Z5681,(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R u48 Z2039 48),(R Z6886 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 (R u119 Z2821 119) 127),(R (R Z7284 u10 10) u74 74),(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩⟩,⟨⟨Z554,Z4776,Z554,Z554⟩,⟨Z1506,Z6130,Z1506,Z1506⟩,⟨Z2217,(R Z6975 u70 70),Z2217,Z2217⟩,⟨Z3052,Z7411,Z3052,Z3052⟩⟩,⟨⟨Z764,Z4995,Z764,Z764⟩,⟨(R u96 Z1655 96),(R Z6498 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2337,Z7072,Z2337,Z2337⟩,⟨Z3326,Z7598,Z3326,Z3326⟩⟩,⟨⟨Z1070,Z5183,Z1070,Z1070⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6761 u10 10) u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2485 112),(R (R Z7197 u10 10) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3561,(R Z7695 u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z309,Z3857,Z309,Z309⟩,⟨Z1380,Z5745,Z1380,Z1380⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z6905 u10 10) u70 70) u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2870 119),(R Z7321 u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z613 u74 74),Z4868,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1532 32),(R (R Z6202 u10 10) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2238,(R Z6993 u70 70),Z2238,Z2238⟩,⟨Z3115,(R Z7436 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5033,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z6594,Z1770,Z1770⟩,⟨(R u48 Z2359 48),(R Z7118 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3428,Z7630,Z3428,Z3428⟩⟩,⟨⟨(R u82 Z1139 82),Z5239,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1931,Z6808,Z1931,Z1931⟩,⟨Z2672,(R (R Z7228 u10 10) u74 74),Z2672,Z2672⟩,⟨Z3644,Z7733,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3701,Z7770,(R u65 Z117 65)⟩,⟨Z1191,Z5287,Z1191,Z1191⟩,⟨Z1977,Z6839,Z1977,Z1977⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7250 u10 10) u74 74),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z365,Z3881,Z365,Z365⟩,⟨(R u32 Z1426 32),Z5994,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2144,(R Z6930 u70 70),Z2144,Z2144⟩,⟨Z2976,(R Z7344 u89 89),Z2976,Z2976⟩⟩,⟨⟨Z659,Z4932,Z659,Z659⟩,⟨(R u96 Z1599 96),Z6310,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),(R Z7019 u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3180,Z7487,Z3180,Z3180⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5083,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1844,(R Z6725 u70 70),Z1844,Z1844⟩,⟨(R u48 Z2410 48),Z7147,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3500,Z7652,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨(R u96 Z1242 96),Z5542,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2014,Z6862,Z2014,Z2014⟩,⟨Z2770,(R (R Z7269 u10 10) u74 74),Z2770,Z2770⟩⟩,⟨⟨Z522,Z4739,Z522,Z522⟩,⟨Z1472,(R Z6066 u70 70),Z1472,Z1472⟩,⟨Z2189,(R Z6962 u70 70),Z2189,Z2189⟩,⟨(R (R Z3023 u51 51) u57 57),Z7362,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z724,Z4972,Z724,Z724⟩,⟨(R u32 Z1636 32),Z6437,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2319,(R (R Z7045 u10 10) u74 74),Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R Z7583 u89 89),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u82 Z1029 82),Z5140,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1865,Z6747,Z1865,Z1865⟩,⟨(R u48 Z2463 48),(R (R Z7183 u10 10) u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3528,Z7679,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5699,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2058 112),(R Z6891 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u127 (R u119 Z2828 119) 127),(R (R Z7291 u10 10) u74 74),(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨Z560,Z4793,Z560,Z560⟩,⟨(R Z1513 u89 89),Z6150,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2224,(R Z6980 u70 70),Z2224,Z2224⟩,⟨Z3060,Z7418,Z3060,Z3060⟩⟩,⟨⟨Z769,Z5002,Z769,Z769⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6526 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2341,Z7080,Z2341,Z2341⟩,⟨Z3335,Z7604,Z3335,Z3335⟩⟩,⟨⟨(R Z1094 u81 81),Z5196,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1906,Z6767,Z1906,Z1906⟩,⟨(R u113 Z2516 113),(R (R Z7215 u10 10) u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3578,(R Z7700 u89 89),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3861,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1395,(R Z5879 u70 70),Z1395,Z1395⟩,⟨Z2110,(R (R (R Z6909 u10 10) u70 70) u74 74),Z2110,Z2110⟩,⟨(R u113 Z2921 113),Z7325,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4910,Z618,Z618⟩,⟨(R u96 Z1546 96),(R (R Z6229 u10 10) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2242,(R Z6998 u70 70),Z2242,Z2242⟩,⟨(R (R Z3131 u57 57) u63 63),(R Z7442 u89 89),(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5058,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6626,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2363 48),(R Z7123 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3436,(R Z7634 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z1151,Z5253,Z1151,Z1151⟩,⟨Z1946,Z6813,Z1946,Z1946⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7232 u10 10) u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3651,Z7739,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3663,Z7745,(R u65 Z25 65)⟩,⟨Z1175,Z5262,Z1175,Z1175⟩,⟨Z1955,Z6821,Z1955,Z1955⟩,⟨(R u49 Z2686 49),(R (R (R Z7238 u10 10) u74 74) u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨(R Z1408 u89 89),(R Z5954 u70 70),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2128,(R (R (R Z6915 u10 10) u70 70) u74 74),Z2128,Z2128⟩,⟨(R u113 Z2936 113),Z7331,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4921,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z6243,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),(R Z7004 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3144 127),Z7450,(R u127 Z3144 127),(R u127 Z3144 127)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5063,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1812 u115 115),Z6678,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2378 112),Z7130,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3446,(R Z7640 u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,Z7801,(R u65 Z128 65)⟩,⟨(R u32 Z1206 32),Z5342,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,Z6846,Z1990,Z1990⟩,⟨Z2734,(R (R Z7256 u10 10) u74 74),Z2734,Z2734⟩⟩,⟨⟨(R Z400 u70 70),Z4100,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u96 Z1444 96),Z6022,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,(R Z6936 u70 70),Z2167,Z2167⟩,⟨Z2988,(R Z7350 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z668,Z4940,Z668,Z668⟩,⟨(R u96 Z1604 96),Z6337,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2300,(R Z7030 u70 70),Z2300,Z2300⟩,⟨Z3190,Z7570,Z3190,Z3190⟩⟩,⟨⟨(R Z1015 u18 18),Z5103,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1850,(R (R Z6731 u10 10) u74 74),Z1850,Z1850⟩,⟨(R u112 Z2432 112),Z7160,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3509,Z7661,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z187,Z3769,Z187,Z187⟩,⟨(R (R Z1275 u9 9) u17 17),Z5603,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u119 Z2019 119),Z6875,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2781 u114 114),(R (R Z7275 u10 10) u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4758,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1483,(R (R Z6102 u10 10) u74 74),Z1483,Z1483⟩,⟨Z2203,(R Z6968 u70 70),Z2203,Z2203⟩,⟨(R u127 Z3032 127),Z7376,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z739,Z4979,Z739,Z739⟩,⟨(R u96 Z1645 96),Z6454,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2330,(R (R Z7051 u10 10) u74 74),Z2330,Z2330⟩,⟨(R (R u127 Z3260 127) u128 128),Z7590,(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨Z1044,Z5145,Z1044,Z1044⟩,⟨Z1870,(R (R (R Z6753 u10 10) u74 74) u89 89),Z1870,Z1870⟩,⟨(R u112 Z2474 112),(R (R Z7190 u10 10) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3539,Z7687,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z262,Z3832,Z262,Z262⟩,⟨Z1369,Z5720,Z1369,Z1369⟩,⟨(R u112 Z2070 112),(R Z6896 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2852,Z7297,Z2852,Z2852⟩⟩,⟨⟨Z565,Z4820,Z565,Z565⟩,⟨Z1519,(R (R Z6174 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2230,(R (R Z6985 u70 70) u89 89),Z2230,Z2230⟩,⟨Z3080,Z7424,Z3080,Z3080⟩⟩,⟨⟨Z775,Z5014,Z775,Z775⟩,⟨(R u2 Z1730 2),Z6542,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨Z2346,Z7104,Z2346,Z2346⟩,⟨Z3388,Z7612,Z3388,Z3388⟩⟩,⟨⟨(R Z1116 u18 18),Z5211,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1919,Z6778,Z1919,Z1919⟩,⟨Z2646,(R (R Z7220 u10 10) u74 74),Z2646,Z2646⟩,⟨Z3617,(R Z7707 u89 89),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,Z7749,(R u65 Z32 65)⟩,⟨(R u119 Z1181 119),Z5266,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1967,(R Z6830 u89 89),Z1967,Z1967⟩,⟨(R u49 Z2699 49),(R (R (R Z7242 u10 10) u74 74) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z349,Z3872,Z349,Z349⟩,⟨(R Z1412 u89 89),(R (R Z5963 u10 10) u74 74),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2134,(R (R Z6921 u70 70) u89 89),Z2134,Z2134⟩,⟨Z2959,Z7336,Z2959,Z2959⟩⟩,⟨⟨Z651,Z4925,Z651,Z651⟩,⟨Z1572,Z6266,Z1572,Z1572⟩,⟨(R u48 Z2261 48),(R Z7009 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,Z7460,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5067,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1818,(R (R (R Z6714 u10 10) u70 70) u74 74),Z1818,Z1818⟩,⟨(R u112 Z2388 112),Z7135,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3452,Z7644,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z7810,Z141⟩,⟨(R u32 Z1218 32),Z5376,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1999,Z6851,Z1999,Z1999⟩,⟨Z2750,(R (R Z7260 u10 10) u74 74),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z443 65),Z4212,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1451 96),(R (R (R Z6035 u10 10) u70 70) u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2179,(R Z6941 u70 70),Z2179,Z2179⟩,⟨(R Z2996 u114 114),Z7354,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z692 u10 10),Z4960,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6411,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨Z2310,(R (R Z7037 u10 10) u74 74),Z2310,Z2310⟩,⟨(R Z3205 u128 128),Z7575,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u82 Z1019 82),Z5116,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1854,(R Z6737 u89 89),Z1854,Z1854⟩,⟨(R u112 Z2436 112),(R (R Z7176 u10 10) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3515,Z7666,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3793,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1307,Z5664,Z1307,Z1307⟩,⟨Z2025,Z6883,Z2025,Z2025⟩,⟨(R Z2786 u114 114),(R (R Z7280 u10 10) u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z548,Z4773,Z548,Z548⟩,⟨Z1500,Z6119,Z1500,Z1500⟩,⟨Z2209,(R Z6972 u70 70),Z2209,Z2209⟩,⟨Z3041,Z7390,Z3041,Z3041⟩⟩,⟨⟨Z749,Z4992,Z749,Z749⟩,⟨(R u96 Z1650 96),Z6474,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2334,Z7061,Z2334,Z2334⟩,⟨Z3320,Z7595,Z3320,Z3320⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5167,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1892 u33 33),(R (R Z6757 u10 10) u74 74),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u112 Z2480 112),(R (R Z7194 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3557,(R Z7691 u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z267,Z3854,Z267,Z267⟩,⟨Z1376,Z5738,Z1376,Z1376⟩,⟨(R u112 Z2076 112),(R (R (R Z6901 u10 10) u70 70) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2866,Z7305,Z2866,Z2866⟩⟩,⟨⟨Z599,Z4854,Z599,Z599⟩,⟨(R u32 Z1523 32),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2235,(R (R Z6990 u70 70) u89 89),Z2235,Z2235⟩,⟨(R Z3103 u128 128),Z7432,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5029,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6577,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2350 48),Z7110,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,Z7618,Z3399,Z3399⟩⟩,⟨⟨(R u82 Z1126 82),Z5227,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1924,Z6784,Z1924,Z1924⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7225 u10 10) u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3632,(R Z7717 u89 89),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3684,Z7761,(R u2 (R u1 Z42 1) 2)⟩,⟨Z1188,Z5277,Z1188,Z1188⟩,⟨(R Z1974 u70 70),(R Z6836 u89 89),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u113 Z2713 113),(R (R (R Z7247 u10 10) u74 74) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,Z3877,Z354,Z354⟩,⟨(R u32 Z1420 32),Z5982,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2139,(R Z6926 u70 70),Z2139,Z2139⟩,⟨(R (R Z2968 u50 50) u57 57),Z7341,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z656,Z4929,Z656,Z656⟩,⟨(R u32 Z1577 32),Z6286,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),(R Z7015 u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3166,Z7480,Z3166,Z3166⟩⟩,⟨⟨Z979,Z5071,Z979,Z979⟩,⟨Z1828,(R Z6719 u70 70),Z1828,Z1828⟩,⟨(R u48 Z2403 48),Z7140,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3460,Z7649,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z3759,Z7817,(R u2 Z155 2)⟩,⟨(R u96 Z1235 96),Z5464,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,Z6856,Z2007,Z2007⟩,⟨(R Z2759 u50 50),(R (R Z7265 u10 10) u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z512,Z4596,Z512,Z512⟩,⟨(R u96 Z1458 96),(R Z6054 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2186 u74 74),(R Z6959 u70 70),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3009,Z7359,Z3009,Z3009⟩⟩,⟨⟨(R Z720 u74 74),Z4969,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1631 32),Z6418,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2314,(R (R (R Z7042 u10 10) u74 74) u89 89),Z2314,Z2314⟩,⟨(R Z3210 u128 128),(R Z7579 u89 89),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1025,Z5133,Z1025,Z1025⟩,⟨Z1859,Z6742,Z1859,Z1859⟩,⟨(R u48 Z2458 48),(R (R Z7180 u10 10) u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3522,Z7672,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3810,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1333 u10 10) u18 18),Z5687,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u48 Z2045 48),(R Z6888 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 (R u119 Z2822 119) 127),(R (R Z7285 u10 10) u74 74),(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨Z556,Z4778,Z556,Z556⟩,⟨Z1507,Z6134,Z1507,Z1507⟩,⟨Z2218,(R Z6976 u70 70),Z2218,Z2218⟩,⟨Z3054,(R Z7412 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z765,Z4996,Z765,Z765⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6505 u89 89),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2338,Z7073,Z2338,Z2338⟩,⟨Z3328,Z7600,Z3328,Z3328⟩⟩,⟨⟨(R Z1090 u81 81),Z5184,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1899,(R (R Z6762 u10 10) u74 74),Z1899,Z1899⟩,⟨(R (R u112 Z2487 112) u128 128),(R (R Z7199 u10 10) u74 74),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,⟨Z3564,(R Z7696 u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z310,Z3858,Z310,Z310⟩,⟨Z1383,Z5753,Z1383,Z1383⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R (R Z6906 u10 10) u70 70) u74 74) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2872 119),Z7322,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z614 u74 74),Z4877,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1533 32),(R (R Z6206 u10 10) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2239,(R Z6994 u70 70),Z2239,Z2239⟩,⟨(R (R Z3126 u57 57) u63 63),(R Z7437 u89 89),(R (R Z3126 u57 57) u63 63),(R (R Z3126 u57 57) u63 63)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5036,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6598,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2360 48),(R Z7119 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3430,Z7631,Z3430,Z3430⟩⟩,⟨⟨(R Z1145 u70 70),Z5247,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1932,Z6810,Z1932,Z1932⟩,⟨Z2673,(R (R Z7229 u10 10) u74 74),Z2673,Z2673⟩,⟨Z3645,Z7734,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3703,Z7773,(R u65 Z118 65)⟩,⟨(R u119 Z1192 119),Z5298,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1978,Z6841,Z1978,Z1978⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R Z7251 u10 10) u74 74),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z372,Z4056,Z372,Z372⟩,⟨(R u32 Z1430 32),Z5998,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2158 u10 10),(R Z6931 u70 70),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2978,(R Z7345 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z660,Z4933,Z660,Z660⟩,⟨(R u96 Z1600 96),Z6313,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),(R Z7020 u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,Z7488,Z3181,Z3181⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5091,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1845,(R Z6726 u70 70),Z1845,Z1845⟩,⟨(R u112 Z2428 112),Z7151,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3501,Z7654,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨(R u96 Z1244 96),Z5543,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2015 119),Z6863,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2774,(R (R Z7270 u10 10) u74 74),Z2774,Z2774⟩⟩,⟨⟨Z531,Z4743,Z531,Z531⟩,⟨Z1476,(R Z6070 u70 70),Z1476,Z1476⟩,⟨Z2191,(R Z6963 u70 70),Z2191,Z2191⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),Z7364,(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z735,Z4973,Z735,Z735⟩,⟨(R u32 Z1640 32),Z6438,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2326,(R (R Z7046 u10 10) u74 74),Z2326,Z2326⟩,⟨(R u127 (R u119 Z3251 119) 127),(R Z7585 u89 89),(R u127 (R u119 Z3251 119) 127),(R u127 (R u119 Z3251 119) 127)⟩⟩,⟨⟨(R u82 Z1030 82),Z5141,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1866,(R (R Z6748 u10 10) u74 74),Z1866,Z1866⟩,⟨(R u48 Z2466 48),(R (R Z7185 u10 10) u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3531,Z7680,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3827,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1360,Z5709,Z1360,Z1360⟩,⟨(R u112 Z2061 112),(R Z6892 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2829 119),(R (R Z7292 u10 10) u74 74),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z561,Z4803,Z561,Z561⟩,⟨(R Z1514 u89 89),Z6158,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2226,(R Z6981 u70 70),Z2226,Z2226⟩,⟨Z3061,Z7420,Z3061,Z3061⟩⟩,⟨⟨Z771,Z5004,Z771,Z771⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6533,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2342,Z7081,Z2342,Z2342⟩,⟨Z3337,Z7605,Z3337,Z3337⟩⟩,⟨⟨Z1095,Z5197,Z1095,Z1095⟩,⟨Z1907,(R Z6768 u89 89),Z1907,Z1907⟩,⟨(R u113 Z2518 113),(R (R (R Z7216 u10 10) u74 74) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,(R Z7702 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3862,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1403,Z5883,Z1403,Z1403⟩,⟨Z2112,(R (R (R Z6910 u10 10) u70 70) u74 74),Z2112,Z2112⟩,⟨(R u113 Z2924 113),Z7326,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z621,Z4911,Z621,Z621⟩,⟨(R u96 Z1547 96),(R (R Z6230 u10 10) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2243 48),(R Z7000 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3132 127),(R Z7443 u89 89),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5059,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1796,Z6630,Z1796,Z1796⟩,⟨(R u48 Z2364 48),(R Z7126 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,(R Z7635 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1159,Z5258,Z1159,Z1159⟩,⟨Z1948,Z6815,Z1948,Z1948⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7233 u10 10) u74 74),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3654,Z7740,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3665,Z7746,(R u65 Z27 65)⟩,⟨Z1177,Z5263,Z1177,Z1177⟩,⟨Z1956,Z6822,Z1956,Z1956⟩,⟨(R u49 Z2687 49),(R (R (R Z7239 u10 10) u74 74) u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z346,Z3869,Z346,Z346⟩,⟨(R Z1409 u89 89),Z5958,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2130,(R (R (R Z6916 u10 10) u70 70) u74 74),Z2130,Z2130⟩,⟨(R Z2942 u89 89),(R Z7332 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4922,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z6246,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),(R Z7006 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3145 127),Z7452,(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5064,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1814 u115 115),Z6682,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u112 Z2385 112),Z7131,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3447,(R Z7641 u89 89),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,Z7802,(R u65 Z129 65)⟩,⟨(R u32 Z1209 32),Z5353,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1992,Z6847,Z1992,Z1992⟩,⟨Z2736,(R (R Z7257 u10 10) u74 74),Z2736,Z2736⟩⟩,⟨⟨(R Z401 u70 70),Z4124,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1445 96),Z6026,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2168,(R Z6937 u70 70),Z2168,Z2168⟩,⟨Z2991,(R Z7351 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z669,Z4942,Z669,Z669⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6402,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2305,(R Z7034 u70 70),Z2305,Z2305⟩,⟨Z3191,Z7571,Z3191,Z3191⟩⟩,⟨⟨(R u82 Z1016 82),Z5104,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1851,Z6733,Z1851,Z1851⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7166,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3510,Z7662,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3771,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5658,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2020 119),Z6877,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2782 u114 114),(R (R Z7276 u10 10) u74 74),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z541,Z4760,Z541,Z541⟩,⟨Z1484,Z6106,Z1484,Z1484⟩,⟨Z2204,(R Z6969 u70 70),Z2204,Z2204⟩,⟨Z3035,Z7378,Z3035,Z3035⟩⟩,⟨⟨Z740,Z4981,Z740,Z740⟩,⟨(R u96 Z1646 96),Z6458,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2331,(R (R Z7052 u10 10) u74 74),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7591,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1057,Z5146,Z1057,Z1057⟩,⟨Z1871,(R (R Z6754 u10 10) u74 74),Z1871,Z1871⟩,⟨(R u112 Z2476 112),(R (R (R Z7191 u10 10) u74 74) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3540,(R Z7688 u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z263,Z3842,Z263,Z263⟩,⟨Z1372,Z5727,Z1372,Z1372⟩,⟨(R u112 Z2071 112),(R Z6898 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2853,Z7301,Z2853,Z2853⟩⟩,⟨⟨(R Z588 u10 10),Z4841,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1520 32),(R (R Z6182 u10 10) u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2231,(R (R Z6986 u70 70) u89 89),Z2231,Z2231⟩,⟨Z3087,Z7425,Z3087,Z3087⟩⟩,⟨⟨Z777,Z5015,Z777,Z777⟩,⟨(R (R Z1733 u33 33) u50 50),Z6546,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2347,(R Z7107 u89 89),Z2347,Z2347⟩,⟨Z3394,Z7613,Z3394,Z3394⟩⟩,⟨⟨Z1119,Z5217,Z1119,Z1119⟩,⟨Z1920,Z6780,Z1920,Z1920⟩,⟨Z2648,(R (R Z7221 u10 10) u74 74),Z2648,Z2648⟩,⟨Z3618,(R Z7710 u89 89),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3675,Z7751,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1185,Z5268,Z1185,Z1185⟩,⟨Z1971,(R Z6831 u89 89),Z1971,Z1971⟩,⟨(R u49 Z2700 49),(R (R (R Z7243 u10 10) u74 74) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z350,Z3874,Z350,Z350⟩,⟨Z1413,Z5966,Z1413,Z1413⟩,⟨Z2135,(R Z6923 u70 70),Z2135,Z2135⟩,⟨Z2962,Z7337,Z2962,Z2962⟩⟩,⟨⟨Z652,Z4926,Z652,Z652⟩,⟨(R u32 Z1573 32),Z6270,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2269 112),(R Z7010 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3163,Z7469,Z3163,Z3163⟩⟩,⟨⟨Z967,Z5068,Z967,Z967⟩,⟨Z1820,(R Z6715 u70 70),Z1820,Z1820⟩,⟨(R u112 Z2389 112),Z7136,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3454,Z7645,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3735,Z7811,(R u2 Z152 2)⟩,⟨(R u32 Z1221 32),Z5379,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2002 u55 55),Z6853,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2754,(R (R Z7262 u10 10) u74 74),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z4236,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1452 96),(R Z6038 u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2183,(R Z6943 u70 70),Z2183,Z2183⟩,⟨(R Z2997 u114 114),Z7355,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z693 u10 10),Z4966,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1627 32),Z6413,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2311,(R (R Z7038 u10 10) u74 74),Z2311,Z2311⟩,⟨(R Z3206 u128 128),Z7576,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1022,Z5122,Z1022,Z1022⟩,⟨Z1856,Z6738,Z1856,Z1856⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R (R Z7177 u10 10) u74 74) u89 89),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3517,Z7667,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3794,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1311,Z5666,Z1311,Z1311⟩,⟨(R u48 Z2032 48),(R (R (R Z6884 u10 10) u70 70) u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 (R u119 Z2815 119) 127),(R (R Z7281 u10 10) u74 74),(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨Z550,Z4774,Z550,Z550⟩,⟨Z1501,Z6122,Z1501,Z1501⟩,⟨Z2211,(R Z6973 u70 70),Z2211,Z2211⟩,⟨(R u127 Z3044 127),Z7391,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z761,Z4993,Z761,Z761⟩,⟨(R u96 Z1652 96),Z6490,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2335,Z7070,Z2335,Z2335⟩,⟨Z3322,Z7596,Z3322,Z3322⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5173,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6758 u10 10) u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2481 112),(R (R Z7195 u10 10) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3559,(R Z7692 u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z300,Z3855,Z300,Z300⟩,⟨Z1378,Z5743,Z1378,Z1378⟩,⟨Z2083,(R (R (R Z6902 u10 10) u70 70) u74 74),Z2083,Z2083⟩,⟨(R u119 Z2867 119),Z7306,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z600,Z4859,Z600,Z600⟩,⟨(R u32 Z1530 32),(R (R Z6194 u10 10) u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2236,(R (R Z6991 u70 70) u89 89),Z2236,Z2236⟩,⟨(R Z3104 u128 128),(R Z7434 u89 89),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5030,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6578,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2351 48),Z7111,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3424,Z7625,Z3424,Z3424⟩⟩,⟨⟨(R u82 Z1128 82),Z5230,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1927,Z6786,Z1927,Z1927⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7226 u10 10) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3639,(R Z7726 u89 89),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3697,Z7762,(R u65 Z115 65)⟩,⟨(R u119 Z1189 119),Z5280,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R Z1975 u70 70),(R Z6837 u89 89),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u113 Z2714 113),(R (R Z7248 u10 10) u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,Z3878,Z359,Z359⟩,⟨(R u32 Z1424 32),(R Z5986 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,(R Z6927 u70 70),Z2141,Z2141⟩,⟨(R (R Z2970 u50 50) u57 57),Z7342,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z657,Z4930,Z657,Z657⟩,⟨(R u32 Z1578 32),Z6290,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),(R Z7016 u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3167,Z7482,Z3167,Z3167⟩⟩,⟨⟨(R Z983 u81 81),Z5077,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1834,(R Z6721 u70 70),Z1834,Z1834⟩,⟨(R u48 Z2405 48),Z7143,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,Z7650,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3760,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u96 Z1238 96),Z5532,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2009 119),Z6860,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2768,(R (R Z7266 u10 10) u74 74),Z2768,Z2768⟩⟩,⟨⟨Z518,Z4604,Z518,Z518⟩,⟨Z1466,(R (R Z6058 u70 70) u89 89),Z1466,Z1466⟩,⟨(R Z2187 u74 74),(R (R Z6960 u70 70) u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),Z7360,(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4970,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1632 32),Z6422,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2315,(R (R Z7043 u10 10) u74 74),Z2315,Z2315⟩,⟨(R u127 (R u119 Z3248 119) 127),(R Z7580 u89 89),(R u127 (R u119 Z3248 119) 127),(R u127 (R u119 Z3248 119) 127)⟩⟩,⟨⟨(R u82 Z1027 82),Z5138,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1860,Z6745,Z1860,Z1860⟩,⟨(R u48 Z2461 48),(R (R Z7181 u10 10) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3524,Z7673,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3813,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1348 82),Z5693,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2048 48),(R Z6889 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2823 119),(R (R Z7286 u10 10) u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z557,Z4779,Z557,Z557⟩,⟨Z1508,Z6138,Z1508,Z1508⟩,⟨Z2219,(R Z6977 u70 70),Z2219,Z2219⟩,⟨Z3055,Z7413,Z3055,Z3055⟩⟩,⟨⟨Z767,Z4997,Z767,Z767⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6506 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2339,Z7076,Z2339,Z2339⟩,⟨Z3331,Z7602,Z3331,Z3331⟩⟩,⟨⟨(R Z1091 u81 81),Z5185,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1901,(R (R Z6763 u10 10) u74 74),Z1901,Z1901⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7200 u10 10) u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3566,(R Z7697 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z320,Z3859,Z320,Z320⟩,⟨Z1385,Z5757,Z1385,Z1385⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6907 u10 10) u70 70) u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2873 119),Z7323,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z616,Z4904,Z616,Z616⟩,⟨(R u32 Z1534 32),(R (R Z6214 u10 10) u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2240,(R Z6995 u70 70),Z2240,Z2240⟩,⟨(R (R Z3128 u57 57) u63 63),(R Z7439 u89 89),(R (R Z3128 u57 57) u63 63),(R (R Z3128 u57 57) u63 63)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5044,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6606,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2361 48),(R Z7121 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3433,Z7632,Z3433,Z3433⟩⟩,⟨⟨Z1148,Z5250,Z1148,Z1148⟩,⟨Z1934,Z6811,Z1934,Z1934⟩,⟨Z2674,(R (R Z7230 u10 10) u74 74),Z2674,Z2674⟩,⟨Z3647,Z7735,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3704,Z7774,(R u65 Z125 65)⟩,⟨(R u119 Z1193 119),Z5303,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1981,Z6842,Z1981,Z1981⟩,⟨(R u113 Z2724 113),(R (R Z7252 u10 10) u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z377,Z4068,Z377,Z377⟩,⟨(R u32 Z1431 32),Z6002,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2161 u10 10),(R Z6933 u70 70),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2979,(R Z7346 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z665,Z4934,Z665,Z665⟩,⟨(R u96 Z1601 96),Z6314,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),(R Z7024 u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3182,(R Z7567 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5092,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1846,(R Z6728 u70 70),Z1846,Z1846⟩,⟨(R u112 Z2429 112),Z7152,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3503,Z7658,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z161,Z3764,Z161,Z161⟩,⟨(R u96 Z1245 96),Z5547,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,Z6864,Z2016,Z2016⟩,⟨Z2775,(R (R Z7271 u10 10) u74 74),Z2775,Z2775⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4745,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1477,(R Z6089 u70 70),Z1477,Z1477⟩,⟨Z2192,(R Z6964 u70 70),Z2192,Z2192⟩,⟨(R u127 Z3026 127),Z7370,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z736,Z4974,Z736,Z736⟩,⟨(R u32 Z1642 32),Z6439,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2327,(R (R Z7047 u10 10) u74 74),Z2327,Z2327⟩,⟨(R u127 (R u119 Z3252 119) 127),(R Z7586 u89 89),(R u127 (R u119 Z3252 119) 127),(R u127 (R u119 Z3252 119) 127)⟩⟩,⟨⟨(R u82 Z1031 82),Z5142,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1867,(R (R Z6749 u10 10) u74 74),Z1867,Z1867⟩,⟨(R u48 Z2471 48),(R (R Z7186 u10 10) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3533,Z7681,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3829,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1362,Z5710,Z1362,Z1362⟩,⟨(R u112 Z2064 112),(R Z6893 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u127 (R u119 Z2833 119) 127),Z7294,(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩⟩,⟨⟨Z562,Z4816,Z562,Z562⟩,⟨(R Z1515 u89 89),Z6162,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2227,(R (R Z6982 u70 70) u89 89),Z2227,Z2227⟩,⟨Z3075,Z7421,Z3075,Z3075⟩⟩,⟨⟨Z772,Z5006,Z772,Z772⟩,⟨Z1712,Z6534,Z1712,Z1712⟩,⟨Z2343,(R Z7096 u89 89),Z2343,Z2343⟩,⟨Z3339,Z7609,Z3339,Z3339⟩⟩,⟨⟨Z1099,Z5198,Z1099,Z1099⟩,⟨Z1911,Z6769,Z1911,Z1911⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R Z7217 u10 10) u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3614,(R Z7704 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z329,Z3863,Z329,Z329⟩,⟨Z1404,Z5903,Z1404,Z1404⟩,⟨Z2113,(R (R (R Z6911 u10 10) u70 70) u74 74),Z2113,Z2113⟩,⟨(R u113 Z2927 113),Z7327,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z622,Z4913,Z622,Z622⟩,⟨(R u96 Z1548 96),(R (R Z6231 u10 10) u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2248 48),(R Z7001 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3133 127),Z7444,(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5060,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1798,Z6646,Z1798,Z1798⟩,⟨(R u112 Z2375 112),(R Z7127 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3439,(R Z7636 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z1160,Z5259,Z1160,Z1160⟩,⟨Z1950,Z6816,Z1950,Z1950⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7235 u10 10) u74 74),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3656,Z7741,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3666,Z7747,(R u65 Z28 65)⟩,⟨(R u119 Z1178 119),Z5264,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1958,Z6828,Z1958,Z1958⟩,⟨(R u49 Z2688 49),(R (R (R Z7240 u10 10) u74 74) u89 89),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z347,Z3870,Z347,Z347⟩,⟨(R Z1410 u89 89),(R (R Z5961 u10 10) u74 74),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2131,(R Z6919 u70 70),Z2131,Z2131⟩,⟨Z2946,Z7333,Z2946,Z2946⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4923,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z6258,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),(R Z7007 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3150,Z7455,Z3150,Z3150⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5065,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1815 u115 115),Z6686,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u112 Z2386 112),Z7132,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3449,(R Z7642 u89 89),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z7807,(R u65 Z130 65)⟩,⟨(R u32 Z1210 32),Z5368,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1995,Z6848,Z1995,Z1995⟩,⟨Z2748,(R (R Z7258 u10 10) u74 74),Z2748,Z2748⟩⟩,⟨⟨(R Z403 u70 70),Z4148,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1446 96),(R Z6030 u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2170,(R Z6939 u70 70),Z2170,Z2170⟩,⟨(R Z2993 u114 114),(R Z7352 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z670,Z4944,Z670,Z670⟩,⟨(R u96 Z1606 96),(R Z6406 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2306,(R Z7035 u70 70),Z2306,Z2306⟩,⟨Z3192,Z7572,Z3192,Z3192⟩⟩,⟨⟨(R u82 Z1017 82),Z5107,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1852,Z6735,Z1852,Z1852⟩,⟨(R u112 Z2434 112),(R (R Z7173 u10 10) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3512,Z7664,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3773,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5660,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2021,Z6881,Z2021,Z2021⟩,⟨(R Z2783 u114 114),(R (R Z7277 u10 10) u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z542,Z4763,Z542,Z542⟩,⟨Z1485,Z6117,Z1485,Z1485⟩,⟨Z2205,(R Z6970 u70 70),Z2205,Z2205⟩,⟨(R u127 Z3037 127),Z7381,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z741,Z4983,Z741,Z741⟩,⟨(R u96 Z1648 96),Z6462,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2332,Z7053,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7592,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5152,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1873,(R (R Z6755 u10 10) u74 74),Z1873,Z1873⟩,⟨(R u112 Z2477 112),(R (R Z7192 u10 10) u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3553,(R Z7689 u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u2 Z264 2),Z3848,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨Z1374,Z5730,Z1374,Z1374⟩,⟨(R u112 Z2073 112),(R Z6899 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2864 u55 55),Z7302,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z590,Z4843,Z590,Z590⟩,⟨(R u32 Z1521 32),(R (R Z6185 u10 10) u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,(R (R Z6987 u70 70) u89 89),Z2232,Z2232⟩,⟨(R Z3099 u128 128),Z7429,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5018,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z6570,Z1749,Z1749⟩,⟨Z2348,Z7108,Z2348,Z2348⟩,⟨Z3395,Z7615,Z3395,Z3395⟩⟩,⟨⟨(R Z1121 u18 18),Z5224,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1922,(R Z6782 u89 89),Z1922,Z1922⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7222 u10 10) u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3619,(R Z7711 u89 89),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3677,Z7752,(R u2 (R u1 Z36 1) 2)⟩,⟨Z1186,Z5269,Z1186,Z1186⟩,⟨(R Z1972 u70 70),(R Z6832 u89 89),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R (R Z7245 u10 10) u74 74) u89 89),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z351,Z3875,Z351,Z351⟩,⟨(R u32 Z1414 32),Z5969,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2136,(R Z6924 u70 70),Z2136,Z2136⟩,⟨Z2965,Z7338,Z2965,Z2965⟩⟩,⟨⟨Z653,Z4927,Z653,Z653⟩,⟨(R u32 Z1574 32),Z6274,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2273 112),(R Z7013 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3164,Z7473,Z3164,Z3164⟩⟩,⟨⟨Z968,Z5069,Z968,Z968⟩,⟨Z1821,(R Z6716 u70 70),Z1821,Z1821⟩,⟨(R u112 Z2390 112),Z7137,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3455,Z7646,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3756,Z7815,(R u2 Z153 2)⟩,⟨(R u96 Z1229 96),Z5391,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2004,Z6854,Z2004,Z2004⟩,⟨(R Z2755 u50 50),(R (R Z7263 u10 10) u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u65 Z450 65),Z4492,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1456 96),(R Z6042 u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2184 u74 74),(R Z6944 u70 70),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z2998 u114 114),Z7356,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z695,Z4967,Z695,Z695⟩,⟨(R u32 Z1628 32),Z6414,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2312,(R (R Z7040 u10 10) u74 74),Z2312,Z2312⟩,⟨(R Z3207 u128 128),Z7577,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1023,Z5127,Z1023,Z1023⟩,⟨Z1857,Z6740,Z1857,Z1857⟩,⟨(R u48 Z2456 48),(R (R Z7178 u10 10) u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3519,Z7668,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3799,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1328 u10 10) u18 18),Z5674,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u48 Z2035 48),(R Z6885 u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2817 119),(R (R Z7282 u10 10) u74 74),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z551,Z4775,Z551,Z551⟩,⟨Z1502,(R Z6126 u89 89),Z1502,Z1502⟩,⟨Z2212,(R Z6974 u70 70),Z2212,Z2212⟩,⟨(R Z3049 u115 115),Z7397,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z762,Z4994,Z762,Z762⟩,⟨(R u96 Z1653 96),(R Z6494 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2336,(R Z7071 u89 89),Z2336,Z2336⟩,⟨Z3324,Z7597,Z3324,Z3324⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5178,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6759 u10 10) u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2483 112),(R (R Z7196 u10 10) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3560,(R Z7694 u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z308,Z3856,Z308,Z308⟩,⟨Z1379,Z5744,Z1379,Z1379⟩,⟨Z2084,(R (R (R Z6904 u10 10) u70 70) u74 74),Z2084,Z2084⟩,⟨(R u119 Z2869 119),Z7320,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z612 u74 74),Z4860,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1531 32),(R (R Z6198 u10 10) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2237,(R Z6992 u70 70),Z2237,Z2237⟩,⟨Z3105,(R Z7435 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5031,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z6579,Z1765,Z1765⟩,⟨(R u48 Z2352 48),Z7117,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3427,Z7626,Z3427,Z3427⟩⟩,⟨⟨(R u82 Z1134 82),Z5236,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1930,(R Z6807 u89 89),Z1930,Z1930⟩,⟨Z2671,(R (R (R Z7227 u10 10) u74 74) u89 89),Z2671,Z2671⟩,⟨Z3642,(R Z7732 u89 89),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3699,Z7767,(R u65 Z116 65)⟩,⟨(R u119 Z1190 119),Z5286,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R Z1976 u70 70),(R Z6838 u89 89),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7249 u10 10) u74 74),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z360,Z3879,Z360,Z360⟩,⟨(R u32 Z1425 32),Z5990,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2142,(R Z6929 u70 70),Z2142,Z2142⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7343 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z658,Z4931,Z658,Z658⟩,⟨(R u32 Z1580 32),Z6298,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),(R Z7017 u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3176,Z7486,Z3176,Z3176⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5078,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1843,(R Z6722 u70 70),Z1843,Z1843⟩,⟨(R u48 Z2408 48),Z7144,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3498,Z7651,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3761,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u96 Z1241 96),Z5537,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2010,Z6861,Z2010,Z2010⟩,⟨Z2769,(R (R Z7267 u10 10) u74 74),Z2769,Z2769⟩⟩,⟨⟨Z519,Z4734,Z519,Z519⟩,⟨Z1471,(R Z6062 u70 70),Z1471,Z1471⟩,⟨(R Z2188 u74 74),(R Z6961 u70 70),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),Z7361,(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4971,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1633 32),Z6426,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2318,(R (R Z7044 u10 10) u74 74),Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R Z7581 u89 89),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u82 Z1028 82),Z5139,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1863,Z6746,Z1863,Z1863⟩,⟨(R u48 Z2462 48),(R (R Z7182 u10 10) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3525,Z7677,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3817,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1351 82),Z5695,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u48 Z2050 48),(R (R Z6890 u70 70) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 (R u119 Z2827 119) 127),(R (R Z7290 u10 10) u74 74),(R u127 (R u119 Z2827 119) 127),(R u127 (R u119 Z2827 119) 127)⟩⟩,⟨⟨Z559,Z4787,Z559,Z559⟩,⟨Z1512,Z6146,Z1512,Z1512⟩,⟨Z2223,(R Z6979 u70 70),Z2223,Z2223⟩,⟨Z3056,Z7414,Z3056,Z3056⟩⟩,⟨⟨Z768,Z4999,Z768,Z768⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6510 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2340,Z7079,Z2340,Z2340⟩,⟨Z3333,Z7603,Z3333,Z3333⟩⟩,⟨⟨(R Z1093 u81 81),Z5195,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1905,Z6766,Z1905,Z1905⟩,⟨(R u113 Z2515 113),(R (R Z7201 u10 10) u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R Z7699 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3860,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1394,Z5759,Z1394,Z1394⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6908 u10 10) u70 70) u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2892 u128 128),Z7324,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z617 u74 74),Z4907,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),(R (R Z6226 u10 10) u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2241,(R Z6996 u70 70),Z2241,Z2241⟩,⟨(R Z3130 u57 57),(R Z7441 u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u82 Z920 82),Z5057,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6622,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2362 48),(R Z7122 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3434,(R Z7633 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z1149,Z5252,Z1149,Z1149⟩,⟨Z1943,Z6812,Z1943,Z1943⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7231 u10 10) u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3649,Z7738,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3706,Z7775,(R u65 Z126 65)⟩,⟨(R u119 Z1194 119),Z5304,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1984,Z6843,Z1984,Z1984⟩,⟨(R u113 Z2725 113),(R (R Z7254 u10 10) u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z378,Z4084,Z378,Z378⟩,⟨(R u32 Z1432 32),Z6006,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2162 u10 10),(R Z6934 u70 70),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2984,(R Z7347 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z666,Z4935,Z666,Z666⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6315,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2287 112),(R Z7028 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3184,Z7568,Z3184,Z3184⟩⟩,⟨⟨Z989,Z5097,Z989,Z989⟩,⟨Z1847,(R Z6729 u70 70),Z1847,Z1847⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7155,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3505,Z7659,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z184,Z3765,Z184,Z184⟩,⟨(R u96 Z1247 96),Z5549,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2017 119),Z6866,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2776,(R (R Z7272 u10 10) u74 74),Z2776,Z2776⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4751,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1480,(R Z6090 u70 70),Z1480,Z1480⟩,⟨Z2201,(R Z6965 u70 70),Z2201,Z2201⟩,⟨Z3029,Z7372,Z3029,Z3029⟩⟩,⟨⟨Z737,Z4976,Z737,Z737⟩,⟨(R u96 Z1643 96),Z6442,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2328,(R (R Z7048 u10 10) u74 74),Z2328,Z2328⟩,⟨(R u127 (R u119 Z3254 119) 127),(R Z7587 u89 89),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨Z1040,Z5143,Z1040,Z1040⟩,⟨Z1868,(R (R Z6751 u10 10) u74 74),Z1868,Z1868⟩,⟨(R u112 Z2472 112),(R (R Z7187 u10 10) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3534,Z7685,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3830,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨Z1363,Z5712,Z1363,Z1363⟩,⟨(R u112 Z2065 112),(R Z6894 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7295,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z563,Z4817,Z563,Z563⟩,⟨(R Z1517 u89 89),Z6166,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2228,(R (R Z6983 u70 70) u89 89),Z2228,Z2228⟩,⟨Z3077,Z7422,Z3077,Z3077⟩⟩,⟨⟨Z773,Z5007,Z773,Z773⟩,⟨(R u2 Z1725 2),Z6535,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨Z2344,Z7098,Z2344,Z2344⟩,⟨Z3384,Z7610,Z3384,Z3384⟩⟩,⟨⟨Z1104,Z5202,Z1104,Z1104⟩,⟨Z1912,Z6774,Z1912,Z1912⟩,⟨Z2628,(R (R Z7218 u10 10) u74 74),Z2628,Z2628⟩,⟨Z3615,(R Z7705 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z335,Z3864,Z335,Z335⟩,⟨Z1406,Z5943,Z1406,Z1406⟩,⟨Z2115,(R (R (R Z6912 u10 10) u70 70) u74 74),Z2115,Z2115⟩,⟨(R u113 Z2930 113),Z7329,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z628,Z4915,Z628,Z628⟩,⟨(R u96 Z1556 96),Z6241,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),(R Z7002 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3138,Z7446,Z3138,Z3138⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5061,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1800,Z6666,Z1800,Z1800⟩,⟨(R u112 Z2376 112),Z7128,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3443,(R Z7637 u89 89),Z3443,Z3443⟩⟩,⟨⟨(R Z1172 u55 55),Z5260,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1951,Z6817,Z1951,Z1951⟩,⟨(R Z2680 u114 114),(R (R Z7236 u10 10) u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3658,Z7742,Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34557 ok34557)
