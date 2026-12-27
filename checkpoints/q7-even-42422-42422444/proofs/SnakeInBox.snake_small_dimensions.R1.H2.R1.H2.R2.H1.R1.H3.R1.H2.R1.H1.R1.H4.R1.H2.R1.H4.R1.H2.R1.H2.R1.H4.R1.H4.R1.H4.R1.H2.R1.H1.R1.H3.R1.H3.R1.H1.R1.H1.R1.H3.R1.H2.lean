import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s30389 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7895891089861657165840) (lf 2113540) (lf 2113540)) (node (lf 97318121824421) (lf 8855392017465150701620) (lf 97318121824421) (lf 97318121824421)) (node (lf 181425459019851) (lf 7231862345302922264590) (lf 181425459019851) (lf 181425459019851)) (node (lf 9298240007368016167084) (lf 891803993603883046) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1946296325) (lf 7379409281792660979736) (lf 1946296325) (lf 1946296325)) (node (lf 8781442908838841073806) (lf 1044923634168954900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369477) (lf 7305649324896429572116) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440393785) (lf 8560235113882099269700) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1252030385236410391) (lf 7527055294175667142684) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325099) (lf 1044942876494856260) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066955) (lf 882798995519864854) (lf 122610245066955) (lf 122610245066955)) (lf 3522833)) (node (node (lf 52228882915351) (lf 7822257243650597011486) (lf 52228882915351) (lf 52228882915351)) (node (lf 1663171) (lf 8781388844198808289288) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1044919783864991770) (lf 15638241445) (lf 15638241445)) (lf 3457359))) (node (node (node (lf 2483200005) (lf 8043492064049366286352) (lf 2483200005) (lf 2483200005)) (node (lf 8560118009301034123400) (lf 8855365006862502707272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7315497029) (lf 1062942980078141454) (lf 7315497029) (lf 7315497029)) (node (lf 140203907735759) (lf 891820489767960644) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1215997190170869775) (lf 7379481339386699038744) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11879686289) (lf 93469294149658) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 1062942980480794644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139653681987770) (lf 8560235114981610897478) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 1253401) (lf 9150422815860589019164) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 115459526393938) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 7748542320551616135190) (lf 8389369885) (lf 8389369885)) (lf 3244315)) (node (node (lf 270365) (lf 8855364983772758523934) (lf 270365) (lf 270365)) (node (lf 8412634141899923931268) (lf 93467616133128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621357445551554600) (lf 1071950180809293860) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 8043564121643404345360) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723173) (lf 945844441561317384) (lf 59927477723173) (lf 59927477723173)) (node (lf 122609439695047) (lf 891790799464349710) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 1044946175633719370) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 7896125281440327368728) (lf 1187857) (lf 1187857)) (node (lf 12685058213) (lf 945846092506480676) (lf 12685058213) (lf 12685058213)) (node (lf 122609976533143) (lf 8707773011286746021908) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056889) (lf 945866980341727306) (lf 1056889) (lf 1056889))) (node (node (lf 32437673631771) (lf 6715371534432717832222) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 639585921796259848) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 82471291879446) (lf 8523603999) (lf 8523603999)) (lf 3457321)) (node (node (lf 99517145063557) (lf 7600959370658021179432) (lf 99517145063557) (lf 99517145063557)) (node (lf 7896134315035445444742) (lf 909801899438981128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941739) (lf 8781559996377811468324) (lf 1941739) (lf 1941739)) (lf 3252619))) (node (node (node (lf 9740205152083657170948) (lf 9298086833846011674640) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 34637770711055) (lf 945844441963970574) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448841) (lf 1071934784425279502) (lf 5436448841) (lf 5436448841)) (node (lf 8389566549) (lf 129753781551212) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182981059645553156100) (lf 8043492070646436053020) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639513) (lf 108863060975686) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 8559982887014198624278) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 1071972167954841682) (lf 3514795) (lf 3514795))) (node (node (lf 981886983952621706) (lf 7600842271570151194654) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 499761) (lf 8559964864919107715080) (lf 499761) (lf 499761)) (node (lf 1827037) (lf 93468824092698) (lf 1827037) (lf 1827037)) (lf 3293509)) (node (node (lf 100616656707719) (lf 7822347323339725979692) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906183) (lf 666610817961197582) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639378441399271468) (lf 909820594357878822) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 878288799225069596)))) (node (node (node (node (lf 1138823) (lf 6862891436130552741904) (lf 1138823) (lf 1138823)) (node (lf 97318121824393) (lf 7896107283534492270646) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 738668411999256590) (lf 129207314784459) (lf 129207314784459)) (node (lf 9298240007367613317292) (lf 909818392113397798) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5167751185) (lf 8043492068447412797464) (lf 5167751185) (lf 5167751185)) (node (lf 1450033) (lf 88520619114516) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 738671710668357652) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200363192) (lf 1044942873474957380) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 100615985504407) (lf 8855247889082935050268) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550758555) (lf 945864784204152902) (lf 12550758555) (lf 12550758555)) (node (lf 14967070875) (lf 1044928582105497622) (lf 14967070875) (lf 14967070875)) (lf 3277077)) (node (node (lf 34636696838159) (lf 9150422816960100646942) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459208065542299652) (lf 7453232278088559411208) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1062977070777794724) (lf 765703207124254756) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 7379454313390888255504) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 88521021857818) (lf 102815948431499) (lf 102815948431499)) (node (lf 120960038027460) (lf 7305793436785970806798) (lf 120960038027460) (lf 120960038027460)) (node (lf 140203773485231) (lf 1062957275608350788) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87420906365067) (lf 9150395792063801491480) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686353) (lf 945844442769276954) (lf 16174686353) (lf 16174686353)) (node (lf 990910679573102740) (lf 7305793440084505690132) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 14020102025498287898684) (lf 945864781318471750) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 84628054252200188107210760) (lf 8043681221830785957916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 127554154315880) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 909809596020375574) (lf 14832853149) (lf 14832853149)) (lf 3490079)) (node (node (lf 1319069) (lf 9371909846634584522782) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 882780301540491272) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 132506789388457) (lf 7453367401470543560740) (lf 132506789388457) (lf 132506789388457)) (lf 3244397))) (node (node (node (lf 1122313) (lf 8043618164838932889616) (lf 1122313) (lf 1122313)) (node (lf 103915460059301) (lf 88519813791752) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532717199) (lf 909805197973864462) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279994892218925104) (lf 111062083878986) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 97316511015049) (lf 9371909843336049639448) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 93469629751334) (lf 1499191) (lf 1499191)) (node (lf 972895731106496662) (lf 8707809040083765051412) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105593) (lf 1044946172144058442) (lf 2105593) (lf 2105593))) (node (node (lf 1270046982769180699) (lf 7895963155152276619294) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325103) (lf 765693309640409096) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 738675009203240986) (lf 14967070879) (lf 14967070879)) (lf 3359035)) (node (node (lf 1026919682631073957) (lf 9298059825442386935848) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1646665) (lf 8781695088973470040072) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 945846089486581796) (lf 16040943819) (lf 16040943819)) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 6862891440528599253016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403519221931) (lf 88520216444942) (lf 131403519221931) (lf 131403519221931)) (node (lf 1728595) (lf 7231799298206673846292) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 7453376426261984362564) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117108525670533) (lf 9371657643955939688476) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 115460130480210) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 7231862349700968775702) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 1071986461606002796) (lf 3293449) (lf 3293449))) (node (node (lf 6241361947) (lf 6862999530218191224862) (lf 6241361947) (lf 6241361947)) (node (lf 1564857) (lf 7231817306008113594376) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 882790197145141274) (lf 1810649) (lf 1810649)) (lf 3227975)) (node (node (lf 1035927981531660455) (lf 7896026214343152943150) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502109321) (lf 7305586271203111387150) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639725) (lf 93469629382694) (lf 139104127639725) (lf 139104127639725)) (lf 878304192522305566)))) (node (node (node (node (lf 1089541) (lf 7895909104260166680592) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 9150666024534118629430) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478226456770) (lf 8707610878401625505806) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 69826438094895) (lf 945847189132427302) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1207006483456327684) (lf 6420223625954293252120) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 3288670225) (lf 882794047717539862) (lf 3288670225) (lf 3288670225)) (node (lf 119311307530437) (lf 7748380189865518874644) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114833115) (lf 1071964471373447236) (lf 17114833115) (lf 17114833115))) (node (node (lf 118208171532423) (lf 7896026204447548293148) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094124077) (lf 108862456643654) (lf 4094124077) (lf 4094124077)) (node (lf 14698504347) (lf 93468555657238) (lf 14698504347) (lf 14698504347)) (lf 3326231)) (node (node (lf 87421577519247) (lf 7896107270340352737310) (lf 87421577519247) (lf 87421577519247)) (node (lf 125907840344261) (lf 882798994580340744) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 7748380198661611896868) (lf 16040911047) (lf 16040911047)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 6420241635954756255760) (lf 13221798021) (lf 13221798021)) (node (lf 837765199746654346) (lf 725162012505718792) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 8781532962685419290638) (lf 1695823) (lf 1695823)) (node (lf 131407143362735) (lf 909835987789103174) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 96217938911367) (lf 8855256894083166552088) (lf 96217938911367) (lf 96217938911367)) (node (lf 1523892) (lf 1071945232335880218) (lf 1523892) (lf 1523892)) (node (lf 65426781003799) (lf 882786898610257940) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153060608667254972) (lf 8781713137456840015942) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 119307280507029) (lf 8043708243428550230044) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091053) (lf 765690011105476616) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 945838392905187350) (lf 16980353229) (lf 16980353229)) (lf 3227941)) (node (node (lf 29140078370853) (lf 9371927861033094037534) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 8560181037701221892104) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789159081) (lf 7453376408669798318116) (lf 132506789159081) (lf 132506789159081)) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 8043681215233716191248) (lf 22541666164741) (lf 22541666164741)) (node (lf 846773498580123812) (lf 725164211931660302) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1071978770998051014) (lf 945833994858676238) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153054011731837160) (lf 115460130373714) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 6641539521041959993372) (lf 1220629) (lf 1220629)) (node (lf 12416639127) (lf 909818394999078950) (lf 12416639127) (lf 12416639127)) (node (lf 5973385289) (lf 8781695095570539806740) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 111058594201674) (lf 3219847) (lf 3219847))) (node (node (lf 87421711769739) (lf 7527046288075924013086) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819292319) (lf 8781316786604770230280) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 747682208323780634) (lf 17114587343) (lf 17114587343)) (lf 3440961)) (node (node (lf 1368103) (lf 7527055302971760164908) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 1062924286769856520) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 1044925281423130660) (lf 15772246187) (lf 15772246187)) (lf 3441021))) (node (node (node (lf 7379454317793767399556) (lf 8043483061248158040088) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384971431) (lf 738678859507204116) (lf 131403384971431) (lf 131403384971431)) (node (lf 6107619411) (lf 675621315885056020) (lf 6107619411) (lf 6107619411)) (node (lf 69827109511255) (lf 8781541999571487998020) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 954862087519273109) (lf 9150341751067296202780) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416524441) (lf 11409457185) (lf 12416524441) (lf 12416524441)) (node (lf 50033349713947) (lf 8781388851895389683734) (lf 50033349713947) (lf 50033349713947)) (lf 3293453)) (node (node (lf 846764701413228692) (lf 7896026205547059920926) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1548465) (lf 8707556831907562078216) (lf 1548465) (lf 1548465)) (node (lf 1892581) (lf 891797396399898650) (lf 1892581) (lf 1892581)) (lf 3457353)) (node (node (lf 1384489) (lf 9150485876150976970798) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 675618017215954958) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091597) (lf 7748515307749944885286) (lf 139104396091597) (lf 139104396091597)) (lf 6198790635077291409424)))) (node (node (node (node (lf 4630585349) (lf 6862900443329807499280) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 9150566947541339553850) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 891806194237751310) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 1062940779310055462) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25840603766799) (lf 7527028270378879615000) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702697) (lf 88520753315862) (lf 11879702697) (lf 11879702697)) (node (lf 117112149942421) (lf 891806194640404500) (lf 117112149942421) (lf 117112149942421)) (node (lf 139654890078426) (lf 8707773038774536716358) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 963857191877664902) (lf 7600896313666168111132) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107765) (lf 1071967772794011722) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 882787998121885718) (lf 8389369947) (lf 8389369947)) (lf 3473689)) (node (node (lf 8191210140627843104910) (lf 7896125284738862252062) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 1044928581165973512) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 891806195714146340) (lf 1908841) (lf 1908841)) (lf 3490145))) (node (node (node (lf 11208302727) (lf 7895981161854204739600) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064422538) (lf 93469294002184) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 61028197523471) (lf 7748524301755060109326) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855513644349823500462) (lf 1071965574374735942) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 7527172385566955733016) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 93469495533604) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 8707754996888236507156) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718399) (lf 8560235117180634153034) (lf 17114718399) (lf 17114718399))) (node (node (lf 7969822190145161576596) (lf 9150566931048665137180) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 8559928836122088685576) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 8781713111068560949270) (lf 6376087631) (lf 6376087631)) (lf 3211559)) (node (node (lf 1315079681447600132) (lf 7379517376979811090472) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 127007083520135) (lf 7748542312855034740744) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150634525732254580904) (lf 891802893958037540) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 7896125277042280857616) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763674276) (lf 882794047180668942) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1071978770998018190) (lf 1044913186661007374) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 974965) (lf 127554758279272) (lf 974965) (lf 974965))) (node (node (lf 46732801187861) (lf 7526983236581629083676) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096552431766) (lf 1071947981584711718) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384969) (lf 1062930883839623188) (lf 14564384969) (lf 14564384969)) (node (lf 3318163) (lf 1044950570190569554) (lf 3318163) (lf 3318163))) (node (node (lf 837756402579759242) (lf 8855211861385427648542) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325151) (lf 7231799291609604079624) (lf 17114325151) (lf 17114325151)) (node (lf 778321) (lf 945849390571601946) (lf 778321) (lf 778321)) (lf 3547567)) (node (node (lf 161631833489447) (lf 7527172396562072010796) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135754527527676485861384) (lf 7305577264003856629774) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722466349) (lf 1071946879187402788) (lf 62129722466349) (lf 62129722466349)) (lf 3359103))) (node (node (node (lf 11476885643) (lf 6198817661073102192664) (lf 11476885643) (lf 11476885643)) (node (lf 131404458746023) (lf 882794047583322132) (lf 131404458746023) (lf 131404458746023)) (node (lf 117661972979906) (lf 693635714394570772) (lf 117661972979906) (lf 117661972979906)) (node (lf 7986667575) (lf 8560199085085080240196) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650343447) (lf 7822194192156302082076) (lf 30238650343447) (lf 30238650343447)) (node (lf 172627486801979) (lf 17248370806) (lf 172627486801979) (lf 172627486801979)) (node (lf 14832853203) (lf 7305658333195195957270) (lf 14832853203) (lf 14832853203)) (lf 3293455)) (node (node (lf 990895282853224596) (lf 9371765731446508404766) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1450145) (lf 765702105733562376) (lf 1450145) (lf 1450145)) (node (lf 1925315) (lf 8707809043382299934746) (lf 1925315) (lf 1925315)) (lf 3244363)) (node (node (lf 57727112241189) (lf 8855364992568851546158) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 8707556835206096961550) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127590573) (lf 7453376409769309945894) (lf 139104127590573) (lf 139104127590573)) (lf 6862873421732043227152))))) (node (node (node (node (node (lf 1106053) (lf 5829873768000938803216) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 9298113875234985246772) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 7453223274187839537166) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855504637150434525356) (lf 8560199068592405823526) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5167521797) (lf 7600770210677578252312) (lf 5167521797) (lf 5167521797)) (node (lf 8781505959783715651726) (lf 1062938032678469652) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135158341) (lf 7453223277486374420500) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440295481) (lf 8707809066472044118084) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1252047977422454807) (lf 7600842270470639566876) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325083) (lf 107762944999492) (lf 12819325083) (lf 12819325083)) (node (lf 14967070931) (lf 891806194774622230) (lf 14967070931) (lf 14967070931)) (lf 3178773)) (node (node (lf 34636696870927) (lf 7896044219945569435678) (lf 34636696870927) (lf 34636696870927)) (node (lf 1728707) (lf 738665113464373256) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1062934182374506522) (lf 15906676933) (lf 15906676933)) (lf 3277139))) (node (node (node (lf 4630683653) (lf 6346436645261274316816) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034107016) (lf 9371873840927309676616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793849541) (lf 1071950179332898830) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735727) (lf 909834888277475396) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1216014782356914191) (lf 7600842268271616311320) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16174686381) (lf 882794047985975322) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573217428) (lf 1071950179735552020) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2072701) (lf 8707809067571555745862) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 9297996768450533867548) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 115459526410322) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 8560199059796312801302) (lf 14832853205) (lf 14832853205)) (lf 3277083)) (node (node (lf 270361) (lf 9150512888952648220702) (lf 270361) (lf 270361)) (node (lf 8412670170696942895236) (lf 7305793433487435923464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621361843598065704) (lf 93469495164964) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3309929))) (node (node (node (lf 11208417415) (lf 8855220860888101011472) (lf 11208417415) (lf 11208417415)) (node (lf 7315234853) (lf 1044923633363648520) (lf 7315234853) (lf 7315234853)) (node (lf 131405532717255) (lf 7748542316153569624078) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 1062960574143234122) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973577) (lf 7822347312344609701912) (lf 1140973577) (lf 1140973577)) (node (lf 12685058197) (lf 1044925284308811812) (lf 12685058197) (lf 12685058197)) (node (lf 999917878962176198) (lf 909808496374530068) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1056881) (lf 8707908148962381332554) (lf 1056881) (lf 1056881))) (node (node (lf 50029859676187) (lf 6862945487022662680606) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 5534689829625983565832) (lf 8523341871) (lf 8523341871)) (node (lf 14967070935) (lf 7231862351899992031258) (lf 14967070935) (lf 14967070935)) (lf 3506473)) (node (node (lf 99517413499013) (lf 8043681228427855724584) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 8707809033486695284744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 909817292467552292) (lf 15906726091) (lf 15906726091)) (lf 3408249))) (node (node (node (lf 92918464454789) (lf 5829873772398985314328) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049777679) (lf 1044923633766301710) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 1071934784559497230) (lf 5436448785) (lf 5436448785)) (node (lf 8389566517) (lf 130853293162606) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339658901) (lf 8855148809891132719132) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 111062084231242) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 8707556839604143472662) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 8781713156148537688168) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 7895990176750040891422) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 8707538817509052563464) (lf 466993) (lf 466993)) (node (lf 1827033) (lf 7305793443383040573466) (lf 1827033) (lf 1827033)) (lf 3342661)) (node (node (lf 127005875314855) (lf 8855392013067104190508) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502125705) (lf 666610818095415310) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057873101) (lf 945849391376908326) (lf 132507057873101) (lf 132507057873101)) (lf 878304192388087836)))) (node (node (node (node (lf 1597575) (lf 7379400270195359711248) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 8855401025763917086774) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410282221707) (lf 738668412133474318) (lf 120410282221707) (lf 120410282221707)) (node (lf 1957999) (lf 8707809049979369701414) (lf 1957999) (lf 1957999))) (node (node (lf 5167620101) (lf 8855148807692109463576) (lf 5167620101) (lf 5167620101)) (node (lf 3288719405) (lf 725164212468531222) (lf 3288719405) (lf 3288719405)) (node (lf 51132995510293) (lf 765703206050512916) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200232120) (lf 1044942873609175108) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 118208171548823) (lf 9150395794262824747036) (lf 118208171548823) (lf 118208171548823)) (node (lf 1532075) (lf 1044943976006484038) (lf 1532075) (lf 1532075)) (node (lf 14698569931) (lf 1062942980615012374) (lf 14698569931) (lf 14698569931)) (lf 3326229)) (node (node (lf 52228882882575) (lf 9297996769550045495326) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459212463588810756) (lf 7748380183268449107976) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16040927463) (lf 7231871364596804927524) (lf 16040927463) (lf 16040927463)) (lf 3473755))) (node (node (node (lf 13221568645) (lf 7600815242275805528080) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 11409825921) (lf 129205167038635) (lf 129205167038635)) (node (lf 129756131049668) (lf 7748515294555805351950) (lf 129756131049668) (lf 129756131049668)) (node (lf 131407411798191) (lf 1071964474863108164) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 96216999387275) (lf 9297969744653746339864) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550856885) (lf 1157540563290570778) (lf 12550856885) (lf 12550856885)) (node (lf 1761367) (lf 7453367392674450538516) (lf 1761367) (lf 1761367)) (node (lf 114852675792886373586534460) (lf 8707908146763358076998) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107194376) (lf 7600977378459460927516) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058205) (lf 130852689199214) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 8560235088593331830806) (lf 14832804045) (lf 14832804045)) (lf 3522847)) (node (node (lf 1319065) (lf 8855419026968287068190) (lf 1319065) (lf 1319065)) (node (lf 179225630408775) (lf 882780301674709000) (lf 179225630408775) (lf 179225630408775)) (node (lf 128108474212521) (lf 8781532974780047196196) (lf 128108474212521) (lf 128108474212521)) (lf 3309933))) (node (node (node (lf 13745036271621) (lf 7527172381168909221904) (lf 13745036271621) (lf 13745036271621)) (node (lf 130303739125925) (lf 88519813808136) (lf 130303739125925) (lf 130303739125925)) (node (lf 131406606491847) (lf 8560235084195285319694) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192107241) (lf 1044950573680230482) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87970662170760) (lf 6198817663272125448220) (lf 87970662170760) (lf 87970662170760)) (node (lf 65425170161687) (lf 141298654036006) (lf 65425170161687) (lf 65425170161687)) (node (lf 999917878962077846) (lf 8781596016378737475604) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2105585) (lf 1062960570519355466) (lf 2105585) (lf 2105585))) (node (node (lf 1270064574955225115) (lf 8043537107742221467678) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325087) (lf 7231790284410349322248) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 7231871359099246788634) (lf 14967038159) (lf 14967038159)) (lf 3350935)) (node (node (lf 1026915284316102788) (lf 9371846801737359360040) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 44535120453701) (lf 1044909888126124040) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 945846089620799524) (lf 16040943787) (lf 16040943787)) (lf 3219847))) (node (node (node (lf 7379454313395251101828) (lf 7379400274593406222360) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318524477583) (lf 88520216461326) (lf 97318524477583) (lf 97318524477583)) (node (lf 50033618231379) (lf 7453160227091591118868) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 7748524331441874059332) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136348821) (lf 6862945485923151052828) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 127554758647912) (lf 12416622761) (lf 12416622761)) (node (lf 9150562459341049888920) (lf 7453223278585886048278) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3326217)) (node (node (lf 85837127663781805736280084) (lf 8855247890182446678046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 7305604282303086018568) (lf 1564849) (lf 1564849)) (node (lf 1810593) (lf 882790197279359002) (lf 1810593) (lf 1810593)) (lf 3293511)) (node (node (lf 1035923583082487942) (lf 9371765740242601426990) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595131529) (lf 7453160223793056235534) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 93469629399078) (lf 130307900154029) (lf 130307900154029)) (lf 963886881576763476)))) (node (node (node (node (lf 73733) (lf 8043483056850111528976) (lf 73733) (lf 73733)) (node (lf 97318121808009) (lf 8043699252721969889338) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634004080183119200394) (lf 747675611254013966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1648379043718479918) (lf 1044926380800540710) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1207006484530069508) (lf 6715371531134182948888) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 7583703081) (lf 891801246972297238) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530389) (lf 747678909788897300) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980336827) (lf 107760059318340) (lf 16980336827) (lf 16980336827))) (node (node (lf 118209782210711) (lf 8043600157037493141532) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 945866983227408458) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 7305793441184017317910) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375385)) (node (node (lf 7010483411371519295630) (lf 8043681222930297585694) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125908377215173) (lf 891806193835098120) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 747687705881919524) (lf 16040911015) (lf 16040911015)) (lf 3408225))) (node (node (node (lf 882795696851320965) (lf 7379472327789397770256) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1053944579064430763) (lf 725164211529007112) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 61028197556295) (lf 882783600075374606) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773255855) (lf 945864784808132678) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113810124955783) (lf 9150404799263056248856) (lf 113810124955783) (lf 113810124955783)) (node (lf 1523894) (lf 88521021751322) (lf 1523894) (lf 1523894)) (node (lf 65426780905495) (lf 882786898744475668) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093889002893308837950) (lf 1062958371496099910) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 119307280507017) (lf 8043735265026314502172) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091037) (lf 7231763262812585050120) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 945838393039405078) (lf 14832738461) (lf 14832738461)) (lf 3309861)) (node (node (lf 1315079681447624741) (lf 7379481348182792060968) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486189767) (lf 8707754990291166740488) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052579048063176) (lf 8560181053094384680996) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342703))) (node (node (node (lf 40133852209157) (lf 9150485859658302554128) (lf 40133852209157) (lf 40133852209157)) (node (lf 8707709976289488486564) (lf 738678859104550926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 999912930287337614) (lf 945833994992893966) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011731837104) (lf 115460130390098) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 15944596496389) (lf 6715326497336932417564) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819292327) (lf 945847192018108454) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 1044916485195890708) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 8707908153360427843666) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558603) (lf 7822194193255813709854) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325175) (lf 666607519426314248) (lf 17114325175) (lf 17114325175)) (node (lf 14966972575) (lf 747682208457998362) (lf 14966972575) (lf 14966972575)) (lf 3473729)) (node (node (lf 30239724216359) (lf 7527082324569524437036) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 1071931486024613896) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1062939679798427684) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 10403045515) (lf 8855139800492854706200) (lf 10403045515) (lf 10403045515)) (node (lf 131404458746027) (lf 747686058761961492) (lf 131404458746027) (lf 131404458746027)) (node (lf 1522266157846528083) (lf 765696608980647956) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511223) (lf 891820486144081988) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 954862087250813060) (lf 6862963500321660567580) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711622825) (lf 11409825908) (lf 16711622825) (lf 16711622825)) (node (lf 12765570287955625001034) (lf 738672810045767702) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326221)) (node (node (lf 990879889489084564) (lf 8043600158137004769310) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1548449) (lf 8781343808202534502408) (lf 1548449) (lf 1548449)) (node (lf 1925349) (lf 891797396534116378) (lf 1925349) (lf 1925349)) (lf 3539273)) (node (node (lf 26940786663461) (lf 7600977388355065577518) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258696) (lf 675618017350172686) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091565) (lf 8781532975879558823974) (lf 139104396091565) (lf 139104396091565)) (lf 6346364587667236257808)))) (node (node (node (node (lf 172037) (lf 7379409277394614468624) (lf 172037) (lf 172037)) (node (lf 128104984289417) (lf 9298140900131284402234) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551710789) (lf 909820592747266062) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735783) (lf 1071947978564812838) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43432789811215) (lf 7600815246673852039192) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702673) (lf 88520753332246) (lf 11879702673) (lf 11879702673)) (node (lf 119311307415701) (lf 909820593149919252) (lf 119311307415701) (lf 119311307415701)) (node (lf 139654890078394) (lf 8781560015069509140550) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 963870386419859607) (lf 7822257242551085383708) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094009373) (lf 111061479882826) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 882787998256103446) (lf 6241869853) (lf 6241869853)) (lf 3490073)) (node (node (lf 8191210140627843072142) (lf 8043699237328807100446) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840311429) (lf 1062942979675488264) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642313) (lf 909820594223661092) (lf 66528037642313) (lf 66528037642313)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 7379481334988652527632) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 882794046778015752) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 8560181040999756775438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762365821102) (lf 108863060607046) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7600842271574581174410) (lf 7822320290746845429784) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11363716799950966136852) (lf 882795697723179044) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 122609976631495) (lf 891794097865015316) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153061708313116862) (lf 8707809069770579001418) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 7969822190145161576584) (lf 9298140883638609985564) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341791) (lf 8707502788712033533960) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 1062931983217033238) (lf 8523604059) (lf 8523604059)) (lf 3227943)) (node (node (lf 99517413531813) (lf 7600878305864728363048) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023109831) (lf 8560199052099731406856) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579047833768) (lf 891802894092255268) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 7896134284241535614992) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877965025444) (lf 1157532865903755278) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465225) (lf 1044913186795225102) (lf 5436465225) (lf 5436465225)) (node (lf 958547) (lf 127554758295656) (lf 958547) (lf 958547))) (node (node (lf 10182836931263069331460) (lf 7600770212876601507868) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825655833) (lf 91270270582822) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 1071938082960162836) (lf 16711885015) (lf 16711885015)) (node (lf 3326211) (lf 1062964968565866578) (lf 3326211) (lf 3326211))) (node (node (lf 981871590655615114) (lf 6715398556030482104350) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 516157) (lf 7305586267904576503816) (lf 516157) (lf 516157)) (node (lf 761937) (lf 1044928582373933082) (lf 761937) (lf 761937)) (lf 3178821)) (node (node (lf 161631833538599) (lf 7600977387255553949740) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502125765) (lf 7453151216593801478158) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639378441600868428) (lf 90167873273892) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3383707))) (node (node (node (lf 13624369291) (lf 6346391613663047041048) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 891801246838079508) (lf 131403384938639) (lf 131403384938639)) (node (lf 119860996235458) (lf 6125057704176870785044) (lf 119860996235458) (lf 119860996235458)) (node (lf 69826975031351) (lf 8707773037675025088580) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836387863) (lf 8043555121041219354652) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107371) (lf 891820489163980868) (lf 12685107371) (lf 12685107371)) (node (lf 121510733439131) (lf 7453232285785140805654) (lf 121510733439131) (lf 121510733439131)) (lf 3440913)) (node (node (lf 1302559) (lf 7379535385880762466334) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 7231862342004387381256) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 128658297356482) (lf 945840591928442906) (lf 128658297356482) (lf 128658297356482)) (lf 3293515)) (node (node (lf 57727112241161) (lf 9150512897748741242926) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486237360290627659) (lf 8781343811501069385742) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 130307497500845) (lf 7748524314949199642662) (lf 130307497500845) (lf 130307497500845)) (lf 7526956208386795044880))))) (node (node (node (node (node (lf 1138821) (lf 6198808649475800924176) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 8855419039062914973748) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206509478091) (lf 7748371179367729233934) (lf 129206509478091) (lf 129206509478091)) (node (lf 9298240007368015970476) (lf 8781559997477323096102) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3020136465) (lf 7822131139562495524888) (lf 3020136465) (lf 3020136465)) (node (lf 8781505959783715618958) (lf 1071945231933227028) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 8560027921910960783380) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955257345633878072) (lf 945863681672626244) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1252047979033067543) (lf 8043564128240474112028) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564859) (lf 107762945015876) (lf 1564859) (lf 1564859)) (node (lf 122610245066907) (lf 909820593284136982) (lf 122610245066907) (lf 122610245066907)) (lf 3195157)) (node (node (lf 52228882915343) (lf 8043618172535514284062) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 738665113598590984) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1071941381629263898) (lf 15906676901) (lf 15906676901)) (lf 3342675))) (node (node (node (lf 4630814725) (lf 6420223621556246741008) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 9150666036628746534988) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871749) (lf 93468018769934) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507191861423) (lf 945863685296504900) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1216014783430656015) (lf 7895990173451506008088) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879653521) (lf 891801247240732698) (lf 11879653521) (lf 11879653521)) (node (lf 972894631594852500) (lf 93468421423124) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727329366077) (lf 8781596043866528170054) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31337759285257) (lf 9371783744745506291740) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107357) (lf 1071984265468428392) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 8707773012386257649686) (lf 14832853197) (lf 14832853197)) (lf 3375389)) (node (node (lf 270353) (lf 9298086841542593069086) (lf 270353) (lf 270353)) (node (lf 8412670172895966150788) (lf 7453367386077380771848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404841) (lf 93469495181348) (lf 132506789404841) (lf 132506789404841)) (lf 3342697))) (node (node (node (lf 13355901063) (lf 7379517363785671557136) (lf 13355901063) (lf 13355901063)) (node (lf 97318390292645) (lf 1062938031873163272) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813078204559) (lf 8560199055398266290190) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991998988336) (lf 1071967773397991498) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3288473609) (lf 7896134288639582126104) (lf 3288473609) (lf 3288473609)) (node (lf 12148056213) (lf 90170758955044) (lf 12148056213) (lf 12148056213)) (node (lf 8191327264458147414166) (lf 909808496508747796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105599) (lf 8781695125257353756746) (lf 2105599) (lf 2105599))) (node (node (lf 50031738724379) (lf 7379454321087469649950) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 6051198663690790535176) (lf 8523341855) (lf 8523341855)) (node (lf 14967070927) (lf 7748371185964799000602) (lf 14967070927) (lf 14967070927)) (lf 3506479)) (node (node (lf 125906229502117) (lf 8855337967672552390696) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 945830696323792904) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 909817292601770020) (lf 15906726059) (lf 15906726059)) (lf 3449251))) (node (node (node (lf 110510650499205) (lf 6198808653873847435288) (lf 110510650499205) (lf 110510650499205)) (node (lf 91277957943850287122137102) (lf 1062938032275816462) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436416017) (lf 78073245368334) (lf 5436416017) (lf 5436416017)) (node (lf 7852433461) (lf 130853293178990) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136316053) (lf 9150296715071022415900) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639145) (lf 115460130095137) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 8781343815899115896854) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 1062977063193772136) (lf 3178761) (lf 3178761))) (node (node (lf 1946378261) (lf 8043564129339985739806) (lf 1946378261) (lf 1946378261)) (node (lf 96718788214909369626001440) (lf 675614718815289352) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105567) (lf 7748515301152875118618) (lf 2105567) (lf 2105567)) (lf 3162439)) (node (node (lf 127005875364007) (lf 7379517380278345973806) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 765694409554706446) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 1062942981688754214) (lf 132507057873069) (lf 132507057873069)) (lf 954870333855924252)))) (node (node (node (node (lf 1597579) (lf 7600761199080276983824) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 9150548930943806783542) (lf 101716168335497) (lf 101716168335497)) (node (lf 129207314800843) (lf 7231871352502177021966) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574799) (lf 8781596026274342125606) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5167751197) (lf 9371657641756916432920) (lf 5167751197) (lf 5167751197)) (node (lf 3288719377) (lf 738678859641421846) (lf 3288719377) (lf 3288719377)) (node (lf 64327135043605) (lf 7231871355800711905300) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058409375531192) (lf 1062957271984472132) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 118209782161559) (lf 9297969746852769595420) (lf 118209782161559) (lf 118209782161559)) (node (lf 1532059) (lf 1071965573770756166) (lf 1532059) (lf 1532059)) (node (lf 120410684874907) (lf 1071950179869769750) (lf 120410684874907) (lf 120410684874907)) (lf 3211543)) (node (node (lf 86441664369572614550798358) (lf 9371783745845017919518) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463857246212) (lf 747672312719130632) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15638257863) (lf 7305658340891777351716) (lf 15638257863) (lf 15638257863)) (lf 3539291))) (node (node (node (lf 11074183301) (lf 7822176171160722800656) (lf 11074183301) (lf 11074183301)) (node (lf 102816082649227) (lf 725157614459142152) (lf 102816082649227) (lf 102816082649227)) (node (lf 129757137707210) (lf 8560172033800502018062) (lf 129757137707210) (lf 129757137707210)) (node (lf 140203773452495) (lf 107763548979268) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113809185431691) (lf 7379517368183718068248) (lf 113809185431691) (lf 113809185431691)) (node (lf 12483739828) (lf 1044923634571608090) (lf 12483739828) (lf 12483739828)) (node (lf 65426781003847) (lf 7748515297854340235284) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980484317) (lf 8781695123058330501190) (lf 16980484317) (lf 16980484317))) (node (node (lf 84122774184073) (lf 7822338307344378200092) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091061) (lf 10805493876) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 8707809041183276679190) (lf 16980353237) (lf 16980353237)) (lf 3178789)) (node (node (lf 1319057) (lf 9150566932148176764958) (lf 1319057) (lf 1319057)) (node (lf 179226167279687) (lf 7453376393276635529224) (lf 179226167279687) (lf 179226167279687)) (node (lf 136905372803273) (lf 882795694703280164) (lf 136905372803273) (lf 136905372803273)) (lf 3244399))) (node (node (node (lf 22541129293829) (lf 7600959357463881646096) (lf 22541129293829) (lf 22541129293829)) (node (lf 130304007577765) (lf 725160913396727822) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439662223) (lf 8707809036785230168078) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107185) (lf 1062964972189745234) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 96767761850510) (lf 6346391615862070296604) (lf 96767761850510) (lf 96767761850510)) (node (lf 65424633159703) (lf 882796797234806822) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 945837293393559572) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 1071967769774112842) (lf 3162371) (lf 3162371))) (node (node (lf 1270064576834273307) (lf 9297915704756752678942) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325179) (lf 7453151213295266594824) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 7305658335394219212826) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 1026919682362613892) (lf 9298086847040151207976) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729259987013) (lf 1044909888260341768) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925323) (lf 8781695104366632828964) (lf 1925323) (lf 1925323)) (lf 3391869))) (node (node (node (lf 7379454317793297612932) (lf 7526974227183351070744) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403519221927) (lf 725162013311025172) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 7748308132271480815636) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 8560181070686570725444) (lf 8523817079) (lf 8523817079))) (node (node (lf 810733705035423876) (lf 7379454319987958022172) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416622745) (lf 129753781903468) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 7748371183765775745046) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 121506572230805) (lf 6863008537417445982238) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564833) (lf 7748326140072920563720) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 8560181047596826542106) (lf 1777825) (lf 1777825)) (lf 3342663)) (node (node (lf 1035927981128999046) (lf 8043618181331607306286) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1044953874296258756) (lf 7748308128972945932302) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091621) (lf 7305793449980110340134) (lf 139104396091621) (lf 139104396091621)) (lf 5756068777307456864272)))) (node (node (node (node (lf 1409359877) (lf 6198817656675055681552) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289445) (lf 8043708259921224646714) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634058123378647646346) (lf 747675611388231694) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503584177088541343790) (lf 1044926380934758438) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1207006484530167812) (lf 6862945483724127797272) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 7583703057) (lf 909815645481811990) (lf 7583703057) (lf 7583703057)) (node (lf 121510330785989) (lf 747678909923115028) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114554555) (lf 7748542346939895201862) (lf 17114554555) (lf 17114554555))) (node (node (lf 118209782145159) (lf 7379535384781250838556) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107771) (lf 1044946175029739594) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 7453367393773962166294) (lf 6241869909) (lf 6241869909)) (lf 3408153)) (node (node (lf 8191075032088930599054) (lf 9150485867354883948574) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907571875973) (lf 909820592344612872) (lf 125907571875973) (lf 125907571875973)) (node (lf 15503777959) (lf 747687706016137252) (lf 15503777959) (lf 15503777959)) (lf 3440993))) (node (node (node (lf 9597689991) (lf 7600833256674315042832) (lf 9597689991) (lf 9597689991)) (node (lf 1053937981860438154) (lf 738678858701897736) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 43435743043599) (lf 882783600209592334) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372026984762366017742) (lf 1044943976610463814) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6420178585566483398790) (lf 9371765728147973521432) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 88521021767706) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 7453376399873705295892) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093889002892771967038) (lf 1071965570885075014) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 6789122479188201341064) (lf 8043744272225569259548) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9298010295745849426076) (lf 7453124191697502322696) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353181) (lf 1044917584707518486) (lf 16980353181) (lf 16980353181)) (lf 3326245)) (node (node (lf 1315075283132653572) (lf 7600842277067709333544) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 113812943986823) (lf 8781541966586139164680) (lf 113812943986823) (lf 113812943986823)) (node (lf 9150666052579048063144) (lf 8707755005684329529380) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375473))) (node (node (node (lf 22541666230281) (lf 7600977371862391160848) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062946280693907620) (lf 747686058359308302) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1071970524325265550) (lf 8707908115977032499214) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731804336) (lf 1062977066817650792) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 46731190542357) (lf 6862900449926877265948) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292311) (lf 1044926383820439590) (lf 12819292311) (lf 12819292311)) (node (lf 8120901657) (lf 1044916485330108436) (lf 8120901657) (lf 8120901657)) (node (lf 3260675) (lf 8781695129655400267858) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820747) (lf 7895981169550786134046) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819226783) (lf 666607519560531976) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 882798995788300314) (lf 17114587295) (lf 17114587295)) (lf 3506497)) (node (node (lf 1324087980348211239) (lf 7822230229749414133804) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259970569) (lf 765693310043062286) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 1062939679932645412) (lf 68727060930637) (lf 68727060930637)) (lf 3506557))) (node (node (node (lf 11476787339) (lf 9150287705672744402968) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 93469294100500) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953392339) (lf 7231817312605183361044) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 891820486278299716) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 954862087519248516) (lf 7379472334386467536924) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622809) (lf 17248370804) (lf 16711622809) (lf 16711622809)) (node (lf 12765570287955625000986) (lf 738672810179985430) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211535)) (node (node (lf 8117414157133615939732) (lf 8855256897381701435422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515697) (lf 693629117190586376) (lf 1515697) (lf 1515697)) (node (lf 1876163) (lf 909811794909413402) (lf 1876163) (lf 1876163)) (lf 3162443)) (node (node (lf 31338833174565) (lf 7896134300734210031662) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874296242312) (lf 6125012664882062114830) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057627309) (lf 882796794214907942) (lf 132507057627309) (lf 132507057627309)) (lf 6420151563962208682000)))) (node (node (node (node (lf 303109) (lf 7526983229984559317008) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 9371927876426256826426) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5167996997) (lf 945849389766295566) (lf 5167996997) (lf 5167996997)) (node (lf 132507192058063) (lf 1071947978699030566) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 43433863553039) (lf 7895963151853741735960) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686383) (lf 738678859909857306) (lf 16174686383) (lf 16174686383)) (node (lf 121510330671253) (lf 945849390168948756) (lf 121510330671253) (lf 121510330671253)) (node (lf 139654889947322) (lf 909835984165224518) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 963870386017198214) (lf 8043618171436002656284) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107757) (lf 111061479899210) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 891795197376643094) (lf 8389369941) (lf 8389369941)) (lf 3522841)) (node (node (lf 1318945) (lf 7896134291938117009438) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 1071950178930245640) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642281) (lf 945849391242690596) (lf 66528037642281) (lf 66528037642281)) (lf 3539297))) (node (node (node (lf 10134610055) (lf 7527055287578597376016) (lf 10134610055) (lf 10134610055)) (node (lf 3288703013) (lf 891801246032773128) (lf 3288703013) (lf 3288703013)) (node (lf 100948774286038799349235726) (lf 8707754993589701623822) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9372026984762097385646) (lf 108863060623430) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7600842271574581174406) (lf 7896107267041817853976) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416622757) (lf 891802896977936420) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631447) (lf 891794097999233044) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056895) (lf 8781596046065551425610) (lf 1056895) (lf 1056895))) (node (node (lf 7969822190145161560200) (lf 9371927859933582409756) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341883) (lf 8781289765007005958152) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 1062931983351250966) (lf 6376087583) (lf 6376087583)) (lf 3309863)) (node (node (lf 95119098552453) (lf 7896026211044618059816) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023044231) (lf 8781559980984648679432) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052578913616040) (lf 8560199067492894195748) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506545))) (node (node (node (lf 9740205143287027277828) (lf 8043708236831480463376) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433647) (lf 891801246435426318) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 1062927585170522126) (lf 7583965263) (lf 7583965263)) (node (lf 974931) (lf 1071986465095663724) (lf 974931) (lf 974931))) (node (node (lf 10182981046451145187332) (lf 7822131141761518780444) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3825541145) (lf 91270270599206) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 1071938083094380564) (lf 14564384921) (lf 14564384921)) (node (lf 3350935) (lf 1062964968700084306) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952629915) (lf 6862972508620426952734) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516153) (lf 7453160220494521352200) (lf 516153) (lf 516153)) (node (lf 1056849) (lf 1071950180138205210) (lf 1056849) (lf 1056849)) (lf 3195205)) (node (node (lf 100617059377319) (lf 7822338316140471222316) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 7748299121773691174926) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639378441600868396) (lf 882798996593606694) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3506559))) (node (node (node (lf 13624500363) (lf 6420178589958019465240) (lf 13624500363) (lf 13624500363)) (node (lf 7010555477762724118670) (lf 909815645347594260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119861130453186) (lf 765702106538868756) (lf 119861130453186) (lf 119861130453186)) (node (lf 66528440393833) (lf 909834884653596740) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447000599) (lf 9297933718055750565916) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107355) (lf 909834887673495620) (lf 12685107355) (lf 12685107355)) (node (lf 14832853195) (lf 7748380190965030502422) (lf 14832853195) (lf 14832853195)) (lf 3457297)) (node (node (lf 17044242358287) (lf 7527109338470707314718) (lf 17044242358287) (lf 17044242358287)) (node (lf 1614019) (lf 7305649318299359805448) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 945840592062660634) (lf 15906709733) (lf 15906709733)) (lf 3342667)) (node (node (lf 57727112224777) (lf 9298086850338686091310) (lf 57727112224777) (lf 57727112224777)) (node (lf 181424653697099) (lf 693632415859687438) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104127393965) (lf 8781541983078813581350) (lf 139104127393965) (lf 139104127393965)) (lf 7600743184681767469072))))) (node (node (node (node (node (lf 1597573) (lf 6420169578360718196752) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 8043618185729653817398) (lf 128104447402149) (lf 128104447402149)) (node (lf 113813212455051) (lf 8781388847497343172622) (lf 113813212455051) (lf 113813212455051)) (node (lf 9298226494919463764140) (lf 909818391979180070) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167620113) (lf 7895918115857467949080) (lf 5167620113) (lf 5167620113)) (node (lf 8781505959233624260750) (lf 88520619098132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 738671710534139924) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200363224) (lf 945863681806843972) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 1252047979033116695) (lf 6862999529118679597084) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325099) (lf 909835987185123398) (lf 12819325099) (lf 12819325099)) (node (lf 14967070923) (lf 945849390303166486) (lf 14967070923) (lf 14967070923)) (lf 3227925)) (node (node (lf 52231030431771) (lf 8855274911780210950174) (lf 52231030431771) (lf 52231030431771)) (node (lf 11953868503918762827780) (lf 7231871349203642138632) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15369543845) (lf 84670315135002) (lf 15369543845) (lf 15369543845)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 6862945479326081286160) (lf 10000343173) (lf 10000343173)) (node (lf 96218878664843) (lf 88520216551438) (lf 96218878664843) (lf 96218878664843)) (node (lf 130306960629963) (lf 93468018786318) (lf 130306960629963) (lf 130306960629963)) (node (lf 140203773485263) (lf 1044942877098836036) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1216014783430770703) (lf 7822230218754297856024) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16174686377) (lf 909815645750247450) (lf 16174686377) (lf 16174686377)) (node (lf 990909030104334484) (lf 93468421439508) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020102025498824769596) (lf 945864781184254022) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 84628054252200188107210772) (lf 7527172387765978988572) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 127554154299496) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 909809595886157846) (lf 16980353243) (lf 16980353243)) (lf 3359007)) (node (node (lf 1319071) (lf 8855401012569777553438) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 7748515291257270468616) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 7305793448880598712356) (lf 128108608430249) (lf 128108608430249)) (lf 3178861))) (node (node (node (lf 13356032135) (lf 7896026197850478526480) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577771) (lf 1071945231127920648) (lf 130304007577771) (lf 130304007577771)) (node (lf 131406606491851) (lf 909805197839646734) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279995991730552880) (lf 111062083862602) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 8855401009271242670104) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 846777897163456660) (lf 90170758971428) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 999917878962176150) (lf 8560235087493820203028) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105597) (lf 1044946172009840714) (lf 2105597) (lf 2105597))) (node (node (lf 50031738740763) (lf 7600815249972386922526) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325111) (lf 6124985639985762959368) (lf 12819325111) (lf 12819325111)) (node (lf 17114587355) (lf 738675009069023258) (lf 17114587355) (lf 17114587355)) (lf 3473717)) (node (node (lf 810742502202318980) (lf 9150485872852442087464) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466157489704943750) (lf 945830696458010632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 8781596025174830497828) (lf 1958123) (lf 1958123)) (lf 3506553))) (node (node (node (lf 6198790635083801870468) (lf 6346382606463792283672) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524510375) (lf 1071945231530573838) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965201) (lf 765694409957359636) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 11409473652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99516339626117) (lf 9297870667660967264284) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 115460130742354) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 765702106673086486) (lf 14564270233) (lf 14564270233)) (node (lf 3211529) (lf 1071984262448529512) (lf 3211529) (lf 3211529))) (node (node (lf 4093878299) (lf 8855220868584682405918) (lf 4093878299) (lf 4093878299)) (node (lf 1564861) (lf 765696608175341576) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 8781532969282489057306) (lf 1826977) (lf 1826977)) (lf 3211591)) (node (node (lf 819750800968704134) (lf 7600878309163263246382) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107668906181) (lf 7231799294908138962958) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127639757) (lf 1071950180943511590) (lf 139104127639757) (lf 139104127639757)) (lf 981891931620196380)))) (node (node (node (node (lf 106661890015364) (lf 7822122127965194256400) (lf 106661890015364) (lf 106661890015364)) (node (lf 128105521160359) (lf 9371909859828724056118) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416439435) (lf 7453232281387094294542) (lf 120410416439435) (lf 120410416439435)) (node (lf 69826572574767) (lf 945847188998209574) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1206988891270283268) (lf 6346436649659320827928) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 3288702993) (lf 93469294116886) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632852) (lf 7453232284685629177876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058409375531192) (lf 1071964471239229508) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 100615985488007) (lf 6863008536317934354460) (lf 100615985488007) (lf 100615985488007)) (node (lf 12550758555) (lf 108862456627270) (lf 12550758555) (lf 12550758555)) (node (lf 14698569883) (lf 93468555640854) (lf 14698569883) (lf 14698569883)) (lf 3277079)) (node (node (lf 86441664369572614550765582) (lf 7600959365160463040542) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 747672312853348360) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 7453232293481722200100) (lf 15638257831) (lf 15638257831)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 8043537100045640073232) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 725160912994074632) (lf 129205167055019) (lf 129205167055019)) (node (lf 129757137707204) (lf 8707745986390446866446) (lf 129757137707204) (lf 129757137707204)) (node (lf 140203773452463) (lf 107763548995652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113811198697611) (lf 7896026202248525037592) (lf 113811198697611) (lf 113811198697611)) (node (lf 1491124) (lf 1062938033081122842) (lf 1491124) (lf 1491124)) (node (lf 47834326425623) (lf 8707745989688981749780) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980484285) (lf 1044943972986585158) (lf 16980484285) (lf 16980484285))) (node (node (lf 101715094462613) (lf 8043699236229295472668) (lf 101715094462613) (lf 101715094462613)) (node (lf 12684992669) (lf 5460875831733246869512) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 8781596017478249103382) (lf 14832803997) (lf 14832803997)) (lf 3195173)) (node (node (lf 1351717) (lf 9298140884738121613342) (lf 1351717) (lf 1351717)) (node (lf 179226167328839) (lf 7748524298456525225992) (lf 179226167328839) (lf 179226167328839)) (node (lf 136905372803241) (lf 882795694837497892) (lf 136905372803241) (lf 136905372803241)) (lf 3285391))) (node (node (node (lf 40133315338245) (lf 7896107262643771342864) (lf 40133315338245) (lf 40133315338245)) (node (lf 130304812884133) (lf 725162012908371982) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 8781596013080202592270) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192074417) (lf 1071972171444502610) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 96767761850504) (lf 6420178592157042720796) (lf 96767761850504) (lf 96767761850504)) (node (lf 12416639143) (lf 891803996489564198) (lf 12416639143) (lf 12416639143)) (node (lf 5973401673) (lf 945837293527777300) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 1071967769908330570) (lf 3195139) (lf 3195139))) (node (node (lf 1270064576834289691) (lf 6862963501421172195358) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819292335) (lf 7748299118475156291592) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 8781397861293667696666) (lf 14967038111) (lf 14967038111)) (lf 3408193)) (node (node (lf 1026919682631049348) (lf 9150566937645734903848) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 40136939708425) (lf 1062924286635638792) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925291) (lf 1044925281288912932) (lf 1925291) (lf 1925291)) (lf 3416479))) (node (node (node (lf 7379454317793767399558) (lf 7895909108658213191704) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 96218744414351) (lf 725164212334313492) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107603027) (lf 675621315750838292) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 8707755023276515573828) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848893111279748) (lf 8043537106642709839900) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16711622837) (lf 130853293531246) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 8707601875600417259542) (lf 52232909840411) (lf 52232909840411)) (lf 3244301)) (node (node (lf 121508719730837) (lf 7379517371482252951582) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548473) (lf 8559982879317617229832) (lf 1548473) (lf 1548473)) (node (lf 1153043565163249824) (lf 8707755000186771390490) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3424585)) (node (node (lf 1035927981531652230) (lf 7600959373956556062766) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972888033719779464) (lf 8559964868217642598414) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823949) (lf 7453367402570055188518) (lf 132507057823949) (lf 132507057823949)) (lf 5829855753602429288464)))) (node (node (node (node (lf 2483101701) (lf 6346391609265000529936) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 8855419042361449857082) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634058124478159274122) (lf 882798994982993934) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1648386740299874350) (lf 8781713119864653971494) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1171471) (lf 7379454317788934766616) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 945844442500841494) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785941) (lf 882798995385647124) (lf 121510330785941) (lf 121510330785941)) (node (lf 15772377275) (lf 8560199086184591867974) (lf 15772377275) (lf 15772377275))) (node (node (lf 819742003801809030) (lf 7527109337371195686940) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4094074925) (lf 1062960573539254346) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 7748515298953851863062) (lf 6241869901) (lf 6241869901)) (lf 3424537)) (node (node (lf 8191210140627843104918) (lf 7600977379558972555294) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 945849389363642376) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071984270166769830) (lf 882798996459388964) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3473761))) (node (node (node (lf 10134560903) (lf 7822194185559232315408) (lf 10134560903) (lf 10134560903)) (node (lf 1053944578930204810) (lf 747686057956655112) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 61028197556239) (lf 7453376396575170412558) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762366017710) (lf 1062958375119978566) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7600770206283894702214) (lf 8043618169236979400728) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 747687708901818404) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 7748524305053594992660) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114718431) (lf 108859570946118) (lf 17114718431) (lf 17114718431))) (node (node (lf 7969714099905612644488) (lf 8855419025868775440412) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228341815) (lf 7748272096877392019464) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 1044917584841736214) (lf 6376087639) (lf 6376087639)) (lf 3162407)) (node (node (lf 1315079681179164676) (lf 9297942731852075089960) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 127008023060679) (lf 891787500795248648) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 8781541981979301953572) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408241))) (node (node (node (lf 40133852274697) (lf 7822338300747308433424) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062952877965025450) (lf 93469294051342) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1071978770998050958) (lf 8781695092272004923406) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011597586608) (lf 1071984266072408168) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 46732801155093) (lf 7379409283991684235292) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282290327) (lf 1062940782329954342) (lf 12282290327) (lf 12282290327)) (node (lf 14564384981) (lf 1062930883705405460) (lf 14564384981) (lf 14564384981)) (node (lf 3293443) (lf 1044950570056351826) (lf 3293443) (lf 3293443))) (node (node (lf 120409073868939) (lf 8043555122140730982430) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325167) (lf 5682272789415183171592) (lf 17114325167) (lf 17114325167)) (node (lf 778333) (lf 891806195043057690) (lf 778333) (lf 778333)) (lf 3522881)) (node (node (lf 161631296618535) (lf 8043618180232095678508) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135754527527676485877768) (lf 7231790287708884205582) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930605) (lf 1071946879053185060) (lf 68727060930605) (lf 68727060930605)) (lf 3539325))) (node (node (node (lf 13624270987) (lf 9371648634557661675544) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 141298653888532) (lf 105015105872015) (lf 105015105872015)) (node (lf 981902380739748034) (lf 693635714260353044) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8523800631) (lf 7748542345840383574084) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 7600833263271384809500) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 11409825910) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 7231871356900223533078) (lf 121510733439179) (lf 121510733439179)) (lf 3244303)) (node (node (lf 990895282853224602) (lf 9150404802561591132190) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515681) (lf 693629117324804104) (lf 1515681) (lf 1515681)) (node (lf 1925351) (lf 909811795043631130) (lf 1925351) (lf 1925351)) (lf 3195211)) (node (node (lf 22542605918217) (lf 8043708253324154880046) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 7231817309306648477710) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 882796794349125670) (lf 139104127590605) (lf 139104127590605)) (lf 6715299469142098378768)))) (node (node (node (node (lf 565253) (lf 7895918111459421437968) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 7896134315027861192776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7315497035) (lf 1044928581568626702) (lf 7315497035) (lf 7315497035)) (node (lf 132507192058031) (lf 91267384901670) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 43433863667727) (lf 7527046284777389129752) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686313) (lf 747686059164614682) (lf 11879686313) (lf 11879686313)) (node (lf 990910679573217476) (lf 1044928581971279892) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 138554170359994) (lf 909835984299442246) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 963870386419851398) (lf 8855274910680699322396) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107741) (lf 1044950573076250706) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 891795197510860822) (lf 8389369933) (lf 8389369933)) (lf 3162395)) (node (node (lf 270367) (lf 8043708244528061857822) (lf 270367) (lf 270367)) (node (lf 7822338331541218279556) (lf 93467616116744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129453998121) (lf 1044928583045021732) (lf 62129453998121) (lf 62129453998121)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 7600842263873569800208) (lf 11208351879) (lf 11208351879)) (node (lf 4094009381) (lf 909815644542287880) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929432590) (lf 891790799330131982) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372022478413690945710) (lf 945866983831388234) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7600842271574514024582) (lf 8043681219631762702360) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622741) (lf 909817295487451172) (lf 12416622741) (lf 12416622741)) (node (lf 118211661586583) (lf 7748542319452104507412) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056893) (lf 945866980207509578) (lf 1056893) (lf 1056893))) (node (node (lf 1269787) (lf 6420223629252828135454) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 639585921662042120) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 1071939182606008342) (lf 6375989279) (lf 6375989279)) (lf 3326247)) (node (node (lf 125905692598437) (lf 7527172394363048755240) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093634) (lf 909801899304763400) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 8707773020082839044132) (lf 16040960235) (lf 16040960235)) (lf 3539313))) (node (node (node (lf 9740205152083120300036) (lf 9150512881256066826256) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 26941189316623) (lf 909815644944941070) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465169) (lf 1062927585304739854) (lf 5436465169) (lf 5436465169)) (node (lf 8121131061) (lf 129753781534828) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182981059645284720644) (lf 7895918118056491204636) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8120639529) (lf 107763549347908) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 81371780251668) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 1071972167820623954) (lf 3482023) (lf 3482023))) (node (node (lf 981886983818403978) (lf 7379481342685233922078) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 516145) (lf 7748308125674411048968) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 93468824076314) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227973)) (node (node (lf 127005338443943) (lf 9298077842039919706156) (lf 127005338443943) (lf 127005338443943)) (node (lf 110514274869385) (lf 8781316789903305113614) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639371844329504812) (lf 891806195848364070) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3539327))) (node (node (node (lf 909820593553129611) (lf 6862900447727854010392) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 8781505959783715651750) (lf 945844442366623764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 7231862348601457147924) (lf 1744981) (lf 1744981)) (node (lf 66528440393817) (lf 909834884787814468) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 47832447049751) (lf 6862972507520915324956) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548475) (lf 945863684692525124) (lf 1548475) (lf 1548475)) (node (lf 14832853147) (lf 747680009434742806) (lf 14832853147) (lf 14832853147)) (lf 3490065)) (node (node (lf 34636696870935) (lf 7600896314765679738910) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630403) (lf 7453223270889304653832) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1044919783730774042) (lf 15638241477) (lf 15638241477)) (lf 3359055)) (node (node (lf 89464347826477860678565896) (lf 9371873826633658515502) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 181425459003467) (lf 765702106136215566) (lf 181425459003467) (lf 181425459003467)) (node (lf 9298240007368016167116) (lf 891803993469665318) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 7822104113566684741648))))))
set_option maxRecDepth 524288 in
private def p30389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217e4d1809910bd40a601c8f2aa04f07ec0ec50258a1a105a811c0250719408601c800e93e3027404f881e939f273c2cd89c2932b0c2c11b4853932a27c404c8852a03f10c48094f2d9e5a076a3d6c7c10f591d76777875c8daf000436b873ca03b00740da4f3982ca3ce280dc4af2025406601382c6a02f007c1c450158966404e1d7876780021d9c3e586cea02300ac792500f886210024b3cf3503b5210e30688430136259a78ac3cd0711288e10281ca907b20f442a809f103921065108821013e2102510c09b013a25924f7c9ef1446183c51046f792be2132038c17d014e000478a86f680df01c4001806e81d303a41978178a01b0a84066500b8a8e1aea804c5250add191e361864682f306a40bc5007844a3e7a802c2a104ad400e18f86a89fbf00ac2bf8fde9ff704341738ffaa003160c1d04fff8b060e927fec56108591cae2ca859105091b8e01e80b489eb068429e814301fe063427a86e30e553ce60008f3902911bf617084d50abe1bf40934ffb89ba04e27fcc0350192084c0354ff7804e003a39fc73f03b10e8e1cf83a30b0610b250ec26f047126c616b82ae85bf0b5c08f41ff85be07fa37fc79b0dfd263625f8118927b0dfc01583df074124962c683f491d3263449e8925028e23a24c6c9b1131a050c50e4ef186fe3bc27a3c59d05be19267a386489feb0f7c03549b1828a05044d84ff3805612a27f8c42509513fbe23a84c69fdb01d40074feb8b0e0e8a3a0c7bb0e811c5e3e287168ea31d441b24fe98b0215ea7f3c7170f8a1bea38dc79b0e351ee603b87b89f8f10a42de46ab8cd21aaa3c6c55f0dfb1c5c3e287948dbf1b7c37e46e38dc61e32393c7db0e4d1e1e7e387869e6f3cdc1fe4fe580fa003a7f1c02f07493f86096811c9fbf0fac1d04fc99f9206da77dc0751df51c0637187008f7300fc007460987123f240da46058dbe1ee22dec6090ae618122ddc5bd0ae216ea3b8c7bb0ee13f7610c81ca9fb70e3c2174fd980f6003a7ebc3ad1fab0e2c7e9c75b0ec93f4606884a88f9f0a5423386488d570c6435547cd8f9e1f327e7c025071a3f363b1873503713f2e79e81d89f931ccc3b0c78f0ec13f1e3e287d08e3b1b8c38e463d858e0aba31dc63d0aee18ea7e2c30905653f0e03c800e9f830c341594fbf80e605823c1c0010f061ebc36a4fbd861a05627ddc591078d3ee600080610dca1b327dbc05f1e671cdc372c7c90dc91cfe39f8f330759275e04289d69f6b12fc1e34fb3808a0f1a7d8c073001d3bde15c8ef68d1f16bc34748fd853e06ec10e431d863a0c5418888fc863b23cc18e8922878f0dfc1e3415382a6003a7d7c2ed055d3eb62fb857a9f57077416c4fa983520c941a3837a82ef06a40bb4fa788f2144a7d2c2ed05ce0aba7d1c58703993e8604e809b10f93e7e14b82569f3b0e3c1f74f9b89be128a7c6c37d0a8a3e5c7c6856f0806137c1d245658aca159c1bd4f99871e14ac21445ab8b4e16ac2bd46578d96195a7cbc5230a4a0e927cac40308a5220e441809911451d3e3a783649f1b3e342b7498f8b0e088a4afc98f013a026c4af498f931e02644f74f9386fa0e8a7c3cf8706c93e461a8834b05653e3e0dd82229f1b0f6c22943b586fe0ed40074f8b8dc61e723ccc2eb05ca0aba370c6e10f32157a7c4c1a90a5e05da7c3c74d0fb31f6c3ec470d8f961c32390c7c10e413e162bf83a2855b0c1416982ac9f0716542bd4f81860a0b4c1594f7f8b82180a7bec29f065206ec1284f7b8b9e15ea7bcc58f0af53dde2be857a9eeb0ca414f837a826b06ac09a4193834e064a7b9c38f07e93dc62e0857a9edf069c0d5887895972b24565837a9edb171c7ad4f6b8d8e14c43584f699b8a370e32c8dc29ecf138c7b04f65858a03b253bca7514ee0dea7b1c52b095104ee0d584e702753d860d5813a9ebf069c1a581929ebb3bbc3bb4f5b8b2215ea7acc0a70e763d5e3e086f69eab0b8c16c4f5384ba3d327a8c5870af53d3e1c085d1082d3d362e78f4c8e931f6c3a44f4587063d127a6c30b04713d2e2e3857a877f0dfc1df4f498d86191c7a3c3650f721eec3a945dd8d7e1b0c2ee4f45893211ea7a1c37d07ba0efa3dac7b50eff1f6c3bf47a78f921e9a387c7af0e1d3cb679683aa8ed71e3c3b54f419e2e1002369c6d300013cfe01a80b69e7b1cb439b4f3b80363c9c0008f399e2a1c8236cc0010daf1b6436b4f379e160eaa36ec6dd0e7d3cd639f83af1e671b743b646f58f961bd2798c4bf008a047a797c02903953cb63b5878f0e793cae015800e9e5300b400747798f821de2780c02503711cd636e87348e3f000478081b8829b059400d814d01c21c7c381c7c90e053c9e0b2814c9e4b00dc0074f23806e0882790c7af0f053c7e1ee85b295eb098c0ed47398e721b1c362869b06162bd278ec3cd07553c6e0b2801b01c11cb63e4872c8ddb1f243764f1987fe3c5e00087791e2b1f04369477b8f1e1dea789c41b07fd3c462198f0f88023c361d78f0b9dea1dda784c3ff071a2be63ba875b8f921d6a39cc5cf15e91b46368873903ad2bd657c8af49e0f0b340ec4f05836e3c0e0008f018e5a1f243664eff8042090c20f8efd82ca025277dc035001d3be620d838c9def00840dc4af98cb22be277ac7cb0ecd3bce368873903b53bc625f847c9ddf1f2c39c4eed88660eba775c1dd043d) (ReplayFast.packedGroup 6 0x3a899c21104fd447e010911ea26300941c4512f804a0f241c5512d808e07b2895c1f70e7d44a603e8236a24f01f411c46a58d4a1d5a79bc4351e6d449602383c48cdb19b43594a238052288a3c7c03b0f1d448e0fc81d6a2430b5c08b511f857206da304c0250c1144761c190f8a23710c44b351198dba1e9288bc2c9056a0aba88ac30d0a25444e2df857aa22317142bd510f8b8a43e27e6cfcd071144360fc81d8a217098c0eb510980760f12883c03b1fed3dc62c28f7092eb1f343a948b1916203ec4ba51058dae0762881c76d00261b3a880c37d0b063dc287fc20521fb00e40f550fb9fa60eaa87cc5850af543de16382b0a1eb170c20950f38c661aea878c2e90d1943be14d80cca1db002400280cd01960a94036417382e605dc19580f29f4f15a42b184e309ba3e9a875c52f064a05da874c077001d439e01883a0a1cb011c0f750e385020a0c023829903d9438626f84d7077d296e52c8a5b0add437e287847aa1bb1d9c1d550db879216da86cc29b019d435e21983fca1ab137409e50d38f9a1d3a868c41b071a0ffc867c47f09da11ea866c165012a1bbc36950cb858a0ac2864c4ab218f11fc23c50c58b02430e2c5857aa183143c23e50bf87063ec285ec6d50e46052a85dc197017d42e6194829706f542de2c883c2a1331a8434d852721312aae5558aa906f51ed621f87b50c8d42d62418c92a1670b0482750b18546194a855c58f215542be16481d896df0f3c5b750ad895a0eb2855c20703d53e1e7c386b4a1530bac11046138b0208641f285b68bb30ff42ec8612a14f15c41e1506d87d641b2851c4bf2145429623f847a8b5316a431c50a3878a11f41f0908aa1431b4c84287791e8d427e23d8479096a422a84ecf030369426e34f869b06a61b12193c6a10d320c9c3585099865a1ac284bc2e90d15423623d8479073e140c84647db886a1f6c1d5509588fe424e82d838ca123125c23d4f4787923d1a847c4ed095611f2846c4d90995422e27c85030add422634f86b106ce1aea843c52d0d3d421682d8388a107005436a50818c86168283fc58f04da41f610581ea98eb35a42438c74a0f71a2c2dd50798d1616d283bc04720c941d63798762a0e70b340ed507185c21d5a837c58d07ba0f0a806c1f7201941b601586c6a0cb1634832506b802e1b62834c72906c9419e2768400a0cb0f741e242f38b6e16cc179906389b61a2a830c37d0afe15ea82fc12d20bb009c0364af995f20ff282dc75b0001416600d86d89ed70cb47b5505787a60eb25b5c3d516d5415610281c6a0a710d478683fc820b048c00a81050e1e1b52828c0150d9d413e17f82b0a09b161c421504b8a6a0ccc0bc50498d6e18d23e1c7c30f9a1a9a823c59304da411610081eaa0870d440cd50418186024a7a3cf47078540fe1538656a04b07f4806c01703691ebe17b87aea01709ec0f5500784ba190431c50038186004c36986ef0125400616b82b29feb0b5c7e0475f8ebe1e5c2f04fa1825a03ba7bac58700620e927a3c43107f9220e18682b0908700c40e747db87fa1f2e1e4841907411f260cf8ef507591f161ef87c1807601a23ddc41f07f91ebe15a82b0821304240ae47a9886a0eba3d0c6450f3f18143c8429385263d1a308c61110850e8e1be83a28dfb068c37e44f58a3613d23cecfa111051e6e03d90248f1f00ac7fa46c98d7e400a355c6c10d551a3e364868e8e970bac7ba46858d821a120b5c1a102d51ace35e86b28d6b1af435a412b834604aa093c1a3024d04a60d181288d4f1afc35346a98d7e1aa2322c6c30c891ca63cd87288d9f1d2c36747118e961c42385c74b0e151bce3a586f28dd71d2c37546f18f1e1bc2374c78f0dd11e063dd87808edf1f143b747898fb61e22391c7af0e451c263d787088f2f1f043d446ef8f821bba3cac7cb0f411b9e3e586e68f271f243cf455f8f3a157a3c8c7970abd1d563ca855e8ea71e4c2af46db8f22157a1b2c75506c91b363a9836480031b3400046cf8db600020cfc6cf000106360cf818c818f0694063418f833e063a7cac5451f291b16362900a9fff06b48064feb80623faa7fdc37d20013fe619190069fc700a47fc4fb586fa3ffa3e7c6c30f9d3e761be8fe29f2f01147da4f8586fa3e5a47ec4df1f391b2e17588fc8d8f0df47c240cf835a033a065c1ad019505d60d4817487430df41d040cd835a03320b9c1a902e505c60d4817088270e04209419b834e066a0cbc1a7032d195636586548ca71b2c32946518d9619421cfc37d073d0e961be83a488f30e0c23c4477870611da1cec37d07390f161bf83c487830dfc1e043c386fe0f0a23dc38308f511f61c1847c88230e0420844178702105a09ec1ab027904de0d58136827306ac09c441587021052358c6c70d611aee36286ba8d1b1b24346468b8d921a2a344c6c90d111a1e3648686832b069c0ca4199834e06627efc37d1fbd3f860d58ffa9e9f01f47a74f8b806e3f823abc3650abe3e2c3ab474d8e9a0d923acc3650eb21d5a81ec591089e3efe02083c6850f06447df428185020dac143503b9dea1cba50ec075143940e603c830904710b7e02182dea06f3c2c20046d58daa000281ac26f007e07ba0d9c1f9036540ce7ea83aaa06300941c5502f83b240b616482ae8df31e3c37c502b804e3c924d1c4b3075d25c64b8809b108d)) (q (ReplayFast.packedGroup 6 0x117c4c3862112fd21fe0d381a9035621a40a1887e824f05940934939927205044d65265828214844d74889834e06a40d58889028221c2931c3790b5e195a930c0c70dbe1b3292fc0f905b641a40c7514fa29e262a92ec56700ea01f422b40d9804603641c6525b89da105a92cc35724af18bc35d52558a5205d217ec2fd0561494e17680e524a3138c09e524f84de07aa926c52902ed044e089854f032d46762e8919ca4970a840675249884a1052923c5cb04ea08e2922cfbb230e42da198c331052e0942921c5c10d413f567ea83a8a4830b04158523f80560e7a884c3df221148f621b8f40a4770c24865523988fe03d291bc0291df548d6158923385c60aca492c563078e24941e051b98b8a16148dc52318b9a0c9a917c3db1f25457685c847d22ba11ea916c4910d8d3fae1be8feaa45723d42a28414a03b010405b4a0f8b1a0f742bf85b69417090c80e49a980de01a4014821e934f06b40d3837906da02ec05b803f04fd231e0d381ab1416269c07c88c69193069c0d58a0f135203e4464522989560462913c1170236011426152258cba29aa911c03d016d488632e865b1659487e25684af153548762b590610af615f42174f3f835a069c79f521b94820f4c58f52198ada06b40d5806700de00ac1f65217835a069c0208445016d48561e480688c1307dc3045213954a0f3c519521187ca087a4c6c1a703562632392cae1079e28e20b5c16b031a1c9c3924a5b8ada159c2b58a5b090a29827e6c0251f991d4638b8750a41f07b4906c56d0ace1654265520b8132294a4dcc1ad035626e44568055108948261bb8379005a009c10e52078dce067a902c2ab022d480e1ea83cd1479476e17f869aa3370bac17181eca26f1234124c3d50cfa0e2c8ed85a2842f15dc2b8821706f609248cd8236817b148c2a19136817702ec00480bc850f01cc0c88287240305648ffc52902f147f61f2803b078547ee7ff8066a3f3207c07c8800a3ef2b441668a9484b30abc19082b284ab09541b88258a3eb15f486151f3886a404a8f8c37506de0b8c8f7c1cd038e161412b51ed80da13642b74f1d88723c727f3c29508ce191a266c2e109aa04a47f380c6899313342b184c8a3d7136426151e981320d040c751e786fe0e0422951e585ca0a640ee8220a3c700dc08f51e1a3c60acc7afcf5f0696066425e91e0a3c70d448be819923c3152423e51df89be135c1e2424f849e09341bd51dd86a6153435d51db8ec21e8a8ecc077088a104a8ebc5c70c71402e01f8593201547562e4844908251c2e3858762a3a7081401480390b02163c85581cd144647460f6834f05c61ce28e7c6b10ac2149c35d86a0a39b0d642aa81988383000c0e081eaa34308d40028009234207aa81fc593207d46862b881ca85d3163c103858105de0ba48d081cca397092c21751c98ba20d3c1a39126a1e70d5c87951c78c6a18fc14e8656a38b150c2b784d909ae3faa8e1c5d1233a3d3c1e183c7230f150c8c351c18c86177a4bac9750d4d46fe12e8234a37300240018237046a072c0e791b3064246e28dec5cb046946ee20e8af9071946e61a4829906f546de2998178a36b14bc0bc51b3839e0bac0e551b18052085c0e651af87aa0e228d6c47d08f6135c2655161808e45828d5c029040a46928d4c03f0b2609ec0f751a78a5615ba8d2c1cb065207328d1c2070b1e072c8d0c00303d9467e02383c6a33b01f4209519b8642073a8ccca23040a15c40f651978656073a82ac02920a91bae3758762a32b109412d50f38aa243ca8c9c039041a079a872c59521c946460918060a31f458c2d1518d8a8a152c23e518b8a1611f2191c239064608d28c4c2a90199461e26c9008a30b10dc20051838a4a10a2211c42307b615ba8c0c235068e0b948bd517f847245ec11a517d86a2044c0cdc54f033544a62e89128a2f70a7c191837aa2f312341c5516d840e163c2dc4a8d807e45b2518ca8d146245c60d681ab007245c28bbca9f02ca29ca8b8c02922e145d60b28a2ea243069c0d59120a2e7069c0d4830902b145c61028066a2df06b40d3916c9ecb00b40d481ab1ec945b613780b4a2d70f240375169805e03ba8b3c1a9035603ba462c1ad034e06ac46288010136221a8b2c625053a19528b1c76b0f4545862ca83c2a2bf15dc2b886550c011c4608383af0e221db28aec4d722b7152c2b7503f8c6e40fc0f551598a16105233aceef1dea0eb433a81d89fdf135c7f750f5817a02e42a7811306a201cc0cb48f5884a43d2419c8f5010e023441948f591ea022440551578552033a88cc1fb0b4644640ec46198bca1864329515589d21a328a9c50b08f545462c5864b0c7142e6292852b08f53dde2e08f768e731ce485c50a38e72428a84fc739213d422e39c908aa0131ce48044f8d8e723e323a5c7390e953ea639c8fa88adf1ce42b7437b8e720dea501c67b0c2d243650d89ae9157280c45580d51219453e0a189229f9300947e4838aa29b111420b514b8e1e04028a4c8df01f221ba4abc92f13360504509494f919a255c0a2894ea26f11d42894a018b9e44da4eac9d51401451e01881caa28b12cc166873e928325044de80fb1125450e0f881d6a283403489fc0171e0544f62e790389437286c0a0893aa27701e40b0463d85b218f24eac5d713a944e63d38774a26f0c2411b513580fe) (ReplayFast.packedGroup 6 0x99455043d99e2e0ff21a1c3d5155909962b583730d6249e20ffc65d1569061e3e686a8830306a40c08187028e069c0a2856b06e61ac447383150a3209940d6880303fe238c23386c3033a0d0c34f87530b9a1f3435485d5085a23621a1c1a9034e06ac43184d50e822392132c1810352069c2b3836d0a7623a435d81870302051c0a281a7035214ec47485390bae236a0ffc181030e05140a381a703520de432981ff0a7614e4474862111b507fe0c08187028e05141a18265034e06a41bc865724fa239c18a85190d7e16640d688030356218c2b68377033a1b842af87550faa1d0c38e876f0d4e07fc46b805707b20e142a0868b11c915060d381ab0352218c2b6856b05c2199c0958fd111b907fe1a181a703520de432b927d11ce16640d688030356218c1bb83730b5a49dc47288cb05c219a402a829103fe234409581af01a20b1a1a1c1a7035606a443184d309aa235c2d688e484cb061c0d38181028e05140d483790ca649f447383150d7e182c0d688030356218c0ce855908be119446d88d70d7a18942d688e9119e239419e828d05c23e1a0c3c181035a069c0ce81a906e615ac1bc887f04ca235440c867f0e82248417081870ab2119c22f898712fe194c35e86250d62182c474895d229e0d0c146831f1f0d061e2a0856706da1aec33f818110fe1d0449084d5034e06a413288d50a36067437e855f0e3a1b843e382e1035a20641bc81870cae166493e8685229e199c93a89810d4a25ea0c3c1a704ca189c4bf860b0cfe060443f8741124213540d488d50a36067437e855f0e3a1b6c3bf86e10f7a0b840d688190fd215b41bb8379130e49a40c3864724ea1c9c2ce897b0092250c11183f507e6161c1d38591087e02744ae86290af5189e305867f030221fc3a0892109aa069c0d4826511aa146c0ce86fd0abe1c7437087bd05c206b440c87e90ada0ddc1bc86bd0c4e18b44c39269030e191c93a859d12f6250c393804904463d441fa47278e3a49ca37ec181034e099429c897f0e36175e31385d68d03069c1d8844312f6166c58a45d786e615ac358869e830f166413281a7130e060443f87411242135417081a911aa146c0d688190c16162c93e8fe7229e1edc18f87cd030e1b2433386690baa175c4c0896912fa1a044a746bd86f21884329467f834e09941b9856b0d7e19fa352c1a7035a20640d488d50ad6021c7ed897c8b5b0de42d686568d030dcc2b5837904b610bc2c081bb071e16da33fc6b1131509961328541a4fa1a72132c541035a06a40c08143101214f42b68377034e06741bc8265123e194c931862124fa23fc48c80bb0dfa453c146809908be299435f8a6b0d1629a4490867f0d021a92132c541030215b41bb86bd0e360994345892084cb182c0d681a90286202447f809908ce0a54361853d10fe067426a86fd0dc21b6c2af87450f7a1c9c38082650c8e47a4063859d01f2076402586d68e37159c1b686ba8d7b06042b3836d0d7606b40d48143101214f443f860b0c66246404d86fd0d7a1d0449046bd89aa1af237ec1a906e615ac28c86b112451af60d681a91012119c14a86c30ada067437086db0abe1ef43bf87010c8e10fc06385990b360e9c02483f3122915060d681a90302050c404887f034e0d7c1a2818302fe0d0419f88e911fe243c9319281123e248423384cd00aa49fc4754181834e06a435e89850302285c2a08345068223a493189ec8a8306a435e891d034e26141bc8181142e194c93e8a1b063e148430581ab116e1d0450c84d505c226b40d68849033a1bf447485410d6a1f743ef86e10eb2117c1468a150c4a27b237ec3790ca606b442481a7130a0674931862113da2854146853f08be1d5a0c3c7c30d0906060d586bd116e1d0450c89ad035224740d68849034e26140ce83730ad6049c3a8416982d21d5a093c29509aa0b8418f86fd030e06041b2871b024d1bf618f852108ce0a5426a82e10eae05fc0b286fc935b1af40d3898503520dcc2b586bf0ea124ee0d38985067e4a0450347518d62286a3a6c71b09a649d235ec1a7111224ec0a086bd09aa26b43a0c56d06ee1a2a38cc1a7066e4a044b946bd834e24ec0a081ad10420c4c444819d03521d344a5805505220b7435e88e9144226ac3618751066e25cc94089ad0b3a0b741488055034e06a41b98379010a05944a7812b04b61c640d7874103fd1d4616e8750944306b40d38821033a0de4329862124c6267c05d896508be288419c8a2724c11af644482dd035a069c0a088210626067435e833d0ea305943a8474d834e24ec0a088890e9a0b6c1708973135a4a062b690968e9b24ec0a081a703521d3419c8337067a25944b988e924ff077493e927b0c521a7a93dc37906da49ea93ec3730ad61ac293dc27f24f3173c34f526386f2188c329474d927605040d681a7104206a41bc874d051e0a3414a894f12ca26ac30c86530c461a823a6c93b0282067493183130e9a1d2449d831305f149de1bc85b10cad49d602b927382ca04aa931c1a70d861b044d59263135949ae2e6857a927706a41b9856b24d61ac449d475180aa0a443a8812aa4e301241f9526f95de2bac3218aeca4db182c35d526b8d461a74351856706da1aec2e3869ea4d306b40d38819052a261a490c1a7035226240a18920a29f069c0d4914ea4cf06b40d3881908ce))) (q (q (ReplayFast.packedGroup 6 0x1b8438e87d506c623cc1ae831d122d0d8e21e81ad0352202443f82e109aa174c1bb837306f217cc8a786ab120e06ec16380d10256012402b82230b6224521aec1ad03520224404431d887a174c0d485f50be20c74354914e85230314323828d028606a40bf88eb035a2024093887f05c21b040c081a708c6117c2328917123224542fa85b111e60d7414788e9068a0d8a0bfc1810c8e0314093887f05c213543608143035206b4404819d10fe14f421e836508c6245c2f8914f0bea0c7402a82910ba60d8c354817f0fa21c5c094443d8352146428b914f0be2245a1b2c055052206142af8701018d0d8e0d681a91012174c0ce855b08c6245c2fa85f1063a453c3ac87d70d510a363e181a7051a250c0d68819024e0314323818106c6118c233897d130e178c2f8869e86c721fc0d381ad103201540d488d50a360b8426a86c10ba6159c0ce836d0e4e1efc2af853912fe0cec4c386210d750cee2ce87ce851b1f0c06281a70352235428d87e9035a2064093864710fe0b8426a86c10302174c0ce828d06c6166419d879f130d0d8e0d381a911aa06b440c856d033a0de41b189870caa0d7430592670c4625fc36d855f12ba1dfc38e8727013a10fc93a8049074e0fcc4bd43638ba6159c0ce836d06c349b42d6428d834e191c062887f024e06042e9856706da156427785390a6e25fc4c1828d06ba261c35d81a7035223540d6881905c213542b6860b0d0217543de87bf0e9a1c9c938897a86bb0de43108654867716947bb428d834e1fa42b3836d0c4a1aea093c647018a049c0a281a702861d044c44127818a191c3a08126831f07440d381a906f20db404b8263050a233a0b4c01f2125049e0d381a91242051c47240c58c8e15b41bb81ad0352049c48e881302d20a4414a88ef0ede03143478742818b049c0b481a9035a204c062829111de0a344828363034e23840d5887106ee0db426a818f025203dc07c8fab1225063e09381690f421d540d481ad10260a3c47d81810c8e247414a876f0bea24bc28f83610ba6061c38a418582fa06143c68128818b06a40d680c5102505a60c081a9024e1f9c0c78169012e069c47081ad10260264482809b12621f0c16ec56706f20db431992590506115c33f85c124ba10520b4c1ab0352049c43881ad102605a402a88ef00ae24a402487e7030215b41bb83790b8216ac132c3f30442088c2ca90f882d315b41bb82dd035206b4093881302d2031c37f818f123a069c470833b035621c40c0856d0ace0ddc0ce836d0d820b84266836501ee03e407d8311122624d447d82d9098e17a42fc8264831f1a740d481a70c8e1d541ae851f12ae049c47081ad10261f9c21e8931031e026448286330d4a49ea0c7c127035210f4498875506ba147449981a70c8e147c4ab8557123a0c5435f816911c20cec0d58871035a204c0ce925f12264a043a182e10d9a0d9436f8729018e063c024805701f624a449a83b111f910f60d481270eaa0d7428e8933034e191c28f89570aae247418a86bf02d2238419d81ab10e206b4409819d0136497c48992810e860b8436686df0f02031c024805712523e6447e83f7074e10f21aec7550352049c48e83150d7e069c470833b035621c40c085d30ada0ddc0ce86a90fae1d6417082dd8d161d0a0b4c1a9024e24740d388e1067606ac43881ad1026191c0c085d30ada06742ae855b08c6119c4ab876f0bea17c43aa831d0d521f5c3ac82dd05b60b8447789130e8616bc87841278c8e06042e981a7024e22240a087c70fba05a41ae87190e86135437e875524ca1b243eb87270c8e049c0a081a7035a208444487c70fba05a41ae81810ba61bf493287550d921f543a689930fa6181419c8965066e25cc0248055129647942cc85b10f9e1dba37ec647024e05040d381a9035a20840c08085129e17f437e47dd835a069c3238127028220840c086c30d7e1dbc4d785f10df91f1e0d681a70c8e049c0a08821052a1dbc0c081a9051e253c2fa86fc82d3191c093888902d213543a0874282d3069c3238127028222240b482db05c225cc94087428f87490c0c046fd810e266a0b4c19d024e0c4c37e87590fae06b40d38647028220840c085d3035205a42ab8085010e253c4ab85fd0d521d5237ec1ad034e191c0938141104206040d4846308ce255c3b785f5010a253a093c1ad1092275c0d688490302049c14a86fc824f1f743aa81ad1092060409386fd942e17d43e341278d7e1f0c0d68849035622dc0d389850c8e06042e9856d06ee067409387430d1a24ec2cc87cf0f7e1d6416d92810df91f760d68849030217f43e3c08714251f0e0b386468c930a5423386488f4306a40d68813123a191c0c0828f052a23ec2f9876e8f3f119c3cf87ce8edf069c0d48937028226aa3a1c6470e8628623aac647034e06a4486475386f20db411b823300ea0a123a8c24b04651d1678d870300011d0e0d381a912711bf632381a70352281c4b68143121d1af60d381ab00060462352c1810b821a7c350856706da19fc342c5930d7519fe2e08fac8cd3162c8304647834e06a40ae8ab30cb22ad2314c1ad034e267c42e809913ed189e2df864b0b1618da312c5bf23e9175e1bc836d04fa164c14145d5852a19122d6c29508ce1e822a0c4d520e109961c182b30af611f416b920c830306040d381a902ba) (ReplayFast.packedGroup 6 0x196c61547e184e207ba3efc4ad075d1f7609a813909ce01aa2b2c37b0aca15b426247d983f207dc59c47d7883642823eac57306020acc1a782388fa70f343e447d185da13747b047cf84da07a23e3c4d709511f0e0f881b68c47188c2dd47bf86520b1a3cbc1b90bc21cc63cb87308f7b0b1c18592328f430d3c39c479f987e12345ec479b888212ec4924681879e0eb2336c66d0d011e461a387908f1b15c43c64791869243923c6c4b523be11e23bfd15b082d18d62b08563095117b62b985710c6a17b434c476f8a9206523acc5730ae2193413686388eab19f4620475385ce04e23a1c4790e8611f23a8c137114d1d360d581a901d91d0e29184a88e5312d41f0843e8e4f4634229471b89e20ffa38cc27103d51c5e37f849e8e2b110c20b924508251c0602283e109720f1237fc5230a56105237ec3cd07591bee25b84788dc30c2c15846df8862117a366c50b0aba457420b46c98a4615ba360c03b07ca0f1235ac4f11e311ace18482b0894f01141e244a5894e15a425246ab835606a40788a4c8d4b0f3c0fb8fc88d1f461c20b468197ba1234628413b9ec204ec33fc4dd077d19d60768f6701e919b6241848517c1192620c8541879242120d1c1a30a81092600c8248842f00a410b426585ca09920d2c1a50c91191e00c91368c8b163485142938d820a4a310c59123ad13d61be91c4867f0cfc27a42dd8b160b720c7c60b031d186617291f08c2710949154605802641022f9c5c50ea1175623385d48bd300fc92745e78b8649222d8c3e7245916be12591b88b5b16fc8a8459b8a863fba2afc2970c3115762e691588ab700e48cc45598b02468a2abc07522dd14ee03a8a8c8a6f16048b6451f861244ea28bc58d0c2514561c1879a863b174418e411386a2044a26dc075248d1356022898c899b01dc90b44638b2a467a22fc58d23f910fe2ca9124887b45c48e9436580f245ca1b1c2f522a90d8626d909686bf01e4500435d8ba2449a1adc58721cd03a629780e8867b19d42d1433b8832104a19cc01907aa0e2a19bc1cb000a08da18ec07d08290c561bf8f8285bb192c2da4291879a44c2147d19b055d0a3621c826312cd09962bb834f053209fc142837b00ea0bec158874b046d061625983ac83030dbc1b88eea828f0a5c13e41459876315c2198c44824f0a641a781dd04f9031e2b3836d0b161aea062c181018a170434f40c5834e06a4323818511d203140638147028a0604093853911b609940d688030fc2170433f857b11b217e4044894e84cb159c1b6817f8c5a1aea093c1a70352191c0c288e9024e031406381450356051c43184d5035a200c36081810ba60674132835b0672233c147817f11ce1aa43ea86e108c6119c46c88e30bc61a7a0bfc181024e1b0432380c5018e05140a381a7035606a443184d504ca0614474833711a60ce4467828f06be06b440185d30ace06741b6817f0f22181414688d901120a444a7428d82fe174c0d381a90be2179c2fe828d11c50a3e0d381a90fc2146428b88e711b21c6c317867e851b06a40d681a710060de41b6833b0c8a232c30581dd0ea609fa132c1a70352191c0c288e9024e031406381450356051c43184d5035a200c36081810ba6159c1b682650f7e0a344a78311051e0b742ad85190a2e239c46c85f111c649b432242dd8fae174c0d3819d0352157c354817f11cd0a360d481ad034e200c0ce828d0abe118c23388d90bea238a146c1a703520b72132c1270c8e03140638145034e06ac0d4814710c60b840d688030d8206040ce828d129e099416ec5190a2e239c2fe88d884cb191c0d481a7018a031c0a3819d024e1b040a281ad100606ac43182e1051a253c0c288e909aa06042e9856706da099447382918be60d84471428d86220a3c3ac4265824e191c06280c7028a069c0d581a9028e218c17084d5035a200c36081810ba6067418a86a90eb21f5414a828f0dc2238c4a784630bea23620c2c1270c8e03140638145034e06ac0d4814710c60b8426a81ad10061b040c085d3033a14ec19e818511ce146418a86a90faa1f5c370875908c6119c14788d911c617d44a74185818e0cf4062853b024e191c0a281a7035606a40a3886305c206b440186c10302174c2b6819d030a145c28a88d911ba17c42fe88e3129e0a5418886490eb216642cd87df11ae1ad4359838f0c1a19c41f688db0762237a0c2c1810c8e03140638145028e05fc19e853b024e069c0d581a910c61354360819d0db61f64336417f835206b40d3880308c6119c46c85f111c5031e0d681a9018a191c1468143101221fc0c081850a32145c28a914f122e246c2f380c700aa099447540c78302191c06281850a32453c14681430352145c48b85e70a2a246c0d6880902fe247c3f1812710fe174c06380970132026c47f891905ba1a82132c1a9122e1f8c0d6880900ae09942d58914818f06b40d4880908ce0a5417084d50ada15ac06386fb0dfe1c5c3de812b0f9e03442cd84a9071e2452132c1ad035220242b6804900ae3dcc48a4185835a06a40628647051a050c404817f123e119c14a87e30a7a049c43f82e109aa1b040c085d30ada0ddc0ce837906ca1e7c2af88eb0b32166c38089150b8206140248264830b0614063417f83520314323828d028614f4093887f09aa1b040c0819d087a05fc47582910abe)) (q (ReplayFast.packedGroup 6 0x458e2e786a084e709cc8b152178086045a7d1c7c708f51dfe0188fa28dff1bfc3bf51fd800a08d28fac2cf008647d415750b58b0615ec2c7915e91c3099c4704f5582ca036a648c2b31eaa0ac2646cc911be237d42438c8c992347f485a8c90a3fb12342428e0ea3eb0b441768116a3e318fc31d858b0cad47a60ac83510565238610088e08aa702d42a980b8a3af096c2e28238a34300fc0f345358a6a05da297c52f02e9238612291a10aee15cc47051d380860b5c0f351d1861201e411851a1848a099c8d051c5869e0a741bd455f840e16040e681c90006157c85550498b22112c82441099f820c3408440df8246005406f51b9808a12e409e81168eff135c3bf51ab87a643728d3c52309ae150c2b75187a30e3e4a8d1c41d07fd461e1d2918708f5467e2a2856ea3333e4c1d084d7234d275e241848513ad2a362418a8c816702cc0b040e781ce46da895c3cf2255085e109821684cb079413241a58d860692322c0450c890c1e03a8306a3230e049354a238072288a8c0c01523211b362e686cc9e3b160478e517387063dea3f0c5930fc1248600f8920932b173c4ca42dd8afa0b72309c5c30c251f1601587c4940f01ec50348fb80f623ea380c58d0e011b062c686c0a243010c890516f87020104874467f89ce19fa804c3e120113f961c08fe4a2db09c42c981eaa2c709a41bd4f4784ba3d1a794c00d1ef52436241890d1e52373a8adc08900bd456638480dc9f9307e47e44fbb88863eea470c1c90382072a2abc03f0aae2382183c5cf0b1e0c1a883c37f220d45567b0856902ed454610c914f805207328a1c075046d238603a88e09e3b001c0058f1c8d1f01dc22280410d1d1ee61c087b89f7f11147df513b856a1c7a89bc5ff0c361a627f7cef51dde0eac7f781d6860f155c1378a1d0bd208d4183820f22f5449e20e9092940f173450348fb8b9a23ea3e1c2b50f85449632d8e58a1f716e41538652a1cf007c3674f1d8b1e3c7286dc4b1020d42be2e185c90ca5428e1648106931313c42198988a1030f240d581ad00d2484a83ac73d221541c632d865d1b0d416e32d8d408da31b440cf504189e2100281bc64b0b6d3fbe0f890da94cb008c532435986b21aea7f3c6d715e93f6e7778af487c70f8c1e04fd18a2603123a8c0d101ee012409187509f933f2c0da4fad8d761a622efc5df03693eae32d8e469de73bcc3974f998e7a0762789c7630efa3c4a083c17d020e1b52347c3c30d1e0f1a0a7c17d029e1b527c3c65d0cb6376a7c1c01f0db1041e38781069ee7173420b4a23a2e2288a347c4cd088a1a3c8ec4f678246030c3ff46eb80460f540fd83390dd646427a8c01f123d3d1e2e78238944746ac87f8205144607b40e68297069e466c1bd4f3d889e117a789c41b1e253c768558207039a47440e54f19a3361ce21a6c34d0d751c562e487149e273d1c1c44f0f9c2219647074ef79a6619646984eeb9ca6333e32c8e50999b333c32c8ccc9db735ec32c8d7c9d673b04757c6591d7d3a668a181ca9ba738dc2be8e349b7f3a642be8e969a6b13c47844cd7890a0ce4828876299a707e450b4c7f84c6029a62bc019188b0f548424af984ba0b24872470b804a0ae4246841d0e152a362468c9c94cb0f548c84a279cbe15f472c4a2198ba15f462c4a1b95f244c2050c23b010a08d412e80a094331bc40dc4a178dae442a50ac44d0add24d649a81da94271d843bd8f472261281e288841494031cf40ed49f78906121466149ed8cb6311a499c243004610840b289330719275e32e8cde829f1c8c0a749af8486400a4d6c1fb03ad26ae2788f12933f107c35a499b803e1ad24c9c023131b1234849498b886a3d021a5c34b032d262681b8820930f10d478749858cb63a324c1c5851c51239e473857f0b063b924c0c43500e125fe763857f1cf925b64b685850afa373a4beccf30b0234d24bdcd470b0235fa4b9ce190afa384a4b6cdd30b023b924abc96d0b0a255a4b6cec30b0236fa4b4ce4b0afa39324b2ce430afa39024aeccd70afa334a4abc57d1b79253e763857d1d95252e3be90d692870f34720470b9e361c2c1c646f18de21cca49dc6cf0eda3c7249cc01f126f0f3484249359e7a06e2499d07501290b6e01082da8aa7154c0cb493184861c7a497ce4b0afe3892494ced70afa3b6a492c42104860252491cd190b0e33ca490c01d003631fa3a2c2b90e89247e2109092923b090c77b491b803e365a0b8c171064a0cbc11b4919803e006c64b4917854a033248ac27b207d244e0668066920b1214482490f890a120c66b490d890a120c669490784863792482c483194923fe21c826300e123ee288841691e71a8c3cb48ef88324212475c0c100d523a621c901291cf3a342be8e8885b70ae438f412b8206041c16d812a91cb15cc2b891c691c707e485748e18ae615c413790350bd2460450e45a98ae615c413d85a9201523760f581ef05ca088a398c3ab22c642022efc7310bbd235e32d8cba91ab3abc2be8eb291a7196c74e48d1879e0eaa467c48d1db5232e32d8c6e916f196c68c48a789e23d02444c65b19e521fe25787c890bb07743ee806685230f3487d829085370a6c1bd4849804a07f409183d506721bac0304821895e0eba40cc65b1ce5204e82d833890130d540cb47e989e21e0e3c184728fcf0b3c0f747e39866) (ReplayFast.packedGroup 6 0xdcc1bc82571ee24adc44b86111eca445492b92ab00e606b40d3837906da182c13f80bb06e6095c95683770776324416c847d08f20bdc15784ed08fe0ad40a6ca75029a2a8295bcaf70cba2b9a956c37f034e06ac08c83bb1ee14aae3088a56a4af184488a837906da182c13f81ad034e02d452b51158082295a54dcf7104ad27fe44b89e786e60de487c82568c23182c1bf889706f2279c3088655216216342f290f893cf159c305809708ae0de41b6827f008a13544f382b113f618a41868ae315ce13c455049fb8ace15ac88a49e7912e06b40d581c30376019c4f5467389da4612308c36d0ace182c35d8a99012e115c1bc827f0ada0ddc0d381ab05b21844451896113fe279c07c8a9b0ce61a2c4fd4a9986ee0dcc1bc836d1531488e0d381ab076e0ee408c49eb8ace182c04b845706f20db413f837706e62b8c51c8acb086e098c4da461186ee0db416c81ad034e10dc3088b1d23ee27aa54cc263159526d60d681ab114620fc02a89b490832a6432c8a9a8bf715b418a85fa8c5306b40d388410c5147c6219843714b9472e0d580690b56019a8cac659162142767819024a0f729a42468a4c9fa3292432c8a4a93af2b4c32d8ada912f0dcc1bc82508bf7163c1f945d18ace15ac11480791fa115061b983792329096e01281ad0356096c0f8909c84b71504037417f82fe225c1c2856b23960dcc1bc825b0bf617f42e8807d070227224e7c1ad034e488a4e4c56706da0c2c7a68f7b24ae1a6a4e3ca5d029e2a4a486c5d106f20d7434a91f0912f0e142b5842890a70c2c06246ab958e102e32e8ac0852307f40fd8ab6837b28d45218291147906962b3858d0b1611620d1d22514c105fe1c2856706e615ac1bc836d04ae10a42f585fb0bfa068c201919102fe1a620d1c37906e60944205802d034a06b40d3840b000a02dc1bc837304a206f495b82570bea17ac2b58385085215b425481a310a6175c355859507ea480c170882d94d2196453541a386f20dcc128856b070a10a41c082570bd6068c87c46ab8ada0ddc83d41a386f20dcc128840b037a4adc1c282570bea15b41bb907b06e615ac1c2842906f2095c2f5840b000a105c1b685fd034a06b40d380b70a16051c2fa8251038606f495b8381035e174c2b6837703560fd434681a30d0a28e41ea80c30d562c7c486805b0ffd1aae0d683d501862c7c486882c8d0b28b43558a6319ae2982205c1a5256e15ac1c2842907020de41b982570bea17f42fd85eb0ba615b42b3837706da003c205807723221a642eb80c707ea1a3434281a3240642dc35d41a386ee0de4110834103451a162b3836d0d09214e1c090f8834b10640d286c3803e42121a0c36d028e0b8452a8a6303f628b2170c1ad034e4aaa14ac56d06ee1a340d681a7145a290c5258a490cfa214a0d2c37306f2095c12892ad256e0e142b684190ad610a42f583810476480c02090f9077a3d943a192b100021bb4849866d13ae181452041a3835a069c0d481ab138a225c4a288ed1392271c41489b30d860a541708521063e119c1a081a3034a14f429f89cf08062702956c4190ad60e14214837306f2095c2f585f5256e000c1c08251257206ec3a692b10a820e142b5842907024ae410381f121f2000c3a692b1001210642b38377035a069c1bc836d0b1a162c13f82af05920b643718459255a4aec0ec873d0ec21c941c452bb959e28dc37b8a54a57315b41bb90f920f716341f7907aa56f106495b92b8a1d30e0487452b9803e0de41b9825114ea150401481ad035601a4037803b0432424c367848d0ec62c3c78a8b26a56f0de41b98f6504a14ad6254847aa56712148495203a406290c1e78b0aa56300640118a2ea55f2c4432c8b0e8def10e41e786f6a55b159c22c83850ada0fbc0d681a7161a291c53383cf2557257c37b92a99076027c40d46f7835a069c37b52a78ace06b40d3803f016a02dc13d8450a54b13b417b80c4a5470dfc7ad52a195c20ddc0d3837306f20db40d58aef1596295c547843704c6414c45180fb12c1127624d849d0add45462c09150a53f0a7c11050e9806a43a294ec3df07ba088294dc52b09454a6615e82aea52f152c26341e383c60aba94ad28103de0d541bd5293879a3f5a948c41d1e114a3e93b8138a51b00c43bf917b039d4a2e2729096a51311f423d84d70a96132a943c6b109f214b423d528589961d0a0f0c00303c2071a941c4e108f14a060f6829903dd49fe01c804707e149f62e0909aa4f7082413590fc8d8b1aec362854d08f949de26e84e308f148ae271922aa4eb0fb41f9802b1f6949ce15280ce9fbb16047ee527189ae14b42b7526d8b82171c329419586a204740ca526b806e045a7ecc3811fb149a608682d8a4cf16140e55019805240620a8c151033149962b885770bfd17e62fc86b085370d3c14d526385420942930c34705b143ae2c381ca82a7054c8754af1848a084c0e54a238b2a288a572cae50cb62bc292fc4ab08f103ae155847d08f603ac0ae815f00e645f292cc15d249f0cac8da52498036067a923c1fb07a6451274cc0031d31411613590448f430b8c4ca87a11e993cce374876100c20e2c090847f01e5299681381fb1e6629927c4c0ed1f1203ca921c58d0af51bae24686ea8c8f07ec323523383e24412916c10521060b2438482af056a037a915c0e50271)))) (q (q (q (ReplayFast.packedGroup 6 0x34c44b89f5037e034c89088971eca45c42b68567035a069c1b9856b06f20db4953800d04ae16144d28f710b82114435d858f0bf61a6405d85fd094607940ef835b0d520cfc54a8a3f14fa2c1c589801510fd0cfe35485670ada131c4fd81ad034e06a40d589b9117226fc1fc80551176220443588bf117a11ac19f43f9909a0fe442849bf93820fe44e148b9835a06ac4df88b900aa212a4fac37306f20dfc2ca8a9a915f01cc0ad41bf912e034c2b6856706e60de489088af06fe06fc263846308ae269412b48c594be400c51f41bf81a622bc2ca804706fe225c1b9837906da06fc0f59257050506fe4fa80d3112e3d948b881bf13ce11f423d84ab08fe23144f9ca890cb22a1a462d22d147122be0699121112e3d940d788af118a28c45278a9514da2a4c54b8435002a487c80948c5912e3d940699121115e15b42b384cb08a645c44f988c513f7292c32e8a40918b27e47b288c514fa29343fbc4350fed23164fc8123118a068a4fcc4af09662c8a4f9ca3d14ba2c4453d8b09024612c446248af8ada034c89085670996225c7b291710ad60e0c23c847d09da12a42c389f3147a2c1c53d8015115e164c7a549f3912e3d942b680d32242159c265847d09da45c44f989f509662c745258a6b151210d400a8f4093eb034c890884093e715b406991210ace132c23e84ed13e6293c4c38a9493e7225c7b2856d01a644842b384cb08f211f422984ed08fe45c44f588c5130e267651f812314f91a0e2b38453035a069c1bc836d05061a0c4ce49eb945a48b4526499d933a216c04c89f493cf0e0c06988970376078c15886970af51aa6354920315f526962c99114916b293c5168105149922be52e923d161918463088b128fef004c80941e9840e163c0f446118cb62c6a1a0d1710f520eb451f83c907a614dc58a4147916622bc33888b480a3114413f80ba809b06b40d58051009a1fda069c61115c218440a38009068200140d581ad01a6019c4d28069079207c44f38a9715a6451459149e781a6225c0a38005035600240d6806704320d0430881bb134a2b2454784af205a18aa4d2c56d0ace069c0d584c30231034e0698ac890bf10d452a40d38c222b8444b8611028e0d047b280090ada159c0d381ab01a62694261811910bd2696006889706e60de42c5925686830d0458e89618cb22c6a1b0c1f1037640ba1a0c361112e3d94069858b0ae2051c308896105920d0456449a18cfa44624b0c5e5112e3d940a380090c2215b42b381a70356045c15782b309960ad417b847908fa11fc276814c86830ddc0048005034e0db40d582d902320d0495748db8ada0ddc0d681a906f206ac11083f3147a202c435805511d90d06255856d035a06ac31581cd00ce0aac1f980c509da11d47f586a90e7e0eb43b4876d0ef21b7420081db0862097487a83408d53480c58083d3147518ae1bb81ad06f206ac0f88221242a1cfa2f2c30d0a1e0312069c1470c2200242f280d30c562b22069c0d30bc91a0e3418b0723e22c32341c43508722c62069c37906da09fc2b38451034e06a40d58ae315de2b845478a75086a2a6448188a312c2034c318c0fb202518ae0d381ab022e046416484ab15de0a3457045e5835a069c2b3845106f20db413f80bb14ad0d8644b8147001200143088567035a069c1bc836d03561794228827f01760d8415781bb00ce295c4f58aee86c3225c0a385e506c20ddc1b68147001206ac0d3811905b1179600692aa86c312ac164862b0ae6051c00480050c22225c2b68567035a0dcc1bc836d0356114413f90f504ae17ac2f28ae1159218c40f881cd00ce0aac1b080c50b6a13b423a83f31f6a0d049018afd130e2962318c1d90e7a1dac1d78a57086a2b8a315c897028e00344f341478c2215b42b381ad034e06ac95081470d5200f437189cf0c5618c408c868309851aa63548ac890c30db464846a98c222b843548147006a002c95085c713fe162c42fca8f14722bac9238af68d53051c57192a1112e06b40d381a9016a02dc318862b0d52056c7b289ff06fa0e0c5478aa114ea2b7c5738023095e12143f446a98ace15ac35486830a251aa60d381a902b227ec341c38313fd175612e911a863f016c02c87f484bf03f407f887c830f021c0d381a91206026446d41478c22159c229836d028e4a8444b837706e60de45718acb15c2295c2ea818715c210d40d481ad101a069c12f826106e60de412b8585063e20f420e808b15be00c41d083c921b90c7e2d68aeb0ba606a40d6880d145615b41bb81a7033a17f4430831f0a421a3457b885f0d521a0c86941878baa10d430581a703520dcc1bc809911b6095c2e98087132e17f42fa89a5030e26822eac4350ba91ede01b80688bab06b441f81a91206182c1b9837904ae174c04389f30bfa17d44fe89f9030f0c7c29085d5030e1eda950c611112e159c1bb81ad03520dcc1bc836d0356114413f89a715c62bbc5658ae114ae47c41318903107e030c0438a3925423cdc0149214a5430de41b6827f0ace11441bb81ad06e606ac5718aef15962b8452b91f12542098c79b8037114620fc02b8a388c230dcc1bc861104ad4ae61bf8f6c8c23225c308837f1ee2164457752ad86fe164488a52aba22a0dcc1bc8256a4af095c88ac5bf21f140760d681a7089e407256dcadd0cb22b6a308c37f112e) (ReplayFast.packedGroup 6 0x6f62b680c7008a00dc1c089e50012265c1b681a70352056c2e68415082e06941f9837722420de41108431083209f41cc85e70d5206f4250829194020a4456a44a1834e06a44a288ed138612840a18a50837b06f451d44a1835a069c4d98945013220a21ccc0c70012265c2e6804513ca105c2b384590ad60e64316923087330de41c089e5018e00244cb836d034e173420a8417008a159c0d2856b085e15b401b83f3224209f40d5857b072e11ec91382c914ae146457089e5132e031c00483810b9a105420b81a5006e448445e84ad15ed0a565858b29095a2c7a0d2c1a52439031e89089e50702265c062856d0ace069c2b5836d0356046408b82c905560e64002874d0b9a031c2088295094214e40d290611eee12a4918847b0d76110c261453986da173420884ab06f209f429c851914ad14e62b683b107e5146656484310a32110c2fb8a0103b21cf43b583af15c114661bc8377043a06b40d5862114722804279c9b3104a015c44844a186ee0dcc1bc83d1044247ba1e8c1a51fd10a564cb83990b9a031c20881a70356045c00282c9023212ac8908381035a1edc03383b10b562b843158ada818f265c0628399034e06ac08b82ab000a1d3408c9121070215b42b38377035a0de406382951172019c10f83d109860fb41c7847a87a306b42b581ab24461f147b8842e852b265c0d581a70232031408b8399055600143a6836d06e6031c20382c909560de44f2912104fa0fdc2b6856706ee15ac14a83c90442128430590b709861aa4234877f084a1ac421d83d1100e29721e8c3d10c5110ee56788bf146d0f460d3819d0bee2804342860d0d7e146429c845b09e61e2c3c487810db60f4421d4685936e273404f894c8bef28f451a801d120112861bb912106f2265c0d581a70232031408b8399055600143a6836d018e088414a83c9080e10642e689e504fa0e042b6856b0bee13541e18571039a24fc21284a113ae1a1447e8a38927f0de41b6827d14ae0ddc1bc8221147223f456b89af156d23f60d681a7140218343108825013624fa310ca9915dd18360d681a7136a20ac04c89468bef15b42b384c30b2e1aa423d83970af5031e2e683810ada159c2b5921d0b1a031c261847b1fe248c214ac399080e265c062836d0b9a069c0d58117055600143a6811906f22794890827d070215b42b38295243a16342618a5708f623f41704295834e06ac08b81190ada159c2b5836d052a1aec3069231084a0fd214ac37706f2088416484ab0ada17dc3bf84250cae18841f982e1052a282452a45f78ada159c2b584a907ea11ec85b84c28733265c0d381ab022e0b2408c84ab06f20db44f2912104fa0e042b685670ad6003c00885cd082a105c21885f70886130c23d847f073227fc7b2902b241210bc47e86250d520a545048acf1faa2b32504c1ad034e280439f88291366251404c8a5c940307dc0fd8ac293ff0e642b6856b095117de4cb836d034e173420a8417070206ac08c89e50ace15ac22c86bb07761a642bd85f7246127d632e8ad293cb06b40d3837906da00f403b86e3016e1124890827e932f27d428592b692df3d944dc8a5322562962480c1ad034e06ac36c87c920261cf40ed81d9013e027451c805b0fdd1a967b289b914a61a9452c485994d612b452e484591f2021c41b4839835a069c42289e5013225ba408c8111072023442c483d8cba29820c3c1ad034e06a40c3883d132e27440428900932f026404e899693eb27d495b49fd89da0ffc2008431030d27d657184d501a644842768377035a069c1b9837906da06ac5708acb13ea1c9c13e8a57086a061c1fd89a90eee12ac77a8eef023604641d582c9006e076451c805900b61ff24fac36d06ee0dcc89083791596135457081a70ad606ac01e8119022e12ac23a82c90baa00148b388ad14ea28e400d87c907920f3c1d18ade93df416450045d5807a06b40d386e30baa02da4f3d12115b5276601186ce939700940db49c58b06181a493c1ad034e20a404d894490bf217c568484ba56229e23dbc1ad03561eda419c1ad035220cc493884b010a27624dfc5cf045a09c484d49b9835206ac24c9168935310d43d48f0b07f5242e2128ffa9207163c83048bf87a62b5245eca6114822b4c1d3856d06ee06b41bc8b1f24360fcc11081fb018620a245dc01703ee3c12342c68514b122e61bb81ad06f206ac01b89a88c1b0de432a837704420db414282e114aa299c5168a6313de07ec4e2860d1395201e51683d314c5063e5678b0d0ace06b40d4837906da297422c828504c6063c403809b120522a61ee86c681ab242c06a88a8915b06b40d5806700d2225e0f883c90e7d21ae0d681ab0056019c03483eb0c55214601b8118906b07c40374831800a159c0d381a90ad603140ac8512901b10744c9433f963629f44c98afc830f06b40d38187067e20340468817013e20c2406c1ad034e06a4403809f10050cfe0d381a90112026c04388cc830f061c0dfc1ad035220d4046880c81a70cfc1c180d3037e225c2b68567035a069c1b983791eca44842f289f5254e132c12b800508f211f42c289a51ee211fc27689e708a2073405d82b503ca0acc17b814c8bf7069c0d585fb115a220407f88bc8bf717ec50480fb12dd17ee07e80f913210cfe0df8567034e06a42b5833f0a260fe60398fbc867f)) (q (ReplayFast.packedGroup 6 0xe0c0638365154a173c2858539160e0014013841d132a29ec11d90cc830f0ddc1b984d5030e00144fd9107005243dc112c30b018d069600281a70356011408c84d506fe031c0d6856b139e1b8c1d883bb099a20c4112822f106615ec1cd8428830f06ac0d38045023213541bf80c706ca159c0d6856b1fca003c28980750ba2031411681a50f6e1f141d88429030e20b20d2c4d513f504560088115037a069400e8a34837b007455e41a5808a44841bb81ad06f206ac3db921100cd045600880c706ca159c2b58f65022a13540228fe50237144c4294115803629ea026c56d0ace069c0d5804d059249ac913811b0a7a045208dc1a703560134164811b09560e6208ac1a703560134164811b09561f22026c9e704720a5406381a70356013425586bd0232002401e811514c211e423f81a5037a29320d2c74d056a1a9208ac1ab034e01342558119007a002411c8049052a44841d3856d06f20db408a876d075610e414582e106360a1419d88bd034a0fcc28d81fb124d0cee1c480c686373d3406342e18356069c25581190012031c0dec0150db21cf40de428b8472448414a804d095604543b683ab086a10c43b181ab034e046401e800902361af402483a7018e15b41bc836d07de0b8412e828503b6172c777831b051600540cf428b94fe431c145431b8862012489080c706ee0de47b2874d043a0aac493823703ee2afc55d817f08250a2e4258a7914fa0cec1c341158356069c08c80090516031a026c23900920a541d3856d075a1cfc3b681fb03ee1b740ed804d022a0a34828831b07de146c2fbcac11eca29fa18dc1ad034e213c04c8990822b0c6c08a8a60809b08e41d6876d06360e9c2b685670986013408ac96f20a22932026c56d074e159c26183ad0eda1b740ed825d04721cfc0fd831b0092031c146804d022a414428d83ef05c21c9c7f280110d9d146e06389b9150a0e24540404d8472013436743898b9619a211cc295074e4484063856d034e06ac1c4851b0472046c93584ab146e0eb4146876d148e1b742e581db04ba20e41f985d58cd20fba28dc3a7052a0e2489081a70356146c5168a370b5700f4914831a8a370e0c0d381ab006e0464255851b00221f2228dc1ab034e00dc08c84ab2242031c77d88ad14a90e262b68567034e06ac2618851148108e60d381ab047212ac08c80371fa108e61c49121018e0eb43b4876d0e421b7428d8009000600dc08a8a3708fa0a340ed84ed148e09742e5823905ee0aac3a68f27145d146e3e4851b0a7b007c00d8a3b137228ba28dc011224222b400f801b0a362b3229cc56d035a06ac3db80670b560fb228dd12110d626e45394389852a44841d380c706ca069c0d58a9f15520e0c28d8a33006e49ac08c82c9095621ac39f83ad063622b455181f10eca294400892190eb60a341c48ab108421894557451b852a031c1b28aa90706069c0d5851b0956046c08c82c9007a294429c873d0ed60eac21a918b154d14e689080c706ca2a7c81381d915ea14e228dc51b018e0d948908a9f063629441d6876d0dba0a5455483830e7e409c146853983ee2ab45588a9d0b96431228dc0c706ca448454f831b14a20eb43b686dd0ed23d5c3b286e5002615b41bb81a703560b2408b82b30186017c0f881fb03ee074c5568a9d014a1604218843508721a2c74c8aa715620b74112890d1e9d0c6e06381a7035600f403a85d50592045a14ac1ab034e15b41d3856708d2130c08c803d244e0b2489080c70636146c256885915ba004c0cf90dd1dde10c421a8439204e076c58e8b2b052a09747a785ad1219146e18d8399a2060eb218dc1ab034e15b41d3856708d2130c08c80370012489c1649121018e28dc52590ad0eda0a2e36e81bd9ea6076a0c6c0031f25049621b9040818f265c2b68567035a069c2b5837906da06ac063803d02324484092818d0dc609fc80e84c3070611ec8158ff31e4906364cb80c5018e448409281a7035600f408b82ab023206f42b6856706ee06b42b58379000a1edc033874d043e0f941f5839882d7069c0d488ae824b069c0d580c7007a045c16481bd06ee0dcc1bc836d159628e455c81f700264412063ca570a7206f406380d3132e03dc1bb81ad034e06740d4837306f20db40d5912104fa08745158acb14722ae40fb80c3105e20143f88815104a208c28d831b028614f4145826102d6063409290688a7314e40de8377035a0de40d5803700561edc03383eb2242087a29cca57018e0de41b6912104fa15ac21480d30ace061c22984d5256d0e6695a84c2837b06f44cb856d0ad63d94254847b256d06f606380d3132e03141bb81a7035206ac1be80310b0e072c0e781bd040e3f747b282ab0236045c8dc8009007a056c20a8399031e146655284a182ca29ea1ccc0310b0e031c06981bd1fba069c0d581cf132e03141558117007a295c1cc8a38882b162c7a54399818e034c0188587034e06ac0e78997018a0aac08d84ab0fee2b8a0dec0c701a600c42c381cf0396265c06281a7035648140d2c37706f2010c79140c7932e0ddc1b983790702279489080c70012000c02280370b9a105420b81a5044206f47b283990bce161c12b81ca873315b41f9837706f2088420c81a70352056c1b6827d0d5212841cc8519159a07ec51d45198ad605fc933842e87332c045408993164d) (ReplayFast.packedGroup 6 0x148b3405980021bb40d481ab0476024c849847f01e20ad4842871f0d52400c02b805914a606ec44c46a98d5228d401391668d5306ac0d4802d01dd1696003814107e6297c0be833f0baa16942108b1704962afc352c71f0d0b0ad437045a5918a424c013836188fe459a19fc1ad034e06a419f88d9010a207219fc1ad034e06a404680891005001e069856d0ad6001c25485a50ada15ac25481ad035229f458d833f02ca12341b0880e8b4b439c3be841d234613b4278847b14fe264c59040079f061ccc873877d035206ac2d280f1056a3d948b38685004e06dc0038a3903fa2baa342cabf224e2b142418ac108f62afc333c4ed2345001e0d581a901e20ad438f8ae30486459c20e8aed000e009c8428f770b1a1c922d2c0d321ce1d8c2b6856b08fe127c7a883830d0a199c2cc9093083a2afc58b8957005a17047b885a503951a167a880d321ce1d8c3429127157e2c5c58a802d0b0a0e2c40983cd03960f2451f8b0722e206ca342d0e70ec6199e811841d15c518ae7b284a88c53163c7bb45a58b4a180a311c2b5070d0ffe20e83ff21ce1df2306c07723a917e603b919d134d17560d681a7035225444668087102d174600d801d14f23d9455d45ab835a06a442a89db010a24aa29ec1a90356219c043889e8a73009c077451b8b7e3d6a286c17d217913560d381a902b5102e4fc901287e700f4420439b899611e21ccc0310b0e072c0de80d280a300c41be8567035a069c0288f710b2a077c1c4c451017501461be856706ee06b40d3837906da06ac11087c51df601421c3c01d0e3d0cee0d381a906750d8604488f882d714340b540d5835206ac455866701a90cee286831b80f6056a170c02f0e990a5632c8b04851722cc07d8a0c847305041bc836d1e9a1cac185823906fe3dec7a689950616173c1b9856b04e20acc2fc909a847300f443041c3807a2a8c52c814f152104560a0803d0ada159c08a843f22c20c2c7a680c504e2115c28584c680a706b40d381ab1036014c3f741bd8496499a0d9c377035a0de40d58221043e00ec0148068834b06b48e5418f835a06ac01583eb00d1061e24c8478828306b40d3853b022b0ddc1b6803d018f0b6405ec30b0565026601e8a8b09662ad2026cf65145d00f64f380c706ca0c2c06282b3059204540a08187009a3d3401e825d1de501362768099009a0f2406383650ace069c2b581ab001201f403a8119147e144c05e8a2d095613541d18a3d147610744d441878ace15ac1c083830a2500f68908115018e0c2c158899504763d3415a85cf13ce02641b9856b06f20db4007803d050a061c52181b3146a071412586b11391061e8908115018e0c2c15889950d963d342e7804d079215b41bb86250d16188c84c414193ce026408a80c706160acc16482b1056a004400289951e9a08ec0e1825d126a28d208ac0c706160ac402683c906ee0dcc80c87b68133004c89080c706ca026454f81412242004c04c811513ae013489084d51372061a08ac04d06f244841bb8049022a08740c780c706ca004c04c9176830f2b3c1e78acc822b4484063836500260264024804d07923d945399177031e061c56783cf00022b34376870306b63fac20c847f0122015c06e409981320694024804d2242031c1b28567035a0de41b681ab09aa2a9490983d3022a2a8c5568a5107122ac422c82850872098c4518057107d069604c80c706ca08b20c7c1ad035206ac402805710c9061e1bf9121018e0ddc1bc821d044216342c08f7a813302640a081a7035601140c34141809a031c0d681a7035206ac0a04099809a031c0d681a7035206ac04c814180b2016c3f687ef02820c2c3fc411b9eca128204cc37922420ddc0248099043a08840d380c70b0201341e4856d06ee0de40d586d10db2097439e81d906c20b2408b8009046a46f434585770b8a194c2d940998236031c0d681a70352063c02681a7035206ac02b886510f206947b284a10da2045404c81651499069655e86d1022a482a08dc04d03ee0de48908377009206bc10e80c7035a069c0d4811b00ae063e402881502820c2c413411b818e069c0d481ab10ca21e40a0830b112904560d381ab0b550136890811502363d94026818f034a2b3c0de8abd018608e20d2c18f022a046c7b291210026030c0d28add158e08e60fb920700bd06960c781150186004c0d381ab008a045c16484d502363d94890823913ea07dc0d2423989aa102a0d2cfb703b1063e890811b009a031c2b68567035a069c0d5818f007a01d43718119022e097416481a5159e130c4dc81db15f63e0c39e418f82363d9408a804d2242069c0d58a5d14aa294c022801303ee061e0c381168237063c26a811b0346063c0d2c04506fe031c03a81a5001d046e0c784d5018e0d9408d822d83fe2aa208dc18f09aa046c112ca7f0cba2a2208dc18f022a00540d381ab008a046426a80c706ca159c0d681a90ad6030c0b2880b00020ec437680910832467408d418f809a29ec890804d018e0d945528165159e06b40d381ab031e297401e80750dc6045c12e82c913dd063e89081150092013446d80c70ada06b40d480970186063c40585cb0ba9061e1649104822b013408a9121035a069c0d58187159e28f401b926b05920894015923300cd08960268225018a2bec2b68567006e06ac0d381190986))) (q (q (ReplayFast.packedGroup 6 0xf240bf40a3852a0fcc06b855d013213340508a63003e1b4c7ab817d0ada06b40d381ab07ea290c061881b0fde028c02d8431102a45840d940a181ae15740038099099a0a5420c8c5701b20f24050817f145a007c04b9175014203c20bfc1ad03561f02078c295000e106400f8361212502861f980d7052a001c20c8c570aba046c2e18099099a06a40d58011000a05fc51686d3212605f404b8f5708fe0594517802d01e228d415a871f014228e20bfc01101b20f241f980d7013206b40d5806f0052009c0f881b322c210fc21884ab02fe01c457c810682ff001c2ae84030132133414a8419149a294c18e87330ec2408c23f847b14b50366003829508321b0a06bc2950aba001c00f83f3013213345288a29083206b40d3819d035206ac36786d90ec61ccc0bf8a3300760694037806903e200a40138a9d14de44c481181b704b613442458317056e035c06c823d10c61fb40c5818908ca1d5a0d2c295000e007c324417f81320a54003841918ae2ab42c6855d0236170c1c0921c8237001c2b5842e8133001c2b5842f07e60264003829502fe069400f853b0b0a046c0e581c9005200b415a8a3d14f6128429cc12321061c2406d411b8a76001c0d28099052a10640f8811b147a315c58582070a722c4208dc295003e001c0bf856d035a06ac2ea802907da01a401a8a5d0236025a29dc1a501322af414a855d000e007c2e18419035a06ac58885d103e214ec567908503ee17e229dc55d0b860a5400f853a8bf345ac51e45d1852a007c29c853b95c21574003829502fe00f42b381ad034e01f489482350a7609c417b89c708b2496a29cc3f3159e3e0c1668f98834b15742e1800707e6026414a817f083200f42b68567035a069c0d581a50a721b3c0cf876d0ec63bbc2e884cb0baa17e41e4806f03e208443108069001200d42fd84b31e0e2adc52a825b02fa025c042881e8c4306b40d583f30d9e1db43b185f9079201bc0f8819f1dde001401385fb134610c479f8f0714aa45dc04b45fb800e0a540bf8add03ae46fc57b45f987e60a5400384192262061456345d580523f722e8c56d052a001c29c8419007a159c849847f099616941e78a490cb611e45204539803e0a520d2c295003e001c14a84190d9e1d8c78a9085052a001c20c81a90356480c849847f034a2c7c2428539150106968a9855c81330a5400384190ad62a942178099003e24dc556409981322a942ae8381052a15b41bc836d0b8615f42e88005001201dc03e8a51082a0694558828314660fbc37b45d18aba170c04c84170a1608b22d2c29511de001a04cc295003e10c455280992025159620c90928abb15ac2148006863b447c5344295852a2c0a18dc1a703520c6a0e1cf1707f504564b180f91149001e1f98007022a281c551855d14b205f42b2837306f2070c27680c5063a0bdc1288f650ba23ce453c41c3800e157452c8115140e2a8c2b2823b0ba2025c0e1816505ee29e47b282b122762aea2aec007022a15741f94565800e04545038aa307e60cfc0be8a590abb01dc266860d0bf2157457d843115fe12bc2e8901287a306ec0a48087068702343f94115800e045452c814115bd05260d681a9035606ec43380890fd904561f98007022a2a8c0be833f01a608ec37082b50ba2000404b872d02ca29e47b281b915750456003836515bd025e1f986d50e46052202cc41f0486274a003c01f000e016408a837906e60fcc1a1817d067e09442d285cd1eca025c20884ed0a1a059453a409786f20dcc12882570b0a46441f980970b9a0e0401e856d0ace0ddc0d6836d035610c41e880710aca175422c83ed0b260b642fd920300de3df415745d588860c543104565807a0ddc1b9837906da0eec2b245a58ada15ac31591528687001c50385cd070216942ae850b22a611f40028009082211fc3678763035a06ac48f838b155e0f248408069077628cc7bb83428b4b001c503822c822b0164003811500ee295a08ac059000e17340d681a706f20db40d5855d082610c408a8a61099a183458486cf0eda0eac1e483cf079a290458f803500de44cc05a4115800e04542669224822b0fcc08a84b1095e2c4208ac0070b9a104c21890130cb62c3a02cc007140e0fcc2b3831d00fa46740a084ed0a1610c402c8a61061608e47a682b308b2297412e8271059212bc4b38a5480b30fcc03e837706e60de41b680590d9e2aac3b6811510422a9208ac07d047101660a7807105ee3d1a003c5d506ca001c2ea8141154e10742d2805907e6050452886cf0ec610740d481ab067e06ec07d91f3154a3d9454e9023226211fc1e481150d7b001407745d5800e2a8435e85d5212a437a2eac5d50b491af62d28007083a2a9c2f285d58ada069c0d4856b0356127c07780051f791696003856d0ad6169420e8aa709522c6c86f865b16250cfe19f85d4837706a40d581bb10d9169600385a514de0d9453a45a593262bcc003899306ca2aca0ddc1ad0356227c04287fa800f1b4c3908007028206ec354841d0b4a1af4526899314d11af620e83f321ce1d8c3be81a7035205f419f88d90baa05941258a831356434453f46a987e629f452f8165029305f40a492a50a19169687387630b4a294c83d90228b4b0fcc0d381a902fa0cfc46c900302ca28bc12d8a708377001c0a085a5083a0164849847f132a) (ReplayFast.packedGroup 6 0x3542bd8031035606b43e2856d06ee15ac1bc811b03961a2c0a683770ada014c003858706fa03542bd811b10861a2c01881cb03e20aac15a80591eca06ac0d687c50ad60de402390e50ab208bc95c91911ee2020432a842d22c23dd41e4847f24de02bc0278a1081ab00f42ca8861000e014c2c3803106ee06ac0d687c50b2a0de42c6822103960df42b580d50732034c114842d001e0ee41ad40d5800e014c0188377035606b43e2859506f2163411085910caa0db401e82d900b2133414280d51fca0ef40a380f081ab001c0d680530062161c1bb81ab0f8a16541bc858d0442072c2c8837304ae05fc21283b706b5016600380530062161c0d581ad0f8a0df41bb837306f20b2402c82b301aa062406b857b04420ef41db81cb001e0d6c1148257084a034a0c4c0d506ee15b402982c90d160acc00380310b0e06ac0d687c50ad60de42bb811b0396053694e822106b616cc85785e30859046e2bb822b2322034a06ac2c90ace00f42b68059098e0acc15782b500a63d940038587035606b43e28595008e439418a920f045e07c4040869722c211ec1e4847f13e602be1f980a30e0a1b9c8c08a3881470fcc06f8f1b14650166164805300b21654023846321ca0acc040c0070062161c1be836d06164ae487180af001d016602c859106ee06ac00381ad0f8a0de416480810442028c06a4059800e014c018858706ee06ac0d687c506f20b2404082210396159c1b686bb0caa046c0a680f10c1e016413f82270471035600380530062161c0e58f6506fa15b42b5857b078e03547ba84a305661a5c23e40d58ad610142f5842c8147001c029803106ee06ac0d687c506f20b2404082210b0e072c7b2837d06e615ac15980a308fa03547cd83b91eea15ec2f5822b04ad028e16482b30082001c029858706f202041be836d0d2a053434b857b0b221954142811b031203c2040c053000e161c1bc858d0e823c7c93680d680a706ac00381ad0f8a00f42b6856706ee0de404084c700a608740d280a301fb03f41f9405380a6159c01e856d0102131c0d58007035a1f141bc8595008e118c83b88dd04e2497411c41a58ace00f42b684c70356001c0d687c506ee0de41b682d9043a062c051c0ff0afe0f7405140ff8522290c51a81f9146d014e2b3803d0ada020426381ab000e06b43e2837706f20db402982d9043a05fc2e3903d0cd209f407f818b052228e20c5c3f3034e06ac4a040ff86f20ddc10e83f300b2069407ec18b01fe03f47b741a583a60a4451b418b87e6069c0d5889d01f225220bfc37706da00f416c80070ace0de435d827f02fe283c0788147029a046c0c4c60f00b1051e2b683770d1a0db42b386bb07e6051c46489e9141a26f4307859d1649051e2b683770d1a0db42b386bb034e051c4ad897912ee183c3388b2a828f15b41bb868d07e606ac07d828b028e224c2ce8b2881e30fcc0d381ab01e222c4463417f800e0df41bc86530caa04562c68f7680b30fcc0d381ab00b2045208dc3f302362b620a6c3f3034e06ac46480ff01fa223208dc2cd165503c61f981a70356231c07f80fd111501661f981a70356097a029c567007a15b404084c70356001c0d687c50ad60de41b68595008e41dc46e8053018a144c2668fbb0505014e2b3803d0ada020426384630356001c0d687c50b2a011c1bc907711ba43cc1bb822303da10fc1be83730ad60aac0298059062a160c1ca86b1001e1a6420785128103001c4dc81ab035a1f1401e837706e615ac1bc836d0102031423d847d06160b1c15782d9241a011c02c80d7062a23742c183930d624584879869880b317042e6856b085a0de41b9825306ee0b1c1b68ae315722bcc53b8aed0572016206cc37706e60de41b68ab915e629dc15c814c8103001c4dc837706e6020434b90f68103142c00389b906fa00f41bb837306da035c06c857b058e0abc37082d9010211d41c9843e8103034c1bc80070b06195c2b683770d1a26e40d581ad0f8a0dcc2b586b106ee0b1c1bc836d15722bcc53b82b9010103661bb8007137200f41b9836d0b2a18f206bc58d20c10356003856d0ad63d942518fea8187002403440a180961b62045c4250b8617fa040c3f30ada06a40d580d511561d444ea8a4480a70b84003404f95022a1c33e8a88809b10dc1fe404b800e00f42b68567035a06ac061804b0036004c7b28a2f0f8a132c00d8013145e06ac00381ad0f8a29ec1f9804d009e12cc544404f8036004c5179171007a0ddc1b682d9035a06a44888081108d01361f981ad034e06a40d580ff229202048fc404b8186022c00d804b009a001c02789b913e5013e0d58007035a1f141f9803d0ada159c26280a11eca03c2025c1a70356014c025804f1101022e06180d7000e006c009808b071e0362078ca7b095e29fa06cc4ab035e001c1f981ad03563d9423c8a2f0bee1f142578a7a811706b40d381a90116200c04188d8811706b40d3808b0102207206bc0c3000e00f42b68567035a06ac00d801301423d9451787c50995030e00e8007003629c44dc86aa814306b40d381a9103e020446f4007800e157404cc1a7035201ec7de40078aba0e0400380990236170c050858d2439028e2c6803d0ada159c1bb83790d16131c2dc86c1087e0872050c0d70aba026426682950142298c00f809702ca2a0405185a5004e)) (q (ReplayFast.packedGroup 6 0x522051c3a70146014a06cc31b009d028e0d381a9009e13b4186815c80bb069c0d4804f00e6056c02e84ed035a069c05184310176097406981ad03560cfc1e883f300a6012c36c873d009e01cc1d392a701f2076c56440a381a606b40d5833f01460f42063c1bb011214f2051c04b00a618c41f94099835216ac0df8089010e23da02ec04f00e60174276860d07e6014c0278073134e10c40b5804b0815017626a804e80a7031c04c8ae10956013c025800707e606b40d481ab0f8a0314002807900f6034c029843f08c610c402e80fb067e10641c780ef0386267202ec04f018a01ec03c80d3035a069c0d481ab00ba218c06c87ee80bb12ac0298463086210fc1e4804f018a01ec03c80d30356001c0d687c5009606a405187ed0fe61b3c0cf877d0dce017404683fb147d028e2b3804f00e601ec2318457086201e40698007001241940d581ad0f8a0ddc1bc80a3044606ac00381ad0f8a15ac07f8149255a10b2051c567009e01cc03d84570862165403c80d3001206ac00381ad0f8a15b40ce81a90ad607ac89691650c66028c07f887110ee219c439814902ae0d14233842d10d2174c8788311052621d207fc04b010e02140e188c48147034c0d481ab01462192029c04f018a01ec03c80d3000e12ac0049065000a06ac0d687c5007a0ddc1bc836d044243ac07f82d900a5046e7cd83a481fb16347a140f18ae20ecc1d040d9810a21ea050c587228d026602780990141031602781a703523ef2050c04f06ca013c0d381a907f2031406c8225000e06a40d5802f01de11fc0508ae681b3179402740c587e6013c00381ad034e06a40d58fbd061a17947e08009018a0b2408280d90f8a27ea06cc0d30096001c5838a5d147a1b3c0c792190efa049c4fe40c786ca013a057c5832225028e042888e8143012c3c140818da61de480740518b06109447a80050741013e2b6803d0ace013c2658051231608b4040814115ee15b401e8567009e132c02880810282462c03b83f3035a012c1bb81a706e60de41b680a313f20284809873d086202ec05b825d007e41cc56540a38ada00f42b3804f099601448c580f0812f00ac87440818ada00f42b3804f0996014400380af0146031c04b8081137203c204bc3f302fa173402584b3012e067c80987c9020e1c3421882cb082e13b40a781650626069c0d6881f0356221c02b84d307e604ac06ac7130e920be2063c3f3015e05f400381ad00a215b401e8567009e132c02581a71622025c06c89b913f2207c0438085133225547b28540814701442b6803d0ace013c265918b01aa15b401e8567009e132c028918b01e215b401e8567009e132c028918b00fa002400283f3015e05f400381ad0b9a012c1be8377034e0de41b681ab0966028c809810713e20f24164896300d2175c141827d1e9641844c781ec815f01442b6803d0ace013c2658a6b231620f202cc43507f90146027804b07e606b40d38051156a2a9455384b320261b640cf8431086a10cc39e8ef514a22ac40a0811b04f602ea028c03d000e02bc4dc837706da01440a080d900b2031a06cc04b14d62a240b2809680b301440a0804b000e02bc4dc83f301fa067c77a83770ada0164345847f096603648b8834113d503660288007015e26e41bb8373058e1b82028c04f007a001c05789b900960fcc07e86d50e12067c77a83770ada0164345847f0ace132c0d681a706e6034c0a68147030a268c0bf83c9086202ec13d847d09da014416382b105ee0362028c04f254e0014003856b0b0e14dc0e5835b00a210b20a3c147165905fe77a865907e612cc58d87a914d1053657980fd01a6013c01e8007015e26e402583f30daa1c240cf8ef50da61c8436c873d00b211fc0d681ab028e12cc0c289a302360f2442f86a9059a3c1c3d488351169051e025800715121d1478d8ac7056a413208dc3f3000e06b40d3837906da06ac0c289a3079210c405d825d04fe41cc2e38669087600ac01a806881fb013c587804f232902be02c847f009e012c1f980af16222c245528b0709621fa2057c3f313f2012c0cf8ef50c2202bc3d48a6102822b9a057c04b0fd207fa02cc56d007a159c02784cb00b211dc05780d5a4422c8a057c56d007a159c02784cb00b211dc05780d50ad6001c2c1842d0afe25841f989f90096001c0d681a70f92404c1e48431086a0e7c91f8005000602dc40340d5809e03f2057c56d007a159c02784cb00b211dc05780d501fb2c44078c65d161103561f9804b13f2067c77a80d515ee0fcc00381ad034e0eb44d183c908623e4c0028003016d03561f989f90346012c027819f1dea15b401e85670996001c1be8377035a069c1b686831e96164c80987a905b225c48fb8b1c815f016442940a380960fcc4fc87c88103013c0258aa50a32025c52e40598ada00f42b3804f099615ac23c851280a703f40c5404f800e0df42b580530b0e03542bd8059018a013c7ba84091ee210b2027c00700a600c402c80c506ee0db401e858701aa0acc16c808109da0df42bd8f65035606b43e2837908fe166c21f846307920e3c218840d1ef64ae47b8926d0562034c15a81cb03e2028c5408a851506190c02740a387e6028c38287070dce1de48c08401147d013e2b683770d1a013c5418a7d083e2892040c007007a41dc2cd88a880b3001c1be80530b0e) (q (ReplayFast.packedGroup 6 0x1042346c68d21951b6e0fc84c2878f000c00285450a9202fa111c41104460f1a1d4c3a9055d07be94081ef23360e62341c321008e16543c892810d051b462bf834485870b0c82746cd8842090c3af838c8d970dd483185770ae60bcc15385b88d9301dc0df46c7897e011435fc04b08f11aae23e847b0d5312ec34bc495028d1a3e01785870d1b0b140c7c18f055d1a0e8cd81408ce31b1434c44f789ee051a324c4f11315191632d8b9e8c7b0f341af86fc8c630f1494b83c28c571c3c0814621825a49aa308c4d908f107fe0178f8b025a07fc1bb91eb1f25112e22581468c1f16bc16284e905620abc33a8347031e0c947d485710b0a17ac47081c71f3e07aa306cb850cb22e0a274c2c5136109e613c903f06a607ba0d3c1a7037a13a400745ff8cb22d4a2fdc215039517e61c184148bef007c00d8013169517ae16c8201028108861b582d3044117962f28ba7002a32b22f2c02300322d3a2f1ce2d0cb638922efc6591af5175e71985d18cb638ea2d7c2cf2531159e10885668b5701dc8a645a5801200147c9839f0ae2101c1e1459d88fa166e23c83c70a8a148c8ef81468adf0f3c84244e789ce138c2b483a30851123e3538787091d1396272868a8adb15fc360906d127a117c26b852b0a96051a0e9c58103a63de22b5c37f2485063e1a381cf039a0b940c745678b1e43f401c837d07d600ac0359021015702ac877455d883a286a2a0c26b03cd14f694784e30ea63eba29dc659175109f61b3837104f91466011917886bb0c2c158835d0565144e24986fa830b1644221818487fb10dc20e83fc86bb0b8c1ae9129239205fa0ebc2ab2135017e02f81d68a1b1dfc036922b1fd513d62ca912c89d315e42ba8237046a073c8d98299073113862128d1689ab14cc07744d389a60f345b744d396d635b2266c03720bd131601b8027025a1272261cfcb036d128603e81be893b0fb4036438b8842090c3cb435f8956431c1c5411182220582074c07921be143c1af830f01d2057a245c045078511de20d8f3688cf10841218fcc88c707e44e54423897e108a22ec4fb212103e607c847c8877126486f442d9a5212fc74f417382e603ba04ec7d101dd017e04e805e884711f402280f883ff04b401b857103fe26c2113c47d044e11ea20bc2b1246a05fa207c0791f820894359440da2961b52205c2a705ca0502204c45d0f69101618286a106a60aca201c03b127a0f7c85343f98a8a115a198c5ff0662180a1f9c49508f50f9e26c814687a30d1c0c743bd8e5e3bd43d443b987ce1b1a0ccc54903310ed6295814685eb13a417a868a876736641218e36875307bc940919b05660e66190834902810e5632185de849b00c4023859503d644b43bf90eb069e09320ffd19b05ae0b0c0ff8116829b23d42c185e7029a242a179c5730aee0bca1bdc58b0afa40da1bcccf919fe12b467e43778a9e49ac2644373804a00847178499194d0db625d8146832b06540cc4365951a38942438c9686c32414716435b995e243c664413585da04d21a2c02f0932001a1a1c50f1f8203ac441434188c60cfe2a28146867700347b6431da0e605f47ac431b8a8a148c18bc491028d0c4e00d81650a19012e08c811f09c6012a188c5490a9e11f217cc12d02310b86104820d02810b2e1c9822b07890ade2a684ca8537152c117429587063dda149c3e5007601aa148c4d709850a2e32e8c2684e7369432e8d9c84cb17343474007800e11e212fcf3503ad096e27e814684a70acc157879106420502127c1fb0491001e0039186849b001c78c423d800e0a6a11cc00704e508be0039198845b001c24e422b800e49c2114c0072389089e00386fe844b001c3d04223800e469a10bc007251907fe003929483db001c80441d3800e3c720e1c007142906fe00386cc8377001c38a41b3800e09920d6c007248906ae00382168353001c12741a7800e16ba0d2c00723d9068e003915c833b001c8bf418f800e45ea0c5c00709e906260038422830b001c8e1417f800e1ce20b5c0070c89056e003909e82af001c845414d800e3e320a4c0070e95051e003856e8283001c1bd412b80762de207fd099056103ee6d186591b4903e60038571078e151423c878d0d9103c60038413082e0e3c8d383be81b3001c83780fd0012469c20b40c5800e1104221856f0a5a0312069c4250b06002400188f5076a0e82063c007084a160c7da839d000a000c1ee83db0c261c542f3856f0a4e03162ff860701470a8c32a4099803e4a4a043c03121d61dfc2c0835b1f2617d42dd84e105de1a2a02ec24d054e43aa027c11900970b9c09e403d800e00ac1ef84bf07820f142b880f11f263bc485c8491233d001e02780c500f201ec571804f018a01e40398a5700961b3c3be80070ad600f403d842d0b0610641be83fd086e10d4577851b15c1014e3788604807b013c1b2805d105a028c02e804f000e00f42b68567035a069c0d4837306f2026403d833b01b213142768053018e095c12888f50862034c07d899911be021c40f40d3800e0d6c1e481ad0356034c07d80f9100103ee4fc83f281f306a40d5886f010e2302069c04b07e603ec367876d0751031e029804b07e60cfc07c809b0c62031a04cc03d0ada159c0698453067e026404d84cb01f30fcc19f80f901f606b40d4881081f306b40d581bb0686) (ReplayFast.packedGroup 6 0x6ea28dc44311f6172407a8177249a14cc20843e187c2051a0c6c57d0702146a06cc44307ba15fc06c818d20dd095e7cf8257054618e206cc5c908860362407c34f068e0dac1b391d704611786100820302811486167885c86ab106c2f041ab8be23daa0d0c1a10a4225d2046cf9325360e82044c2e523ca0a641a78355043e0a1403a81aa810b0214407808912590216042808d10ad21c62b9909890df15cc18282b305620d4c84c486d8cb21974742486b9a32196468d434b86220d2a433c2fb10cd21a6151863690cf0ca41194853820e423c0a747dd8bd6071a2bac03910660b3c41e85710aea43fc102802910a6219c16282c1047a1f72433d0551ff20ac2307c02d0c1d0d06023834090cb02b448b43d187a216f2124c1fd0491218e15882b319220b8c1b382c688d7143c23548618d5e476a3b5c7ef075b40ec82b40ed8ed61d8407683ac90bf07f41e9918f20ad197e32f85a290b301f411348558ae6150434c41518956462a076c4ab218e40c2054c12d006e030c03682a50152087c1b482eb02a203b22bac57500524082429d0ff040a02aa31ec76d0c7902ae00480050156019a428c2b30d3e1a742e391dc908f0d9c1b882ff10461a742e386c48a834a1c196904e81cf00141868883140e1444073815e841308242a0419d833a0c0450e446b8ae60c34423807308d5213e02090be81d711ec15982b102be03ac927484786860c34287869f2096057a41fc07b037d155e25584ed130d144e32d81d4898b144c2624153801200142ba82c501e60ac40a980ec88d711ec23e82b3056245f4075925887f71b3c3be8401211e404a0eaca27108e253c473841d07f611ac004896d11ce009401d8047107e25cc36c873303a911ae423894f11ce107423583fb87f62352235c8e7108e253c20e896d11ce211c4a780250ae242821fdc847129e155c510896d11ce009421a91f321261b3c333877d125211ac1fd4667a3e6432484945578cce25cc2ab8a268ccf211c4a7896d11ce00942ba884f107e10745138efb004e1b3c849895d0efa11fc24289290cce11ea0eac96d03ee239c0128573201a06dc11d82b5046a097415782c90dae0752427c96d11ce07dc425c025108300040cf872d1dde21040db484786ba289a421c1f11225210688b81d8907f2f2c2be8bce907b010c16b88328fab15cc03c87d5046d07be01f81ee9077009441cc6d30d9e1de441ac76321a120ce2b883a8843b0b9410e48318842090c0298a0a90270dac409482f85c243f23a5c74b055d20b62b9830b105708cc0a482b0851f12642c44253808e4a041478252905310e44d14827a09e0abc1678140904b10cc4d1482385661a7c158832d05c60502168c2d1055d20862138146903f0f6c25a83c4903b196c6eb462b82fa048c31590829037197475b4447888e051a40ccb750cb22dda40bc65b1cc5204e152855290231964653480b8cb63a4a404c01b0da912c608384b11c5d201e4c18d96900b11a43f14803903239aa400d13f0fdd1ff632d865d1d251fee12183868b67420c38480de89e7196c716431fa1f616ca02ac4f3063e20ec02a88a0813b027407a47f9884242123cac3d303f61e5419e47f7802e07dc261421d8532077410e43418a46477c1a047f5840e44b20c7c18f05611fce023859500560a6e88483df05360f0a3f8c41d18ad1fbe0fe8017036d1436015850c859715c416540b18a1e02c2366c01d0d9909e62c982788bd70b942f5456f803215ba1c5c01f07151fb60208fec84430da411047e98b9a4a8a3e0c01f23750c0e18191e8842f161c10b474b85d61d2a2a0c03f0a811ede0148a2285f300dc17c40c78b86031a045c583011500f601d803c80bb00c402e47b58b8e41223d0c03f20891e760148af08a4b0bec9204307807e0c1a1e8c2e507a10e36227838c867f149419f43b589be0ed21acc55506b11d1600d87448f2f00644094791855e039408b478b880a3eb23c4d0e90702003c87680688f0f090c80644a78b22129a31fc54b0a9a18fa066c0cd00d11e0e59f865916810696630865918c503360a384dd019a032c15281a48f031abc931477f855219523afc43521b90de61bc875f1c0212bc708475f896212cc6fd475782ae11f23a8c509028d0d5e4e0882b00ae226a1a4c35706921a6a269c4d316d10d362a6834c8a8f1a7c2a3869a8e9b0d240bf474b853e3e3a3a4c56908511d062928543028d1cfe3ce87fd0fde027c3fa47399a3e34a421a8bf2891f147424745058d5614140a34417817a089611286e0846f01e41849039082e08da04ec09d08f11cbe1e7835f8d9e1f243b1835e863b098c18e472b8b9a142c2084727884a160c48584df07491c862c184250c261c82392c077008206ea390c22d1f391c56037853985da48aa1c6c041216d0d5614c834f03ba09fa0cdc0150a71058e023859503d5021e10c83eb010d030e09680c2816f02dc40480b881630e0c03c80e9061e44f400781610162066a04ac6ed0eb602541c681632471066e1aa819a8e271c4c6378d19090a34c2389c71318da123468b4713890e120c63440c3800a030a383c35102811c1630d86ba8dff07dc0fc8b988dfb07dc5c846fb9b3a368c2418d9686c30d941b08e5081cf0cac07346578552195c2c586528def010c16b83a88de33c547e986fc8dcb3c341fd46e38b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7c1ef80f2873b00bc1d8822d073d03ce017839d093212ec25f839f07620edc35581470a5203ca2f2cc1b04c6378227ecde304c630721f3d1d9088a13f42bb83e68b63137c30844a38ac2158c25145a1892a034c0a3840d08f9146e49e857122110f6e3548756873b12441ed839d073e000c3c644d989b211e428d847c89fb13f48ec404f809e047a2a1c659188d14fe5e081231989129e25383f91de10c5e29583168a670a9403180ce8a633e440cb451b8922034a27ec5771f7d13de01b806c89c3135c34b44d9896a1aa4069847a87cf01041f383c289ab349c5df81231985131e01583df073e42e41d14327864e0d3484444c19dba3b843218ed8893f026c1a640b7816e033c86c836b2175110e2c6829482731d4c7d781388827033c939915706ea41e2206c5430a9610421f9c3f3028d0f8624a84f908f50efe2d88391828e055c25e847c86831ef405e825b865a075a0f6d0d71e163bb20c6c77d106906262ca8479068211f209dc58d07c20f12085c1f7106103d600d801d00262d12079c0f5027603ba078c9ad200e042a06cc0190eba46ba069c50109ed026e22185c90e4a23ec07980d90012011c022803b037e3dcc20984ed0312034c04d80f1031a33245e1801503d906362128cad1aca0c4c61540f189c234b204dc0d30886172406c8009082610640df804501e6026c63689931a61026e069844301b200247b984ed037e00ec07988fb0e4a026c59b8b6d06262d3a04dc0d9007603cc00f80d30312164422180091ee613f42838045037e172420981470cfe106427688fb0e4a1dbc078804703da0634065809b188a331a04dc1230982026c2988c528137026c24683131af507b66bc8c4d1dba3324705817d059a048c20641bb8cba317a069c25b01a6036422180090b92104c20c84d881372214461809b0ffd034e12d80d3088623ec07980d9001216447b984fd0a0e172420981470cfe13b4078803b0e4a06ec21280cb100a0c4c5b48c751ecd06ee0c489850886172406c800908263dcc27e8507028e096c069859109da1c94078803b037648bc1c883bf0956197426a40d381e6036402288cb088623ec06c8009008a06242e484130076034c6718b57031a10946708cd703d9034e22180d9001201140c48f7309fa141c2e48413028e106407881bb09b207b4069922f0b0e34ec6778487890e1d120f6c045116d06262c8844301b200247b98507008a06fc2e48413083200ec02380f304b6127c25583bf079207b40c484c70cba179428d90851a2d14c662582cd14c9146e8428ba71be23a04091851a898f131c2f290851d0d131e26385310d862eaa298c015024642147458df70a3707ec7dc44c796ca34dc66b8d1a893f110c06c80091ee601140df825b09da23ec392803b093e131c82d84d591f613545bb83131681136600f92b289ab135426c848718c9135631584d509b311cc828878489ab121c6c344c7978e35f4629862b1a65127e22185c901b200242098419037e0114079849f098e0e1400f87132125131e24f844301b200247b984fd0a0e01140df85c90826051c20c80f1007606ec392865d17da345c5af922f0b0e26bc67644c1808e264c707449f8cba096c06c8009037e00ec22188fb0e4a19645e28d7b0c56314212dc0d9001206fc079825a8813007463d439999661964658425b999a19741cc4185859a041a06cc44311f603cc0c2825b01b2063442b91530fd2160420483610cba095a245c147085e150c208425b888616441e18fbb09b217243f4848b0722160c8e384110d6e096a245c4430b220f0c7dd84d901e6122c8a98f630e55122e0c28427881219746674409871e394a1ccc65b19bd0e3e32d8e6686b70d6c1c78e83090e3a321c7c485119d095e7128e4d1b3a35644998c9c81e7110c2c885c901e6104c20880090a0e13f41e183e71f7506b600e801316f505be32c8c50821b196c32e8e66821707ec2d040f38b22110c079816f021604ec47d81bb021a00240788f7309fa05ca09dc2ed02750436085816f01e6110c47d81bb1f760e3c3e884d502e5042e0b7841901e6110c0dd85910b921c94022848b1f66130425c8717030a06b41c78189084e14cc298869901de0bb42c8848b1f66043408584b907ea095c34f42898bf6050212bc6b90b32164424580cb07923e5c15a860b074e0c843418257028215ac144864f058a0e6471290170ec61cd46f18b971b3a0ed60fb89ca87330e641da86fb1f9a007450c8c170c0a2e421dac6fb048607542418e288733144c1cc824316f2365c00c891e8733254c41b89e313c214fc04d840882df03cc22188fb037616442e4803b07863eec0d684d907be0e3c8a9816f028e14cc077812d098d05be2c885610f6a18fc2a68173085e19342f8869d05da0e62079c1bb0886164424f836f076a03cc07a867f064a0ccc0b7851b0e2e3d8401d81ad0d3a1adc0a347179f6613040a3451b8b22110c33f85c90822141c0a343b5888616442e480f11f76088c1c7c59107860e3c1da40f18b22110c87085c901e1127e0dd84430b22172428d90e1093e03c600481bf01e21c5a24fc5910376146c22185c90786127c1c78222893f16440dd851b088643847dd85c9076a1cac2088523093d0ed62c883c321c20ed429584bb093d215e22185910b9203640c682230a5610ba0ddc0050006) (ReplayFast.packedGroup 6 0x127e8a9918b0a16173425d849e8e83223c44c889304ca1d041ae8c1c8e83098c44e91230e821cf244ec35d1c95226630588991137462c25d850b22a61734115878a913312843648c191c6a225600e8cd2893f0c9c296869f093e1a62447c88f013622541ae8e4e912b099404d859b231612842558c231cca343400e8184911f223c448489386ba38ca448cea90cb23a9a447c4a1111738f43a9c6591c750e5e1cb84950739136e219901308e23d021ded0711db6030e1de83070c2213dc30288750e9a030c26d8593111a352a26dc611060e0ef427b860510ea1d3406184da8be30cb416344db817a1b84171830b0aee15c484d832d09b63e040f281410466091c3c444db8ea6352a061c0250186164c445830b09b617c45fa40c38186165c2bb830b017a1b847c081e5056a1b1411986a1047613b47808733106f1dec8d140c38b2a030a3a6c30709ee21d430280bd111e22343a68025106d223e37082b5017a0b2430281f90aee15c44478753106e130a447c2b5059207e401284c290eb0ef443a488d8ae20d142bb86e10f7a219c196862f23b5222e2c985911a99221e01083fa910b19e41d748759b0219646bf43bd877a21d23fbc4ad05190ef627b83070b1a162c2c785770ae218441de8d4d0ea6353c3fb8d52877b0c1c27b858b0aee15c41de87530b1a35cc308858b1b0a35ac440c43310ca11fc3e043bd860e13dc2c585770ae20ef43a9c34510f50ef630883070b16163427b86050ea615dc3fb83bd1acd1fde32c843310ca11fc3e08d68877b0c2c20b80bd0dc201d416482b523c22fec3fb834116e60ef425584b305f233921dec43512ce0ef412e875d1e0121ee1a086e090f30084419486588f2219423d4877896647ca1f9c68b212e0bbc157430789ee0fcc18385df0e3221d68388eda90e7126423c8f4510cb12ac2768f1090bb008480a43ad89560eb481247539ae619646b8429b808e0ea440f837d00560a6c1ef800f0ea64584034886500d9215e63c865918ed13de27b8d608d971b2c9364837803a350a41ac03f04d641f2183d071060d20ce21983fa8fdf423c7a047a3807e2452183cedb07e60c1c3d187191ac11e8e3da8d608cbf07f439987a30cbe1fba418c1890fd31ffc34ec4f921210c1e18387e90d3a13da402c4b30de11ffe25d84b5028d1fa61f984f70f6b170420b830b0dc202f47c0800923361ed40f5814904651ed613389bf0df71abc0a043079db61bec30283f30c220a543da8d6b1b0635cc012841b1ac20c1c3338bfc8f6b0a541f984f70e3345cc2a08417017a3e043c480090e311bee30283f30c223b6c14a87b50df635aa3dac295008e1ed43e8d1730a82105c05e8f810f121c664df882d0e311ed63da8729052a011c2a08f8107520b3c6ae907f02ae211c0a047b58c160a5427b87898b9e150437081d701791e161e683ab20661da423f877920ce11ea3a0c01d0db11cc612191408d1f10cc39840ff861603fa046c3eb01191a36367894a8a9f0b2405e45498e2e02f21f9c54901871a3c6a940a9818602a214dc0f30536442401d878d09761d041f940a98c423e2c2a780a88bbf0df42c19110815f0df405745498c0a15243468d810bbe358214dc02b00760a6a346c5490c0a19646bf8d5f0bbf02f400e874c8a9315242ef87850d1a35f23c2c57f22e635822efc5490cba177c2bf917309ed0e8e1f483a28edf106c02c475d847608ca341c23b1e0115262a486831ad51d36164875c8ab70ad436d45498a92156c164874d1a92354c6c080251ac21d7634286da8e9b156c2a486050d1e0b2401286591afe1b5c8864735882e002418591730b9e166c3c68c910e4b055c2024549a0e2152238bcf290449152630885491a9235ac6be82950df735846c38d830836009418586e10a8249e415a84ed1e1219841c545498d061a3c2ef855b0e2e181437d84f7004a0b24308854106160894370871324f2001403a82b509da1524372c18d0e6a090c7804549804a18446b78bf9086a10743fb84c30dca2dc40f884ab0a911c5e1bf8f770cb235ec0b5871309ed070e02081c307890ed615a83b48e2745cc185886f1921156e2ad80bd1ac11bee14a85de8d870ad4782469d8b1245ca347c6591aa11a3632d8d8682d310740b446838cb235a22adc0bd09ef19646af42dd86f64a2c16e44cd8d1e432a046c02b099a13dc099808c84bf10e4131825e8a2f00a410c845f0a2e0a4c05691888187030c26682a505ca087a2a4c47d0a92156a33fc02d0d19152623c847d0a4616c40a387430a920be22adc037070613340368fa70e85156610280390ab61d340f341e983d21d342ac466f88fe3f5a15bc3830c4a17e432782b710a9193e25b83908c8701d420b463fa1660502315c3390eba26b20e1c1c30785166e25f80450b363bc2308cd750cb235da1f4c3e9028d168e3b686dd0eca1e4c0fd90270cde168a302cd490cb2351a104c20905c200ac810814123420bb405544e389c6137c034420b8282082c16c45f1879a1d7a0a2c1450be23b1421a8eac8be310e421b8e96838712d40e14535832a046228dc8330af5111e1259142888336746738ef11b3104de93b8136880712fc77885490d2e11e21cfc5c313890cce1998534830f00ac1ef803b0a36061c7f08788873b17242238410830f100c28d8441073903ce0178499030e)) (q (ReplayFast.packedGroup 6 0x144447d80770702039c18680b31f611546366810f80f6144447d85cd021e154244fc2cd1fcd1546186889f0aa21a8244fcfc1061a410c0b046cd8d9a227a087c07b0a220e040738fc1061a003c0878160913f196c1ae8d5e913b059424280dc8e43007c60046fb80661b342f3c5e71b911b360198f868c5b006c63e45e78cb2372a2adcc0b0cb23022295cda118fa3f9c88b8f1a897321b47434487860a0aca0d8cbab03ee447c749403386ba00ca04ac3c920b900ce04a80330d923baa019c0950066007436c873300ee06c404b86ff1416121c39082571ca9121e00e86d90e6606c404b86ff090e447c12b8e58890f00740d88257193d06c603b801d0cba1b4c37786d90e7a1ccc0d88ba103ee1e1c0ec8e6105921c842f38ca709da0acc17b8f3a8363007403b838100563f7c1f5862d1216106465384b91cc100ce04a803303621b2471284870d922e5c00e819f0dce07dc1e7914122b615ba243c38100ee18b43648c9d06c21d1472841b1812a06c437d84f28363007436787630a5606c42438e2c8363059400e86d50e121b4c377884b090a07c48188f1b01ba0f240d8808f8242023c060806e8a5701dc1c0865b0c5a329204ac35d0129089e00e8256814f142c7a24095812a029c019852b044d0cf6164855a844f007436c8733044e160c12b8e551c9639642858f45123a327a113c01d0db21cf4399801d044e001401581bf172e1bfc7258e5307a60cf2113c3a7232207442cb801d044e22743668e4b1c9a07e4505489d8c12242c72583c903f20cf2295c01d0db21cf432e8227803a396c0fc8227221902560538095003a095c7134227a22e3c120a8c52b084a0ada053c095014e0544113421b8b9a142c304821a913330cc32c8c34844f305c60e857f068a454c5ea8c2508fe1d120a8c227014e025401985cd07022264334801d0db21ccc0a88e4f173a18243c38e5c82a310e4132901302a22e5a44ccb91104207dc83586250e66282c71442b78a16462c44a84e0844f029c04a8033003a173415b8fdf20da19a4212852b044e393c285831708fa22562a69230844f1b3c3b68226856f0e9c712850b08fa11ec25584d7202610c421c872b1c5642e415b40a7814e1914442c0170f4b07dc36c873d0f03076416482af05170ad445d40a7812a00cc145801d0b9a029c33484f2814f1974053409586ba02540198781004a0ebc36786d9033e1db439e86e7183a2e5c02fc02503ee23441e7805e8f03025437dc84b03ee191233dcfe7173919c62598184812b0d7404a4615804a0eba04ac095021a1852320c4ab08fe4a4a30ac02500660ebc0128e531c9607e41e6833d8d9e067c3d2833c812b04340128033012a30741d7c50b08f611fc23e84ab2026424c21884190e55086e2a084050ce102562cc810d004a0e0410d91911eee0ebc04a8615123e398230ac5990cb20eba04ac025000211fc2469153193a393401387fb0486108404a43af9ca20bd40ea43ab88fe3d4210dc02500661b3c3b6810d0b16086c1d58227844e029a1d5ce4f1cba0bd628590a51ea1089e21c88851fcd086e2c5810d004a00cc10d8e5305ea393a10dc58b004a1b3c3b185cd0a16089c23d8405000a002423f86c50f021a643cc821b0df50bd60cf86f50db21cf436787b30eda442c21c8fe704c607c41d783ab014a19ec1e480c10c2a01bc32082f50b75029e0cf86f50d9e1db473288ff08723f9c13180a7075d224e7f38e568f030094849903108320f243c0806a812b0ad404a417b912601aa053c0a7059212ac0bd91e31a21224e8c485ba80670d740194293804e0a4a25cc2431df904ce01d84b9026614d2420ce2f030a34021a6c699069a1a7a410cb911c56099460b481b804e01aa019c10d00651e062b891890c061e0493243bb83f2212a1d9c65919790536015814c872b38d412bc1f9108104c62c5865d1d69047632d881a8067095c1d983bb0b221634019807700fa392c7278895183900ce2c885cd003a0d74449803323b2226472740339c9e04fc44c889d0b9a45bc2d58507088a010420c81f91ca62e5c1ca8e4d084a20840198e25016e04c41ea84b9023a394416489a0913b106488380971c4a0d84849489999a63072449c58d1c95223e6268395803a090c1ca4741804a334a316c0351fed0eee44883b38a16095c2e6847d08f6135c1d98591077612ec208878b104215021d9c3b304ad0fb66148bd9126630f21d9c3b30a1611f423d84d708fe12ac2e6822710b21b242b881d11c72306471d85f90c5a1b3400e8e3d1c6a12a471081850492340c1f68b928d9b18b4285847d08f6135c34b86090d6e48c2316c50b08f6173485c852d0e5618b434c43ed800a0fb405443b38a1611f423d84ab0b9a101436488590c160ecc36286990a5a306400e8e3d030a193c68146098a1611f423d84d70b9a109427ec40d0d2d0ece2e6850b03a2182c23e847b09ae101477883bb09763244208878b05fe208494342578b9a0e0412b857a86cb12343a24257911e1d041d98257112509960fb906b20e9095e132813f06ba15f42bf85990c16074427e8e2512d20a0460e8e5104aa108412189d10c12095c883810b172d095e1b282568c13002420383c308be0f243048b96876717343a08599111e182c14a919120c2454c250847f093e0ecc71d8e211ba6108436686631f9d) (ReplayFast.packedGroup 6 0x4fc338814b0b16192c312837b1fde002c0f8825d03b2189c68382c9239a047a0a5ce4f04c6280c7f340b3847e00cc02986d90e7a02cc098c5cf061602f415880e785920ad40ed825d030502ce367877d1f5610d48204093882a38e2029c033016604c404980531872310c626841f0e622cdc01d83df0ada312c0fc888f1416313c39990b70ef610c43dd4053812604c40598033029605bc073837d027e090c0b3841f00a61a9403f8b9700763caa0b3ceb902ce3f22073ced301ce39320b7c37d0afe15b42c68f7b1c9a38fc20f8053172d052e751824302963a847e4854f1c65052e0198e9506fa15fc20a8ea5086e1eec7198777017a3bbc1648af4812704c4059803302de0894149814b0376090c20f871b0eea1bb43968093036a03040f8878f0fb10a4e2c6857f00661524610899f1835089661b899f187905be09880b3006605bc14982250db21ccc199899f067a4ae412b8512867b39740738ee286670ccc1218a0b0e3e07e43428e4086673b0c0fc91050a9e390a149c58d0ada15fc367877d257215241498e5d133e3912149c12504ca2e520b7c131016600cc0b78395061602f415882c9056a1fec36d8eaa844b1b3c3be8125044905be367877d06fa15fc03d8415024a267c758415182de314a098c131112204540a886591ca6039c76c4131826208fe32e865b18c904c60598033026200cc367877d0526049436c873d0b06045495c865b1dce08fc73142938b061b6439e81152572089476281f903b2153c722422599a63f9c16480bd1c8104c61be8583044a04c436c873d0b820e5418580bd05620b2415a81db070e09743ae423f91c602f2098c6cf0efa04942e0813120c1089603d8e9703f23c143428e3080f7105474d8fe7059201ea059c0330166089411f8e6b1cee30ac741841f00a62e9c12186d900021ccc3768a0b1dfe024c0f881f9195a03041498e80847f08fc4cf8984847f39ec121871f0d0a388a112c0b3044a39ac08a8e8101ce3892112c0b30fc602cc019823f04490c663128e2a847f045432d823e857708e411942698cb238ba11fce8901ce38b2112c6cf0efa39a40928e211ce20c2c05e82b10592089415a800d0db61894736417b85920ad426141519dae3944073c30b017a0cf415840b381ce02cc0198151047e09a40bd41a18632123a0bdc13f02f631341219141166e441c03f830b0c460ac20bdc2c3083a04fc36c86cf210a1ccc1e482bb0b9e0c2c05e822503420ac417180050012163415a8f13078a22ec7829063178607c40bd42bb80fe39348838787172d09a620e86b4847f107409f86b50b82107401982c3022a068462581f9188a2cdc883807f06161b0c15841a18db21b3c399877d07fa06840fc8463222e44120d0ced51c960c2c05e82b105c60ad411c81838eba1c7a0a8c0e7016600cc0a881a11d76060c08a8eb88343000437686d90e66090c3c384210ff2282c0498bb9079207c4060803b1035060e0fc910502cf153c71f411586fe04520a8c0330776039c05981671ea2196c0a841678776000437686d90e660344240848302a2090c3c384210ff22494505871f0126059c0fa846505760f5c3b8874682a33b2c2e985c1129e15ac763414b806627b2073c0b301ce052c367877d23461074849908509a21b3c3be80010dda1b643d584ed09de05443dd824306aa24942ee845b0e3e0c6433581a082a30dfc0a8870b0cda0ff41ad85c106c2101476f830b0252208a0a8cbdd19920ff46658625198e07e464e854f2209052e0198cbf06ca3afa073c14b0d9e1df48d1803300021c0c4fb80e682970004381846f09e200cc073c65b19863c6c15a82b10616391a059c0e7016504a62e0830b048e09a411940e780661b3c3be80e70252468c74a41298d9e1df48d188d281cf00cc367877d027e13b40738c391d2a10741fe90931d4a11fc71985c7080a074418580bd05621a7c1718225056a0ccc16c800511763e845d740e789e2234a059c0330166039c0a884f1090a1d1474e40e7996a13c465b40d58daa1c8c000870309da0c4c0b28f3b02960bdc0c182b1056a22ec38f8f051e36036c11f81f50912035409440b38166054432d80e7062630fa0a8ce950e163a9a073c6d51e4200043ad8703090a408c818847308c2133c42581f503f207dc1eb87730e3a04a444e40b391ae32da03dc0bd1c6100ce05986c901ce00cc05981bf00f61812087cdad0cb236ba073c0330166142c2e683af01ce043c053815110b218b20a8c0b300660ebc073810f014e142c0df807d08f62ffc63e847f092212540a88809073a1c24295410f8a16173408788591b2d043e28584a108fa11ec6cf84ab08fe0262073c0330166043c07384d90942246a073c0b30a1600cc07384a108fa2ffc220849f895606146d243af806602cc28585cd0702043c23e847b09ae0ebc0a884fc875f02cc01984a112360ebc6cb43818136110c24f410f86ba3662059c10f0066039c37d80b31a89043e01980e70df6043c6a24033870202cc1c086c90066039c2a84381821e0e02029c24300a61e1a1c0c615006600741c080e70aa2142c1ae847d08f635542558151203e1caa30ac10f0c291b3604d889a8c2b0e0401980e70c2a15421c0c03301ce15441ae83811aae182c44d455186ba3562288c0b3021d0e066ab809b1ab9039e2a886cd0167))) (q (q (ReplayFast.packedGroup 6 0x305a068c05f01a20a2a073c0bd0dc20b8c20b8009000a0c2c8f080e719224a3c1b583408517095c12fcc5b0cb23162099cbf30cb22fc2068c0d100be014c1c181d10266173c37080bd05c60b1c1b3837110ce0cb48ed82850c66189422f879f07d906de62f865918b905ee61f8659188104ce60c803b088616343eb8c2081a3017c0198c370066017c029803b027e07448f08c1b01ce105c370830b017a00141718c9101a24a3c1b5884282173bc425f84f90a0611e409984a880bf007402f41038b060d12068c6e102f602f203dc045084612fc1a28479023211fc92986e11c460ce4720405f80f6014c019805f033e3bbc06881f70f01034623180931729017e029805f00f600cc08180d1027e478412b828b072a0f5c45d82b5055e097c15841038066014c03d805f01a2040c08581d104ae2ec42c887351731034636881b701a20a2c1d7844302d60a2c45d82b5055e0ac416482f710a6340441c8d0a85170a2c37041b78da203440e881b7088616340b5871303ab2e4441c8b9a836f0e0c1d78ba3017a20e41648bb31fce18945da40d181a206dc0b588bb056a0abc15886e105920bdc4298d04836f1b643998e311cd20ed437040d183a22eb4221858d02d61c4c5ca405f81a2014c231807b00be014c0db813f23c2095c0fb819f1dde075436388bb056a0abc15886e104bf0b2417b88531a1107560ec854f1c6906de02f807b00a604fc8f0825717621b1c5b081d1179a0b3442982f710c5042e12b8bc882073f9c50b82c9017a1bfa068c03300f6017c36c873301a207dc0db82b504ae1b8472040d184ae2eea02fc0d100a6118c02f40fd8956414a06ad10b04be1cf4255877b0ce611f202fc0d100f6014c2cc80330d9e067c36c876d0dce3bbc39980d50b8e17e42c5906101fa017c0818bc081fb2e9465580fd12fd040e02f8659177d035601980d5063a391206ac03304ca0c745ca40d180f6014c01980d50206034408581b182b6061624883da82171b6439980530886166403d810b030a17e40ea8839036232ca0eac1d519b203f45e84185888606143c48820830b110c41c8ee904ca2f42085c19f1dde1634029844300f6074408585f9030a1c4c68086fd1e0d06162cc88390309042e2c6844303a21c4c08541858cb20752085c185021620e46804185833e3bbc1668f0703ee19ea085cb6304ca34e2068c0d100a5040e029816b01a303442bf85f900f60c7471c8265172503f60fb911e81a300cc029807b01aa0ebc019805300f60354068839c81ab11bc221858d02d603540858d2902fa1b54387810308f211f42ce8009030a0c6c07e4185882e388a085c10b030a067c2558eef0b3a3c1c00481f7082e2e5206ac16b08860354239817d0daa1c3c1898103895614fc081431388f211f423f84ed123e0c4c660447382d631ac5ae88bb0572349a085c1d10e26341206ac10b030a0b34255910508fa07dc06a8b4c821734940858b5c88df32d45d681f720d61ccc88f8e9c88cb0c64714433b993215b464b42f980760cea03dc01d012601ea098d1fb046502a624c8f450aae11e2013c38303a20be40138131097a0fa2013c027074e0e0c0e882f92056188426284ab01520b2444b407b803a01ea19ec383067901ee029807b08c2118e21a83fa88c300cc22dc3331c9101ee00e807a877f3a3c32c8e90870f1a5447243619cea1964739433b86761e3401d836106750d0610f891281cf1b842e78423070e4ae41a0407b80f6024e37080bd0616173c0cf8eef01cd01ee03d8053012600ec09f91e104ae0efc1ebc4231e624ae41648892832b00ec0ca436d80760db21e2caf51eba46121dfcd091cb6061416684ab112603e495c41959de212fc09683870a0606521b6c36d25710e1e25f82f886db1e341b0c36d01f1024e1ca807b80a600cc03d86d10afe17e4049831d8b9e21ea049cfdf217215b40158e310afe0e0c1df8093063a340a03dc0530066074403d8361078a0e1c068c0d106f61b4c37780bd05923f9c1eb8eff1cdd0f5e2cc88391d621c2c0ea85f8878b1b3c03d83af02d6110c36084ab078a063442043c59cc2061468543bb90e20ac21d7c6cf07760ebc71b43bb831a38821d7c6cf0f660e0c2be809304c610dc30b8fe70cee38f21b0c05303a20d841c3836100a60e7409f91e106ca02f437082b50616173c0e88c91069e060a1cec39d06f632e21cec2430d490dee37085cf070618941a043618066014c09f837b02d61b04255836118ce0614653437b80f63264710813f23c20d942cc83831a0620e46e98093063b38f421b831c86cb1a741bd407b86ca01ec0e8838782d6110c2c6871280f716641c186e1056a1fec6df807a86f7193c17c43659c6205ac36084ab1a0a0614724436180fe441a1adc0251d0e00944364053803a014a19ec07f20210cce32c8e4685271a6c29386b0844b0df40ddc03b226906d673f816f8cb239f2059c65b1da1014e059805302a104c601780a92055014e029803301663acc09884350d9e067c12b877d1dde3b6472586710b9e0c2c05e8d2b05620b2417182d51fce076c3dd8ed504ba3b4c0948867028104c60298033016604c475941678b8e19a20a5c6250c4e16b435b91e682631b3c0cf877d0f663bbc09891f3086a394c0a581670b8e19a4726876f1c49059e2be875f079247cc2558eef086a) (ReplayFast.packedGroup 6 0x1d413a8041017208d4032924a8213089c01386430212396c32181b883b7196468740d19de213e406841d98cb238b20eac6591a4d070e32d865d1a8106ee72d81b98cb239620b6c025004232aa084c109081e0424049816c834b3cf41f281a4826310748504111861a220c0398191050e0cac7de4109803a009c3218033077a06e40848131037615fc2fc83451066328c088906d08fe1d1473141bb8afe0d1464d81bb110a2e520ddd06d08fe1d1472341b9826215fc0848345006606c41de81b9172632640fb86d90e66447c71d41b9a0da11fc2bf834503620e1419d87451c7504260198109026206ec0dc857f06fa3f7c20c84151c7e1a3472741bb8066009c08481311c7e1b3c719877d008241bc08a84310f763932098c0270c86070c0dd813100660ef40198e2310660e0c0ea8c970586076412a842b250e119471682430ff6107c33189de83b318941df41d580021bb41c183191dfe38a20e1c0270c8606ec0a584608377009c321816c837322145cb416d82123baa098c0270c8606e40dd816d02621e9422181d48377009c32181b9026204247128027021204542c680410d9e3c4c72641b9804e190c44541998cb238f20b6c109004e05b40cc8f3d07ca1b040d286431c4906962c681c302b613e4296834d0d960bca0ccc36102db009c3218131004e05b42c68f3d08be0f94360844d0332110c0e184b502b613e429681a187e61e2c2b9831e8333117c2188027006a00cc1de81090b1a045420e855d1c9a284c78982430e661eac3e086f31e020d5433284d11dfe06820b6c131021238cc0a5c6cf0efa10748d190cf212504c60138643021200cc7118e3f1c62045472183ab02b5019e0648066822322145ce4109804e190c08640e99066308a03dc30f00f20e0c287807b218101669008160804f007402c8026816308fc0a840278066009c1de8fc10592220c15a8093081e1b6c7258033004e0ef42078883056a3f0416486db224901ee07480b080c30df4808405980c201640198027077a024c0a8823f00b300cc01383bd1f820b2444182b50126103c2cc810915ca01ec088860b0b8e19a40868e4d15d2389420d8477098601641e581f503e61ddc3ba8eef0e5a1d6c3d381db1e023be413082410e9e3d243e685db0cc2147435341119f820b2444182b5081e052c2078fc1059204c203dc033004e0ef47e0840f00f6009c01983bd0212024c2078eeb006604441de412784d238b2088cfc10592103c08884ad071d044632d828d1cc504260198027077a024c2078eeb004e00cc1de840f0126044409385c70066009c1de830d1106426435c86b70b8e220c7e082e3061a103c0e882d903321744380814709fe05b434f810902be14b435e419991063f0417181d105b2171c186840f058e0dc441184ff0ba21c040a3412780660ef47e082c911060ad42078931024d052e7278e4d086e098c57a873d0e6e1cec3bd872d0f5a17640dc41318cba3f9c73241279fce397203dc07b0295044608a85d680c300cc01383bd01260182058c0b10222003a049d0c10a1e220c7e0830d0686214417182c70d5e150203dc12705b901860198027077a103c71f8033004e0ef42078faa80bf0b247f3405388664102024c67d10bd009e442804900be014c013807b00c2004401280930066039c1d381d1113212647a2834510e606942c1886f211a32447ca838681cf150c624409380c2009402f805300f61b4444c40618066014c02f804900f60a2c368889900c20e0c4198839034a18940db407b803a017c145805f004e0124029803300f6024c41980e716662cf42bf85f8812700cc029805f0092009c03d83831066024c098857f20da17e423f8bdf0e8a3182098c6d30dde2f5c61886251dfe30ba049c053009220e4419805f012501ee59a86d918361cf42e784170dc20c2c05e800500120b2417181db03b24a3c12e81f10261009e029807b0d3a012402f813f23c2066401281bb004e1e0a0ddc6d106ca2cca0ccc05300f604fc01991e10d3a012402f8199004e095c59c4199827e47843688365166a2ccc073c383106620e459e862516750346248839080f7007402f828b0092017c029803300f6007409f883301a2066407385c70cd22262073cc310f12039a0ccc3830c4a0dec61880e7867a2cf2068c839012706dc1c18625034901ee019805f17b60084030c0931835012602f8053006603440bd80e70376066400b81f7008a12fc23c813f1de2140c29a812101ca13b402491e1055e0b240ec873d0dd21d843bd806107920f04218840100f506ee029803300be03440bd816b0b1a110c0d8801703ee07443898c1b17ca41ac18988390e7a3c1c62f40e782f6039c09f80490096066600b81f704ae1b645f7873d1e0e316a025c0451de212fc28184790a6a012c92883690331039e0bd816b0b1a110c0d8801703ee07443898c1b17aa414436c8313031a1ccc88f8c5c81a3007402f878301a2017c145813f00a6478402f803303a20d940bd910708861634389807e81a30344015805f00a604fc0e883390376105c37080bd01ce002417182c717b230ec61f816506e20cac0fc8341043e0d8c3aa88f08377014c02f80d100560e0c09f8033037605ea19cc57f0bf20c740d88c1886371b5c78340d180be014c0688c290626095c616431383a2110c2c6816b0e26)) (q (ReplayFast.packedGroup 6 0x161c62e883918650736162802d0fba0aba06fc38501f203cc0e880df044a07340dc8d0d1a22098c21b86d91fce1ec41e24225870a037c07c8261044a04043c48d10844b098406f838501f204043c481da8203478425f804508460e1c778811908f219fc27c92770951037e1c280f901e6074407b80df0b820f2c0dc81011cca10dc13180711ac1040607981d101f203dc06f81b9070a17041e5844307ee04040188225067504060a5810083731b8405e830b057a0b641a785f281bf03dc1c280f301f21e240dc8347047a161c0188007031e14f415a81b701bd0d1e07980f901ee0e143c481b9059a0fb42c38031000e063c23f853d056a06dc7f383470b662e720dcc2610cfe06e486543ed913e397441c8e2a839b12fc0228ef12182140c29a9277039a0e1c3a141cd9de2140c02284bf218214d423c8585088604be0168195025e03940e643c58cee185a0e6c1cd253e073a1c2c0f901e607441bf859104ea44542cd83ab10de1c4c64881b985ee161c11e81db059a214c27b40df8b0e00c4003847f09221b5438481b919ba037c5e943478cb2336a19dc2cd0db23f9c39e8f0703e206f45ce81fb1cad06e691e84ed0d5506de1bf803b07be1f14876800e82030b3436c8fe70e7a41cc7838e2b04ba07c42e2810082b712fc02284790e86137c19d83c0825719fc16290cb005a15cc21182af068e0b641b78fa50c3200b4162822b1f1100f62118045097e00c401e815b000d040612591fd037903e607981090ab603e4079809323c20404095810101264784079810908d20e9c0dc8ce708823cc427682c9078906367ae8af48257042467884bf008a046493b8756820303cc1fb80930e9a05f43698f570256067c38686d90e7a03e408481d11bb20b348398f071b42040412e81f10b9e0c2c20b8735024208cc00280090b1a47ec0db412b886e31fa07cc0f30212156c2c8859b04ea03cc084818d070a03e467a8659124503e6084838503a2164439a86d90e7a36946cf8d97059a03e4813812a870b16442cd8109070a0f4667a865919e50e161fb80930e9a07442c887350212127c23c847f224d06362c8859b04ea03cc08481d107ee16640d88443012621bc3a68c91031a0bdc6d78ce9059a214a0c6c3f701261d34437810903a2324417b818d19ea19644be418d8d9e214c0c682cd1ba90bce15a8682847b38bc41c8e60836f0b3436c8fe70e7a2e048138dcc827715a42b184b5027503ce07980470b2a0ea416782d30b360bcc85985e103d608f40db8029106214820dbc2f301e6011c2ca83a905a642cc2f0824d06fe3dc42cd860f036e0e14435818d07a219644ec8c7087a3276463741b781e60bcc023860f0b2a0ea416990b30bc209341bf8f7107560b240c484ab07da0f440db43ed90ae041440c42f385e603cc0c484bb096a0fb42e08157028e083c3c543f5859e0b4c16e825b02810fb61bf80f30b2a0eac1fb83bd008e166c3e883ed1a1e196468843ed8b2a0d941f2cc250cb2309a1e8c0f30b2a0d9441c889886db2384292814086c70c2403c923b0a3e149490042f381e6011c2ca83a9059e0b4c0c484b506c60dfc2e38f4b01f20f742c483e507a20dc417f831909f20db417943d1808e16541d482cf05a6062425a8141058e1d64326826d0562112c0f5820f21720f421f2c59506fe3d2c02383a9059e0b4c0c484b505861a740a0844b0eb10f76823863e85e70fd417943db828209b441741b78b2a166c0db836507090f5e32c8d1881e7052c0798387044f37dc32c8df481e70ed42e7830b017a32441a78233080a13b437083d703ae0cb40a587890be617f43de80f3044d0f5e2c8873507690f2e28790c1061a3f048ee86a0877f304c32c8c14876b37a41d7c6591bd50eae04990c11ee208a21cec2b5031d0c0e18486b300f20e7464880eb058247fc181439f8c320b621cec3091f8a203c64842f3887e458425a844a82b70d142488403009d03e613a80f905e6056a1c3c4bf084600f4860834500950be634e82f9220d0d8e1b181f5070d0e5e2218261a18208a6287830d0a8221420fac5810b1a0dfc1038729008e09840f585af0af607d42da855f058208a21c3c3630b0216341c3439587e60c7a1c6c47f095648b21c3c1b122e637741b185810bf2110c36788390efa30441fe8e1686f70dfc01d80290a2e003a1b1c36306f60e1c22181b102d616341c687191a010e36023858d0fad0e1e221816b070b34f432c8d3a86f70fdc0d8858d0b320dec41c809310ea0d94221858d0e32305a1bdc443036e16641fb809310ea16341b2c04703120ea425590a286c706c42c6816b08861c4c6f288391bb90d562488696867b12442d0433b897e129a19cc491072d082e172820a8633101441143138532204a107c561041d07d60fa868683bb007448d408983ba0222187c5850ae90bce24886a885bb3e04413428d8b8a111a145c425073d09d61c18f4a84d30e0c00741ad803e06b2130c58f0fe904260d7810884af006479941ff85ae07fa120c37d216901962e58064845f08bc001845720dd08be1ee857f045d08de24680e084573f1411b834f2071089e6f9923d1819087e246922c841f149c115847a83f334dc66a8105179907de28284fb0d5507d63459097041e13d20f9c1090bcd06e602f80bc815b138c05683c080cb0dfc3f6844f071a) (q (ReplayFast.packedGroup 6 0x380c647803d1711019e0b1804b87ca012a032c02700820dfc0b181b903a2019c2c6813b0b020dec2ce867f0976041403a80650606443c05b83b107290416033839702c606e4033808183a2009c020858d0b3a1ffc10784bb06f6160409d90b308864ae427c841310a20684182834b076202dc05d800504fe3e7c2fd406780ce02040dc81630d9a071c0b78d151cf22e940fd831a8103019c013804102c6071c0b78139020a11f427687430b6202041e0410582c6071c09c8067037212ac1eb82cd020907361ba827e820b0e64082853a827300b40e64067837207440b1804b804e01040148269109e0734025806708f202b63a185b10159019e0148571031e0af42bb90b3004e12d41db8fe30e4a0502025c0270052213c020837f039a42cc91b859d00963dc425a84f90a8204e44288305073e0abc15e81410426019a0eac5810b5e081c85587a10d1616d413b81410582157a0dcc0270c8606e20e3c37f08d64ae404141b982c6009c6ee8195a16616bc7c081410b2a1e820b7c011039a17da0b1c0270c86058a0b6c643004d0276013804108ba125c84880b70a52001404e416382c619646d14163804e1b240ec80250cb2052c723407180e2009a0adc01f107101c603b85c300e104be32c8d9281e7009c020859503120ea493d804b059e0b4c107814109f2211a06cc0d9204d01c60138041088a145403840b5a4e602d2069c01f029501c62d5850101a602dc25a83e280bf007c948404d84263cba025c02700821ffc2ce40278d9a009a01ec48d0f2d009e02680e7004e0134025803d00be009c0258587007a00c40268345031e001c15a853908fe06dc0388bc10b663312038c0270096161c018803d000e063c29c81b7058209341a2804d06fe4ae40dc8281010618448f0817d0cb23b3426a85e510f9012e013804b0b021634026837f02d63dec6828071004e012c2c0858d04ea0dfc7bd804d1c920b34097873d0db2007c0b740718096009c0fa85810b1a01341bf8f7b1bc1012e079807102b6012c0e881630b221cd20b1c15b01ee012c0e881b9004d01c602680711a51056e079804d1c9104be57a8e4481e7012c0e880f30b221cd4026833281e7012c0e88027009a01c40dc833281070eac2bb83ca80e303cc013404b80e216440258027009a0dfc2e38f711c12011c13c812e80e3012c0268e090b2a166c038404b809a0dfc0258591004e445495c886f010604be023810b8b5e0f72025c04d0096020c038c027216601341bf8595008e16bc0c483a91f023dc41d5814123ba0db42f5861102c60a5c038801106ca3412038c1cb038e0aac1dd404b804e12fc09790c10216012a013c02709b201c40268c4900e201342a14071804e1364038804d1b8a01346e180718212009c02684d902b6370c038415b804e136402683a702b638242ca804703121bdc14d881f085a2f0400b836503ee030a0adc36f009a165437b8093003a030c1b281d480e301346e240278d9a01340138071180616442cd8ceb02b61cd46cd415b8126030c2c8826480e30134073804d004e0424038836b1c1101c604980c302da16441b285910b36017e0ea8d28804f013403880271b8236a402684bf0312363c0b58dbd08f211fc60182630c562dfc049819523c2320c798802300bd009e03884bf0312013401381091c09009e03884bf03120134013809300e212fc0c4816b009a056c7048e7f0e823b220adc04d00e205ac25f8189068e11e423f81091c06056c084804d17120924703415b832a056a038c093009a030c0388dc11806371467582f91b1e0b340998fe685f31654132c13306c901c6061804d05f20e1c0138e7f018634a40128ecf1c1209941318cd3178201c436f8ec8870f0be41b7c04d06d704240414347821237ba17cc04d074e16540c482f9189210b473f802506c90be60268543009a16540c484ab008e0ea4164816f004a041c0ea423da2e61ed418583ba82db026c012801702da0be45d2417389ca16d2099c01f003a36a207ccceb021233ea06fce09010719647034027981e009c601404d86d601340b985872571013606f801106d605cc01e85870cfe001c0c7853d058206dc11e813301f209340c282cd068e10dc57a82630e7a1be43bd80a5010601321a3c01b06dd09362ca80470752093416985e0837306e43c44133803604ca0c2c01b068d05ce1b580df00220e1c0c2817301e90dae06f836b0256006c00f8398870b0e14159412b8cfe04ac023830f0c1d0f9618787b6870b45f40ae41cda16619fc162869d0ae2161443782af0dc205dc0e686190bd619d47cf90fd05b10dae06f81ad00762484883801107ee0dfc34e8343070a01fc0ca85cf0dc202f439a82bf05b216341b584050682140c7d38146878b0abc93082b0870b1ffc0c4436f80262d421a3c013168d05ce34e843b09323d1423c809d02e612d4926836f1ec106161fb8185098d04be25f8189025d0cee00f8013170d08f62c383450036004c5974225803a1c82099c01316850406009801f175503e6009801b16a9037e07c80df01e712fc860810081bf03cc06f8132825f12fc86080451de2140c29a8479084605ac09740f381f203dc06f80f303a208940dc83e4844b08943c480df07c9089607c80df06fe164413a91150b0e089432c8c5f107230d2112c0df01f20dfc2c8911504ea) (ReplayFast.packedGroup 6 0x165488080c50dee04941838883056a01044008644824b205c367877d0cb6049472340c58616173c05e909b05a6473c19682b0802f173400b890306ba38842c785cd12060d7437b851104a60b247128d550962340200bc01706ba144471a8d5b1c96165412986f71cb60b2486d8d08807704744484017802e00ec1ae85e2807703141ae85d6802f173400b8589062a200a00bc35d0bae14442ca825300761bdc16482751742005c73042758cb2394468790db1abd09be3b1863c84cb20ec6104263886a3d0423891f284b7125415b424f8056242c3938425011649d43568f9a849b090c72640ed81da197a124c3d31cf108de1e98ec4846b12cc474416da2a605b48c5422f8ae60d12063c6cf0eda1ea4063414d874e34dc5b287392355035e21c91aa818f23a4767407d80fa053200bc01704864272062c5c1008e165406b8583084a031c8ef80c4844708ac285833922a5035e2e680d6818b0314111409b803a1b9201dc09b00750646219801707f5025604a8db682b306440ac422b8b2609d210fc1d505b9084e0ce8426841f00743e441ff8b8e18dc430840a83ef39043b58b9483eb26c43e191d280a734a40298d3e8147470489c90d681170a2c051808a815f164c05741d9864a19d205cc0b90f71067603a826f007e07640ce81f50aee163c50e823506460c042a982a102820b3c8c9874b03cd07d60ce81d900ea09bc01f90350bd21f9c169831302820bec15883290461067603a826f05ae474c81a81e30aee0bac0ce41d58b1e20d20b9c1730b6d06e61218ca08173164c03b844904f602e20dac3cd079e2eea05cc03f017214cc0f541b18b0a06a430141878a5e11ea0b1c02701f303e46dd410188fa0e3423d409581e6009c3058095020236ea099c2eb058d040601380f98cb236e2072cf8703a9025e023906520de152c117403b812e0f7c2e6803b0b2a1fcc21f91610a96039420385a5030e0b2c872834921c503961bf9028818703ec0808095018636ac321835d180e370406ac01f083a199a061c095020203ec05e864306ba1b846038dc1018602a43de40c38b9e096a04ac10101f60e9c07c801102c6030c2198865026602f420b86e10592002449081ad044a0b0c24980e5036206d406a826303e2025479641b5803e362a0d8c41700123e04170878903421272099c0c3020203ec439831c8187058c07c810101f601ec05e835d01860b240dc8c03026606c400d8ceb190605f424c925f0e2106c608081b102c7190c07d40f9820203ec03d835d0186058c419835d0c86300c0da8d8f11fe03e20b1c10101f6190c1ae80bd05920b5c0b1819f18063f6c6c741d984de08ac7e286b323a215dc16981490bd106d6321835d03720c2c8008dc5202a33aa0d8c0fb00ce04e641e834513620b5c1598fc504b23d7c09c418d90121c2401e416388660fdc3f781b48203040407d818d0c8602f4207835d0372301416483bd036233b40be81630e2106c616b81d4831b03ec32180bd081e0d740dc82c9077a063425781b10e2205f4601418d86ba103c1de80bd0592190c0ec81f50cba014c6ca818d181507d66018d8f0fee37120ecc30b200222220eac1f31b21071e47a861308b106e62198439180506d647490130866300a0d8c4f11e2105ae0ee816a834b163c37b41a18b1e0a520cdc5c108fa065623d834d031314b43e3416d895619ba0b5c4ab11d1058e2598dca8297001400183c70a6202fa09dc37d13620b5c41e8259068a0b1c1b48375232608241414139a3ea0b1a097c01b106504ae16b812d03fe3e2c1bb8290820b0f643e590dc8027004c0384101903a371a079cf870bcd034621c87de819b12443ab40ad88f6190423e403380663632033cf690066019a04ec43121b902061e6835e80e30f4c3e44067825e3652032c4370f81010601583df0076009c88483c30a960104318404b9b26161470c404189ba15a4066403d82ca08da013c0270c8600f425f816b0d9a062423c847f01a2012c0da8e471c823784724824f02122e540208d9a8097012c01e84bf08f211fc23e84ed00bd0106013803d097e11e4068842300820dfc014800f0cfe02b2025c03d097e11e40688126807b06c40b6804b004e01042c6859d09560e0401e806500ce01c473f8bc11a52331410f8ed080e300f40338101029638ba033c0270082012c2c681a50b3901960258027008216343f4859c8097009c321803d004e019402581010256019c71786c902962f047648d291da21bac662406780ca012c013803d0d9a0654033404b8096019601e808101e6041403281091ba233d46448b850dd6376a032c0f3004e0104032844500e21e6c04e842f07cd019601e80f3020204140328080820b03cc040803d020a396c6538ba11a22399c6d2848d1091041601e88311bd50196084806481e700f407981051bd504c6012814a820b00f40848da4810300f471740679bee385470487f1171d01960a58dc4807b05b401e816300ca0e5c040406580ce01940b1812b003e00f4366810502622d746918c6b0c8e349a098c2cd0db21cf432c8ec7204e2efa01ec06502c600f4013804106fe0e041bd85810cfe16342ce84ab027615ec0ea8139004e010400f813082df05940cd403d838e00f209cccfb191e2e2410f8e06820b034c032403d80ce019401381630d9a065409c80d31c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x43c480e880ff000400b80270f12306203ec017000201443c48c1a80a3086c000403b8706014200bc001002e164c37b808b008e00ec68880470b261bdc0ed403b8156011c01d84ab096611e423e8e4909da10d41b98f40807708ac2c986f70076009c4c384ed235a4a2435b85ed10a900ee055804708b5005e0008093002d00e637b857705be010c04e40178002478401d808b00fe01f400b8025018a39146868435034a1e1472b401780fa005c68680391c5501f603e8025018a034416f84ab022903464198d04818b0094781806080fb005c06280430dee0b5c16f91f5242e12dc2bb80d11c46219403e84750699034641e8345027604f2062cd051a0221cc43c8c6680ff00048f0803b0116142c0df91530b9a0d748c5821b001211fc1a684ab00fa02cc68081a101323422028c07f205100ee00080510076022c06280250db21ccc0308e6510663922030cf810d8a0182062c0171cca3924717887310f2329a028c001011600ec1ae918b043605ac732403b818a0144045802500750146012800101ee0142062c0c50116007401dc4b300760452062c08b0966031400040c7804e170c0e38425000a0cf47da40c586ba086c0ee88e91c5502ce013850b22a617348c5821b235a4a2426b85610915022e000808b0166009c0238e3c816700040458027008e1d4a055c5c70456164c37b80270a16454c8c58223235a4a2426b85610d6e17b4245409d88f601f41a6408b8002022c01380171c79022e00b80270ea501f629682d70f221f1a030c0bd0dc208f418585cf03ca01f2028c0270a16454c2e6918b235a11fc2b2840c807304ec16b883d05be47d490b8345096e04f200bcf810d8a02f411e830b0b9e0fd40f2909b0466091c2a04001807205440008061007234cc16b80bd1ca50006030803900023b0472980510002005c012830b081e173c1de89810db2097439986e100fb0bcc119406180fa01842c980390dee3bda03ec0510966005c01291f3000200e475740618072333c01c8061002e0c2c80085cf017a0ac41fa909b056a099c35182330716091c69640618072014400080c5002e00943b3405180720184754803900c201447294061807201840238cce80c3005c012800100723abc0308039199d01860288ea50d9e1df41fe4039807208fa028c04704e900e600b80250072098c02840538b261bda01cc65d0072011c1c740518cba0004059403b881e09dc05e40398cba0e3c13a811c8003000401c835d1ca500e6000865906ba3942000c001008e0432000c001002e08fc1ae8025007200ec7328d0d095a1bdc3e4858f079a395a01dc35d004a00ec37b858f0cba24ec72d403b80a2344201cc35d102e12bc01288e8800308fc00b8001023a165437b81c280030d74288802500021d6c32e8e3d1ac2165412982c9020e12ac21f846d225d005e00b8039007630ac0298e8706b6018468b82d7017a3892030c8771ced014e01c803b06ba3892028c76701a100ee3fe8039803a005c028806102a200e4057803b00a601f40454097886a0412045c02b06fa341c7928ff500fd01f601c80530b0600ac04b40538ace00e4015808b084a242c7da83c90a5a0fa42128507013a1b8a01cc0530076164c01c837d0b8e3e0428d82cf07b6413c15a812480a700ec60e803b0056014c71f843500fa341c41e810480fb031c72940538ace00ec01c802b1fb23564328824d04aa014c683913b1361014e1d380f7099205f438f82b5055a064c4ac89550966130201dc02b00a600ec03e85830616400405580971ded031e367876d018b20a425987a91d7900ee029835d015600ec2b8830b2002173c01580971a5a348405e82b121360ad4121841f11e5025e367876d0efa1f6c75e82351d81018600b805100c2011c2c9837d1e961bdc6838b971ca624bc04b8e5080c301440308eea812f12cc024406180a2005c04b835d01560df41ae830b0c5240040308ef6812f014400b835d012e02ae6278c4308660c2c8008bed202a314a04bc30b0b9e240c80080611a5a34bc5af8d2b1a420f4c0fe868e80c3025c2598ee11db2035c5e34051818a0144086805380721f848b682710b960b4c17082fb10ce0ac2028c0c5002e014c11f80510cb619740a28ed080a308fc2b383a700c2093c028812b0385018601580391fb219746b083a70db21b543998709018e04ac03086f7136207d415a81df01561c7c0908f550371031e68884af11d23992029c0c5005600e41be80171f860d741de8053061640044f6865d18c626245f940538d9e1df418590010cba031c2578052828b10d4324901b077a136c7fa8d3e822b47cc4748e44818b03140864051a03621fc21883c900a1031602380c50b1e00ea062c01706ba0c2c800865d074e0534257901b10fe031c0a283d31681025e47491f30f9208dc5de40419f020b0c1d482cf07b5005e00e8017016100ee88080c4802f005c020803a808f105c0048f810b8e09c4185882b22d901060238f81257201047758f81008e4ae4086804184e220b48b64017802e010404b81151cd239c4735843704fe388208ac1151c4a13cc08ac1150189025e48185cf012e175a020c017008209e213fce69081e229c1de4279897221b44054277a1460ef213ac5950f6a0312020c04100750496126871e8083165488080c51dd6165488080c5224a) (ReplayFast.packedGroup 6 0xe0c2c0803d0c22051406d403d9abe20346394019804e222c00b8919003200f47168ca502ce023c1e68e58807b05ac00b8919003200a40958151007a327c0568c9a82a324641c1815101b6023c64d403d891a20240878f510e12395401e8585073904ae0b580171232325c71188090e1203842559013086204aa0b5c01712320064093816b194a107404789391cb105ae0938017123200640b5841d1326043c64f416b8706054404788811945054e32c8e9e8257142c39590b90255023e8a882190baa0ad404740dd8cb2331206dc50b0b9a06548c5404d828206a4026408f8476059440481670da61c241e486ef011e036a00cc027002e17dc00c8d571aaa1cbc5b34019802e17dc01380dd002e17dc1c1815302d6054400c416b8bee05ac5cf83cf02ce32920a9c0170bee054c00cc16f00320d7a0b7c5f7192e2e44713880902b6004a0a9c0170bee0e0c2c0815102d61cbc5a48b9d031a20cc15a8153172905ae64b8e2b10121c2441980e11c4612ac36488e9182d02b628580ac82cf1b543e4815b8e1212ac070415381fe063a070c16508f211f423f84ed01c21ebc79d41518b02105206ece21172638ec013801719321b5438486d90e7a41443b18165091a146401e80dd056a016c817414d9ac6344c5d1816f195105162e490c2827b0b54243413ba4aa061a09cc027250904b623d8635010504ae7d1847c80d7021c0354129843217548a883eb20da3ffc38a406b805208642ea83eb234a40140354125a1520282090c60904b6454a082c6a106b2057207fc005037d03a63848f1a80330f3400c40d9848a072c14c8230814b03647c44019879e2e6200bc1d10cfe15cc00b80a50a16462c00c81be814b005c1ae80a481b3455433a40a5821a041200bc0f901b2005c0e880a501fe009c5c940a58cfe029406c82c5055e0b2401680e901a604b206cc0a50cfe00b416282af059203640748129083a0b1444181d101fe2e5c32d899b16e903a681380e90e7903662c091251c95029600b80c7024a009c1b0401781f2036409580d30256036433f858503a204b400b865902420b14161834310de2efc05282ae802f04ac33f80d9025a16140e882c505860d0c43782af0592005c0528bc0825b1604720412b818e38b432c80c71c5d036609480d9024a19fc095841d127104ae2c08585035e3b5c77282c5003e267c441897a8253036475f865d1da10366092867f0b0216140e8865b0cb204a476e8ed9058a0b0c865841b055e220c18282c901b202945e341298cb63aca092c0c710da202c06384b882430f3400b85a30cf21a0208ec5cd2462153419340198cfe0b142028153055e3e9493440178032005c81341158d72035a087c01f01010416865830b1dd503fe865830506160b1444182af0586029207cc30b219503c612581a6814b00b40528f8881d307ec1ea825681cb06a40e540d785261a82063c1d10212031c1a285870da2009c24c84791e8a019c2768571095608bc06a80e50c1a03e4074865901ae373a074c0d71ba103967a285030d3a1264053802f0745035e82b83d30eca1da43b687930ef21b7480780f081ab0424013803a81a300bc24d922e818f04242668f8703e503160d48288807300bc01c40b384320fac01a850c811b161c10c808c814b04b41cf409d815e090204ac5cf01fd022e01581b68107009c8d6407f8b260f6a03ec5af06d901ee013928880c30e0c041405184260002023c37d041100ce2ad80330002039201cc22d0772051a019c16301f600cc0008067007200cc061807b02ce10d42e58001017a0c2c20b86e10a8222348f080a90e2e218c34f800500121ef427688670302261c200825d09561ddc23c86bf0dea0e4c47580a48073030c44691008067009c01c8047000200ca023c027007236646d880011b1a369c05e82c9003e056c6da80471fce36da023c0271b62105c20e80bd0dc20b8c004800505920c2c03d85cf000236341c18625025236cc18c80d91b72140c5be8993068232047d3812d0a720e6a01cc10f0002035403340178dba09ba000c0170002009c01c803b8186025201cc001008e03ea00bc0f3000300040498061002e0144000801700c200ec8f08039011601fc03e40398a160d7401c8be480fb009c60c8be905ae02f2030c00100fa00ec00b808b00c20e0c03f8047182e309c60d84b30fa609943128c1e80ff3e04362807e8117005c112407f80fe03a460d407f8b9e1b8405e830b047a0ad40f2818280c3009c60c8c29186e011c7c0830b00c21b148b1873309da20da03ec03b002e089407b8001004e02ac28585cd06ba462c0599289082212ac0d08419182e30643788c1e8093009c0bd403b802e00ec02480518b261bdc0238be4809300ec00b8001004e014422a807f00fa160c1a280491832309c5f28c23034a0b5c4d8813b0866307c12c82b516621dac0fe8679026626ea03fc01700022fac09c8c1a8077005c0008027007602bc2c1834500fe012460c8c2718462f54219885c80930124000407f800200ec05780c7002e306c024c583068a02bc18e403b8002024c03f83f700fa005c0008027008e306461384b3008e309c0138c1902ce00ec6128c1f00922cc203fc01700fa01fc0238c1a80ff01f4111800080fb01f400b800100fe022c010809d184621cc5ea409d8f120002045c01700fe)) (q (ReplayFast.packedGroup 6 0x3ac1d28523210d006e00d83bf0152064c00e4087803a040c0c9801b8036048406f4079920e0b6a00dc3bf086a006c2c388870065006e1df8435003600441fd401b877e006c04b407585d216d2038c12322b2420a025c5c701e618e2012c1ef0001008e7c28750803b37a404380791bfe008c6c9801d1bea00941ae80df0096383c3248643077d012e00e8df506ba037c01181311b2500760118d9300962e340c680271bfe0074649810309321b440e38479075a384a00ec04b171a06340138dff0046364c00e835d01be202436786d30e121db437780e11dfe12ac70c80711dda177c709858b1c35012e0c6804b192600ac0118d93003a0df41ae80df004e37fc77d815b077d012e01580231b2600741be835d01be3bec1df804b0b06386420f80751c1e009c24c8dff01fa11e203ac583133e3862025c3450319008e07c81af00ea008c5c6808901b2012a011c35d01be021c6fa841d0046009c2b78dfe8047324c6fa80231c1e323469a408980ea324c09580e91aa205940448579001a0e0c0b88c8d094a1f92044c02900ea036470c824b061642cc05e85d5011103666498df500460d7406f8f511072323203ac0751bfe01e6013818c80eb00c42c38c9300ea063c00382b5058211fc03c80ad1aa101e6018858700f20c241b180d9023501d66498e0f00ea0efc00d835d01be10d44538087881e354203ac03106ba01d407880da80df161c043806e822f045c6fc84371bf9045e21c84351c09043e1c1837d06fe071207bc3690399039e2c78581025205cc14e81c081630c3c0e140998162012602480f701320774000806123c2010c08b810f01cd045e859867f061e0292087c0f7021e318c0978be2821f03dc03081dd000247840218659021d010e7c090b30bc216bc021883d1362400427482d723a605fc2ac8116821f03dc63081dd00023e043628bf1104a12cc77a8f1109da043c33f81b310a9043e9248be081ef03dc0ee80010b8e074c087825e81ef0774000822b0b0e226204cc1dd0156009c0bd850b0b9a0774000915323160d3429680990b0a047204cc1dd024217340e880f722a611fc8c584ab030e20fc000809917ee30b40ef84e917ad077e00080ad00260ad40e18b328133077409085cd03a203dc8a9847f231612ac0c3850b0132077c0cd8f5118a9077e2748000830f2f9c04c8bee81ef077400080f7030e009c2e6850b0242454c8c584d7069a132c296840d085e19fc0cd41878b0a061a0eec16f077d070e102914e817302e400040e58b0a16bc31481c301c906ce2c2867e82d706cc6ef411f872212dc0664117822e047c86a82ed02d5054609e81510351076e0798f4a83a31b240e98000814b16bc01682c50149056e404815b23e506de0db8b8a838f090c70c414392d624240a18a04831311ec0c4847c810b021442289dc838b12940e2415782ae11ea0e2c4c9191a0de43f541c3840206a42f086af22bd06fe09e900113620c842f0410b821e3c14403400b9f02042c00589a4819b033423c419d833a00020dec01718f906e62bb8571226d06de32e8b8e8367005c0848d98834f3c3c0bec65b02f903ce2c980f3002e069a079c1b3021203ca0d9c593034f06342c9865b0cb238420cace010cb237fa0c9c6591929063670f865d1c1d061e285802708fa454c26b84cb0ac222520c1c243014506060d78021081105f632e8e1e80cf034c033416f802e0424019408d82de1964046416f80363222046c01b190d01be10c915107d6023417782ed0b7616e432b806e82d70bc40e440b38b82447200bc1d1016616142e0801706161494125828d0be60acc19b834f05ca0a6411c828482cf050432681b082ab1614074813d216601320a8c2bd05a1003e01885851f0a0df4022800f02aa062c08c4059861a42cc143807300b104562c280e9009a06a417f82c10d5e0cd206bc2bd0c320aba059c0170b9e149418580d7022a02cc35d91cf0a8d02ce2e78525061602cc2a482b1057a071415d40db8b9e0c2c29280d7022a0df42c3803101b63dec05986ba822b0d4c05e40b38b9e0c2c29280d70c5e1b8411982bd048a04540a0408d811a02ca02cd0b31f82220c1868059057a0d4416c41298b0208540e582a302e5005e00b8426822b171c08a40a3883e028a059c0b3025104ae3ea879d06c6149408dc3091f8a48d438340eb82360e82074c2bd2361036e2518ffd074900668da91b70749005e00b8019007b00f418690df0a1e430407591b501b501362c2804c81b701cc1c2404f87e6418c941403d85820bf200cc0190062161c0c782bd0582001c2488383002e074401e804f1abe013c04ac6591ac1013e00c80310b0e063c15e82c1000e12441c1801703a203a401ec417061602f4321803d001202248f08541012a49e41a9847501b6013c64840e98032005c09580e9194905162e080310b0e063c15e82c1000e124439280c48257006400b80e9102100de01b812881d300c42c3800708fe063c15a80ad81d2202200cc019070602b206dc0290f3a063c15e8140815b42cc2e78417061602f43708005057a00f4044809506a60504122823304721e22044d10f037a17cc11c8088811f09245d2403d8706160401e8417061602f438b8789000a17cc0d981bc807b172c8614019804e005c48c80191aae355401e80811ab500f600c8d55002e) (ReplayFast.packedGroup 6 0x6f463d402187420f2406684ab068a0084037c08d0f91008606684ab0041000e0028003017d008601083a100cf0f243e440638c361b12025c5c1209e0bfc35783290a8e1a6c3828600802700642c18345001600a40908009077a44042e0802702760b1c0a082af0592018c2558113009602bc0d080011362079401d80670ac6140c2a58157017611fc15082a90192180c07a841900de01c400982b902861f2478286590b3e07e2009c01303da0372009ccd100262d42038c071198607b466d4071803605945cf80711a1d01be1a2802700de347465d8101176d01be01383b30036009c0b28b9300e2340a033c02709c2020c228814b000d018e0668018809700642c1834500160b1c1f0811f078900a61b383691f0204f416383c4801700641f08583068a17040048031000e01bc248802900161c9408a4029828a0062005c0190062160c00384910eae00648808029004e165c00d803101ae42cc2c180070b8211d420281a90096050405083170016068c14c854d0c7500a600c803122020e0c05780808033170400480270706018c87c80290366019c03a89a503a616bc7c0819b01020fc40d4850b0a06006400280030d264004159813700ca079422880b70132032c39f802301a606d40a984d48033161400c407580c606cc014801f0b820e0c87c8017003a064c03a8419083a037c285819b031206e203ac98d0039019e0318009216606cc09d81151f02005c0148155025a13b428583ff01bd00a604285c100c601d40e9802700520fc41c1806721f2161400485af03663e04859812d010217dc03281a90bc20504276850b09f2140c0028003085211440e480b703620ad404c80cb053a0534011898b011d02162e0806300ea019c2c2808501fe00b40cd900102a21a4c00c408580ea1704031838300ce020487c402980ea019c2e0838300c643e401480819f02039203ac063002e019c6f980271bda37dc0d9819b09da142c06f843308021ddc77a882519ee055419d83fa80cf018c00b85c1070643e42c9822680c7006c03a8d9700ea018c033407d82120ed203ac06300e7042400e801b075d01a64198e1c80c7002400086c9077a003c0d085d3004e3e0403a86c50d6e014c2c9822b201609ec039805d010607c41068041105e0014276928f124204e482785b1056a01a4060807d0102018c20e91a30eea1bb43ad809102ca320478a8c848103006c01389cb0e661dec8d18e310216259203ec01b004e389c0858e2080eb3e0400086c9034201d42b8859300fa0dc4042808103c6052409982a71efe1a7421440858d921dfc1508f7f217210a2040c0091f02000403e826b23a6019403a85930d92009c05d807b80f61514228405f804e017c0408bac80fb01d42c98f810342170400d82dd07ea09641598141057e066c349825122bd01d600780010b820e0c28d807504d609ec1fa407587061704007851b0dee3e0400480010d92009c0f581ff07ea0a9403a8197071101d6188918d017501ce7c08593201609ec8d481ff01660e0c31286b700e6014c05c80010106402c13d84f90d22011414f82a71f8d01ce00d8073021203ea039c027003a19647008d951c2a2e3c6fb83cd01d901be0ba832f232d01ae36480de80cb0c440cb4063804e36c40408dbc80c3009c0ca405d801e164c8d4900b04f609a416983130aa6018c022401b8036005c02e864300650176084801b80ba006c03e82d306020aca02ec19d003501460288581040e163c858817280a316048588050803705f47878027032a0d7406f86430036089c1ae80d301bd01660a78cf880a3080c2c78074809b081c073404b8b7e059a022c00f11b900de2c08036807f17340e8403d83c2003a01cc00904c100de0358035006d00be00b81090185008e4af92a91099003e01f8000801b05bc043400b8062160c02e85f5024a073a004c00b06fa440400485931f020184028803101c9002e207830d0016432c1a1800d00160d0c18690cb00a2069a006c10904e5002e4418fc105c6002c2c285c1058e0ca41958367001e0144252830d001a17bc011807302b20b62011c16f23123234042400d8b82003c005858500a200344418fc105c60b1c2f8832906ce103c28885bd0e920cfc16c81d7022209f4025400b8b82220c7e082e30a22002c00685f10f7e00668c186068017170400784a52166220c7e082e3061a0064011800b03a63e0418a927d0d12013426486ad209604d41f8810509d61d42011c019002e1704007851101be0074646810f00b2076c1df865b1be2019470640198b82003c00b8ff5034d00362e0800f11063f04171830d0d421a7c20286ad0d5e0b1c2c28179061a057c0ae800d0aaa076c35d400f861a143c0c4869e8013160c0048345007a024a004d1010b060df44418fc105c60c342e081db03ae1ab400780190b2e00e428486a1080a04141ac854d05b2038c08c800902c10066007802f0b82220c7e0830d0b060df40ed81d70d5a0b8c0688023028e1a84202810506b2153416c80e3008a0462007c8831f820b8c2e0830d2202160c1be81db03ae1abc04b86ad081e144416380310112006402c85fd020a0a041fc80230396062c273806f0b1a003c04582210bd501be1df80310b06165c08b806f0b4e085406281b7019e0b541a883790e7e216c02b8a1e812f005c06382c68113))) (q (q (ReplayFast.packedGroup 5 0xc32c80091cc21b240c18e488033000c00d8e631cbe38b40c181211c8d005600a81090039005600d8019002a05bc6ee83bf0036007c6458003003601e200fc0a70152037a00cc1091bcd0056001801b021237940c1806a8027006c0dd40118026143c008800d00360252009c011001a006c04a8003045211f2008c00d0036357c008883f1c8d0046008847f02d10046006801b21be357a006c01100360ed400f80030036004c0068e55079a05b400c400d85ea1084009801f0036003400a88391c822014682400d8026004409f801b13620ad4010800d08ce026c4a14021a0020bfc09e85af008606fc0a091e104d6474a009c03f00260066001801b01a6390a009c03f003e005432c8012802b006c41c8e48802700fc00d88391c8d004600b801b01a61182006c0c300a63622005d2771ec1002600d8e64800f006c013816a800700642c19101068a002c014804b00261e6400182af05ce002401580cd0956001c0198163006a01b41e4806e800f00642c18009005644041a2800b0052012c0098003055e033425582e706ea0b743cc8109000e003401a818100ce01b2004c0190b060d1400580292202012c009800306ea0b7400d807d0032160c8808345001600a4025801300060dd416e801b004e0e0c01d862500ea002400a8b788013058c00d819f1b12367c6d2879516f1000e00c858322020d1400580290096004c91a8375001204841de85c100360ad4001801100420944300869308f611fc0568074804301cc008c0030032160c8808345001600a4025801305c60ad491a879906ea048400483bd07c2170400d8027015e068400080630076011c198825101ea106404e811f019a1a4c255847b08fe008403080108043006c01380711c75000e00c8583068a009c00580030076008408491010052012c00982e30f32006c02c83af00c7003c0f340598042016400c8583068a009c005800300764404014804b00260b8c15a923506ea04842e0801b050603dc02381a104a20274349847d095601860fb80611732064472b40618cb21dac5d040218032160c1a280270016000c01d8109220200a4025801306ea008400e40598032160c1a280270016000c01d91010052012c0098375000e00860d086548023006c0138198800f042403040038032160c8808345001600a40258013246a0bdc0908009077a0f8401385930c3e187408f80cd0006020c27084ed000e00440a5804902de003402c4003801200642c18345001600a41f0811f00ca440430e861f0b26018c2e0801b004e140c34c81ab02d6006406684ab2202164c2c1800b068a006c006800307420f24010820f00eb) (ReplayFast.packedGroup 4 0x465e6805f1755002600391a9055e096400082bd1f0246a400085930bc21f3c0a040078012004415982af000e163c00a4007800e006c01783b48023006406a80130022001c00c80c30212001c00c80c300260074004857f068a000c00d80790325006600980090b0219fc00b801b003200dc0c2801d000e086c06f865900d1006600980170023001c00d80111bb9004e0048013059e007c10f800080270b4c36280030556004c1678009003e00040ea800f05a606942c78003004e15fc2b3802480270eec1678009003e00040ea858f000600841088012800f00a400480070b1e0062014c009000e163c00182cf003e00040ea802b042200a4010402b8012001c167801f0002075400782d3034a163c0018027005615fc012c021043a033c01c80650aa6009403b807a8057002400382cf003e00040ea858f002600a62b983f4804b49cc05d4013809e0024001831f004e004a010c65302e5007e0048003004e10f4103804f00a214dc050801280330acc1578015804a0af40f440138b620fba004c01b004e222c00d8013001203ec00a80191cc619647324019802e006c1da85870062000c00d8121031e0b047c085e1014208ec00c86591cbe028c72340198006006c73080a31c910056008801b024d002600880130036005400c81af0002)) (q (ReplayFast.packedGroup 3 0xe0c2c98f4b001a000480581f10172003c37b80030b1241fc10885a905ba06b421882b5002204b42768f0507a21b3c7a0876d13463712008cf0502c5003600680070b261bdc00482d3059e0ac40098217025a1a5400882dc802702c4052802d03b100460068009000e164c1369047007a171c434400d800e02ac003859300120b4c16782c1028209b437b85eb20160124823804d004e01fc162813700064a1c15582b500ca0b241c18f4b0b8e161c2a3869f24fe114c276863922ae17dc0118013002211fc23c84ab09a6041c5ad800d16b1004e39f802300aa016c02b8357013e2052008c5f7004e00442ff80ad09a5) (q (ReplayFast.packedGroup 2 0x6c07d81090003006c1da8039000e0034000827b2016003c00482d30b261bdc03282cf00060e0c7a5801100821a74161800b016a082c0bb8005051e03ba008c0070b8e0e0c2c98f4b001a000413d80b900120b3c37b8003002215fc02e87a3000a1adc04184f90d2a0ac41638371008a0d541d14011800e) (ReplayFast.packedGroup 0 0x3604347758001002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30389 : (runProg 6 (evenMask 217) (s30389,get4 s30389 0) p30389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h50 h57 h70 h73 h89 h104 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s30389 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4745,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1016,Z5634,Z1016,Z1016⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7085,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2782,(R Z7603 u123 123),Z2782,Z2782⟩⟩,⟨⟨(R u6 Z258 6),Z4927,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1197,Z6210,Z1197,Z1197⟩,⟨Z2138,Z7206,Z2138,Z2138⟩,⟨Z3056,Z7748,Z3056,Z3056⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5106,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1503 89),Z6546,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2332,(R Z7333 u21 21),Z2332,Z2332⟩,Z3399⟩,⟨⟨Z737,Z5261,Z737,Z737⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6802,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7477 u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4779,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1040,Z5764,Z1040,Z1040⟩,⟨(R u6 Z1943 6),(R Z7113 u21 21),(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2821,(R Z7643 u21 21),Z2821,Z2821⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4969,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),(R Z6302 u21 21),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2184,(R Z7233 u21 21),Z2184,Z2184⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7776,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z565,Z5145,Z565,Z565⟩,⟨(R u96 Z1546 96),(R Z6642 u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),Z7370,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3445⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5288,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1761,(R (R Z6827 u21 21) u123 123),Z1761,Z1761⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7508 u21 21),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4821,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1113,Z6002,Z1113,Z1113⟩,⟨Z2014,(R Z7143 u123 123),Z2014,Z2014⟩,⟨Z2840,(R Z7661 u21 21),Z2840,Z2840⟩⟩,⟨⟨Z353,Z5023,Z353,Z353⟩,⟨(R u89 Z1338 89),Z6374,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2233,Z7267,Z2233,Z2233⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7801 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z621,Z5196,Z621,Z621⟩,⟨(R u32 Z1580 32),(R Z6746 u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2411 48),(R (R Z7395 u122 122) u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3512⟩,⟨⟨Z923,Z5374,Z923,Z923⟩,⟨Z1813,(R Z6861 u123 123),Z1813,Z1813⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7542,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,Z3854⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4881,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1165,Z6142,Z1165,Z1165⟩,⟨(R u48 Z2041 48),(R Z7167 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2952 57),(R (R Z7680 u21 21) u123 123),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z484 u9 9),Z5068,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1432 32),(R Z6458 u21 21),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),Z7301,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,(R Z7828 u123 123),Z3337,Z3337⟩⟩,⟨⟨(R Z670 u73 73),Z5227,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1633 32),Z6773,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2472 112),(R (R Z7432 u21 21) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3639⟩,⟨⟨Z970,Z5481,Z970,Z970⟩,⟨Z1852,(R Z7050 u122 122),Z1852,Z1852⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7570 u21 21),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4757,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1021,Z5666,Z1021,Z1021⟩,⟨Z1905,(R Z7092 u122 122),Z1905,Z1905⟩,⟨Z2786,(R Z7610 u123 123),Z2786,Z2786⟩⟩,⟨⟨(R u6 Z263 6),Z4932,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1201,(R Z6226 u123 123),Z1201,Z1201⟩,⟨Z2151,(R Z7213 u123 123),Z2151,Z2151⟩,⟨(R (R Z3100 u122 122) u123 123),(R Z7756 u122 122),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z544,Z5123,Z544,Z544⟩,⟨(R u89 Z1509 89),Z6574,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u125 Z2337 125),(R Z7337 u21 21),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3417⟩,⟨⟨Z741,Z5265,Z741,Z741⟩,⟨(R (R Z1735 u33 33) u50 50),Z6810,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R Z2574 u122 122),(R Z7489 u21 21),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5895,Z1076,Z1076⟩,⟨(R (R Z1972 u70 70) u104 104),Z7128,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2828,(R Z7647 u21 21),Z2828,Z2828⟩⟩,⟨⟨Z328,Z4988,Z328,Z328⟩,⟨(R u96 Z1247 96),Z6322,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2188 u122 122),Z7248,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3182 u61 61),(R Z7780 u123 123),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z590,Z5152,Z590,Z590⟩,⟨(R u96 Z1556 96),(R Z6666 u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),(R Z7375 u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3465⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5302,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6845 u122 122),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2667,Z7523,Z2667,Z2667⟩,Z3813⟩⟩,⟨⟨⟨Z141,Z4854,Z141,Z141⟩,⟨Z1126,(R Z6018 u122 122),Z1126,Z1126⟩,⟨Z2019,(R Z7150 u123 123),Z2019,Z2019⟩,⟨Z2866,(R (R Z7665 u21 21) u123 123),Z2866,Z2866⟩⟩,⟨⟨Z385,Z5046,Z385,Z385⟩,⟨Z1360,(R Z6402 u21 21),Z1360,Z1360⟩,⟨(R Z2239 u123 123),Z7273,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7806 u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5202,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),(R Z6752 u21 21),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),(R Z7409 u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3589⟩,⟨⟨(R Z931 u81 81),Z5380,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1818,Z6870,Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R Z7549 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩⟩,⟨⟨⟨Z189,Z4910,Z189,Z189⟩,⟨Z1178,(R Z6158 u122 122),Z1178,Z1178⟩,⟨Z2083,Z7178,Z2083,Z2083⟩,⟨Z2959,Z7733,Z2959,Z2959⟩⟩,⟨⟨Z503,Z5072,Z503,Z503⟩,⟨(R u96 Z1446 96),(R Z6467 u21 21),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),Z7310,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3357,(R Z7844 u123 123),Z3357,Z3357⟩⟩,⟨⟨(R u6 Z680 6),Z5236,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u96 Z1644 96),Z6783,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),(R Z7450 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3645⟩,⟨⟨(R Z984 u81 81),Z5526,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1859,Z7059,Z1859,Z1859⟩,⟨Z2769,(R (R Z7575 u21 21) u122 122),Z2769,Z2769⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨Z35,Z4762,Z35,Z35⟩,⟨Z1025,Z5702,Z1025,Z1025⟩,⟨Z1918,Z7102,Z1918,Z1918⟩,⟨Z2807,(R Z7616 u123 123),Z2807,Z2807⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z4938,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R u32 Z1218 32),Z6254,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2164,Z7220,Z2164,Z2164⟩,⟨(R u125 Z3134 125),(R Z7764 u123 123),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z556,Z5132,Z556,Z556⟩,⟨(R u32 Z1521 32),(R Z6594 u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u125 Z2341 125),(R (R Z7341 u21 21) u123 123),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3430⟩,⟨⟨Z761,Z5271,Z761,Z761⟩,⟨Z1750,(R Z6819 u21 21),Z1750,Z1750⟩,⟨(R u113 Z2613 113),Z7494,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1089 u81 81),Z5966,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1977,Z7133,Z1977,Z1977⟩,⟨Z2832,(R Z7652 u21 21),Z2832,Z2832⟩⟩,⟨⟨Z343,Z4998,Z343,Z343⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6334,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2205,(R Z7254 u122 122),Z2205,Z2205⟩,⟨(R Z3210 u122 122),Z7787,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z595,Z5167,Z595,Z595⟩,⟨(R u96 Z1560 96),(R Z6736 u21 21),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),(R Z7380 u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3491⟩,⟨⟨Z894,Z5306,Z894,Z894⟩,⟨Z1796,Z6850,Z1796,Z1796⟩,⟨Z2673,Z7531,Z2673,Z2673⟩,Z3824⟩⟩,⟨⟨⟨Z155,Z4863,Z155,Z155⟩,⟨(R Z1142 u70 70),Z6110,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z2024 u104 104),(R Z7155 u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2887 u104 104),(R (R Z7670 u21 21) u122 122),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z459,Z5060,Z459,Z459⟩,⟨(R u89 Z1389 89),Z6418,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2253 48),Z7279,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3320,(R (R Z7815 u122 122) u123 123),Z3320,Z3320⟩⟩,⟨⟨Z646,Z5213,Z646,Z646⟩,⟨(R u96 Z1604 96),Z6760,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2435 112),(R Z7420 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3616⟩,⟨⟨Z936,Z5422,Z936,Z936⟩,⟨Z1827,(R Z6876 u123 123),Z1827,Z1827⟩,⟨(R u113 Z2726 113),(R Z7555 u123 123),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3876⟩⟩,⟨⟨⟨Z193,Z4916,Z193,Z193⟩,⟨Z1187,Z6178,Z1187,Z1187⟩,⟨(R u57 Z2095 57),(R Z7186 u123 123),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3005,Z7737,Z3005,Z3005⟩⟩,⟨⟨(R Z508 u73 73),Z5085,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1456 96),(R (R Z6481 u21 21) u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2313,Z7316,Z2313,Z2313⟩,Z3378⟩,⟨⟨(R Z718 u70 70),Z5252,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1649 96),Z6788,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2506 113),(R Z7458 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3656⟩,⟨⟨Z989,Z5548,Z989,Z989⟩,⟨(R Z1867 u104 104),(R Z7065 u122 122),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2774,Z7590,Z2774,Z2774⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,Z5744,Z1031,Z1031⟩,⟨Z1924,(R Z7109 u21 21),Z1924,Z1924⟩,⟨Z2817,(R Z7624 u122 122),Z2817,Z2817⟩⟩,⟨⟨Z308,Z4943,Z308,Z308⟩,⟨(R u96 Z1232 96),(R Z6282 u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2171,(R Z7229 u21 21),Z2171,Z2171⟩,⟨(R u125 (R Z3152 u121 121) 125),Z7771,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨(R Z560 u73 73),Z5140,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1532 32),Z6614,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R Z7359 u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3436⟩,⟨⟨Z774,Z5279,Z774,Z774⟩,⟨Z1756,(R Z6823 u21 21),Z1756,Z1756⟩,⟨Z2628,(R Z7503 u21 21),Z2628,Z2628⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4807,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1094 u81 81),(R Z5982 u21 21),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1996,Z7138,Z1996,Z1996⟩,⟨Z2836,(R Z7656 u21 21),Z2836,Z2836⟩⟩,⟨⟨Z349,Z5012,Z349,Z349⟩,⟨Z1327,(R Z6354 u21 21),Z1327,Z1327⟩,⟨Z2224,Z7260,Z2224,Z2224⟩,⟨(R u125 Z3252 125),Z7797,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z614,Z5184,Z614,Z614⟩,⟨(R u32 Z1574 32),Z6742,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),Z7388,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3500⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5353,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1801,Z6856,Z1801,Z1801⟩,⟨Z2678,(R Z7536 u122 122),Z2678,Z2678⟩,Z3829⟩⟩,⟨⟨⟨Z160,Z4870,Z160,Z160⟩,⟨(R Z1146 u70 70),Z6130,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z2028 u104 104),(R Z7160 u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R (R Z7675 u21 21) u122 122),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z478,Z5064,Z478,Z478⟩,⟨(R Z1411 u123 123),Z6434,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u112 Z2273 112),(R Z7285 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3326,(R Z7821 u123 123),Z3326,Z3326⟩⟩,⟨⟨(R Z665 u73 73),Z5218,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1608 96),Z6769,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2458 48),(R Z7427 u21 21),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3620⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5464,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1844,Z7044,Z1844,Z1844⟩,⟨Z2750,(R Z7562 u123 123),Z2750,Z2750⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4921,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1192,Z6194,Z1192,Z1192⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7200 u123 123),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u57 Z3015 57),Z7742,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z518,Z5095,Z518,Z518⟩,⟨(R (R (R Z1488 u21 21) u25 25) u61 61),(R (R Z6488 u21 21) u123 123),(R (R (R Z1488 u21 21) u25 25) u61 61),(R (R (R Z1488 u21 21) u25 25) u61 61)⟩,⟨(R u125 Z2327 125),Z7323,(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3388⟩,⟨⟨(R Z723 u70 70),Z5257,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1655 96),(R Z6794 u21 21),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2516 113),Z7469,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3665⟩,⟨⟨Z993,Z5562,Z993,Z993⟩,⟨Z1873,Z7077,Z1873,Z1873⟩,⟨Z2778,Z7597,Z2778,Z2778⟩,Z4740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4751,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,Z5636,Z1017,Z1017⟩,⟨Z1899,Z7087,Z1899,Z1899⟩,⟨Z2783,Z7606,Z2783,Z2783⟩⟩,⟨⟨(R u6 Z260 6),Z4929,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1198,Z6214,Z1198,Z1198⟩,⟨Z2144,Z7207,Z2144,Z2144⟩,⟨Z3061,Z7749,Z3061,Z3061⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5107,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1504 89),(R Z6558 u122 122),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u125 Z2333 125),(R Z7334 u21 21),(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3412⟩,⟨⟨Z738,Z5262,Z738,Z738⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6803 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7481 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4784,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1041,Z5767,Z1041,Z1041⟩,⟨Z1955,(R Z7114 u21 21),Z1955,Z1955⟩,⟨Z2822,(R Z7644 u21 21),Z2822,Z2822⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4971,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),Z6310,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2185 u122 122),(R Z7234 u21 21),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3158,Z7777,Z3158,Z3158⟩⟩,⟨⟨Z567,Z5146,Z567,Z567⟩,⟨(R u96 Z1547 96),(R Z6646 u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),Z7371,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3446⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5289,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1762,Z6839,Z1762,Z1762⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7509 u21 21) u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4822,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u6 Z1114 6),Z6006,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z2015,Z7145,Z2015,Z2015⟩,⟨Z2841,(R Z7662 u21 21),Z2841,Z2841⟩⟩,⟨⟨(R u6 Z354 6),Z5029,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u89 Z1339 89),Z6378,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R Z2236 u123 123),(R Z7269 u122 122),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7803,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z622,Z5197,Z622,Z622⟩,⟨(R u32 Z1581 32),Z6748,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2428 112),Z7401,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3514⟩,⟨⟨Z926,Z5377,Z926,Z926⟩,⟨Z1814,Z6864,Z1814,Z1814⟩,⟨(R u113 Z2713 113),(R Z7543 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3859⟩⟩,⟨⟨⟨Z179,Z4904,Z179,Z179⟩,⟨Z1167,Z6146,Z1167,Z1167⟩,⟨(R u48 Z2045 48),(R Z7168 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2953 57),(R (R Z7682 u21 21) u122 122),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z497,Z5069,Z497,Z497⟩,⟨(R u96 Z1440 96),(R Z6462 u21 21),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),Z7302,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,Z7833,Z3339,Z3339⟩⟩,⟨⟨Z671,Z5229,Z671,Z671⟩,⟨(R u32 Z1636 32),Z6774,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2473 112),Z7444,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3641⟩,⟨⟨Z971,Z5490,Z971,Z971⟩,⟨Z1853,(R Z7051 u123 123),Z1853,Z1853⟩,⟨Z2763,(R Z7571 u21 21),Z2763,Z2763⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,Z5694,Z1022,Z1022⟩,⟨Z1906,(R Z7093 u123 123),Z1906,Z1906⟩,⟨Z2787,Z7613,Z2787,Z2787⟩⟩,⟨⟨(R u6 Z265 6),Z4933,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨(R u32 Z1203 32),Z6234,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2154,(R Z7215 u21 21),Z2154,Z2154⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7757 u123 123),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z545,Z5124,Z545,Z545⟩,⟨(R u125 (R u89 Z1510 89) 125),Z6578,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u125 Z2338 125),(R Z7338 u21 21),(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3420⟩,⟨⟨Z742,Z5266,Z742,Z742⟩,⟨(R (R Z1736 u33 33) u50 50),Z6811,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2602 113),Z7491,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4791,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z5907 u21 21),Z1077,Z1077⟩,⟨(R (R Z1973 u70 70) u104 104),Z7130,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2829,(R Z7648 u21 21),Z2829,Z2829⟩⟩,⟨⟨Z329,Z4989,Z329,Z329⟩,⟨(R u89 Z1281 89),Z6324,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2189,Z7249,Z2189,Z2189⟩,⟨Z3184,Z7782,Z3184,Z3184⟩⟩,⟨⟨Z591,Z5157,Z591,Z591⟩,⟨(R u96 Z1557 96),(R Z6694 u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),Z7377,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3467⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5303,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6846 u123 123),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2670,Z7527,Z2670,Z2670⟩,Z3816⟩⟩,⟨⟨⟨Z152,Z4859,Z152,Z152⟩,⟨Z1128,(R Z6022 u123 123),Z1128,Z1128⟩,⟨Z2020,Z7152,Z2020,Z2020⟩,⟨Z2867,(R Z7667 u21 21),Z2867,Z2867⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5057,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1379,(R Z6404 u21 21),Z1379,Z1379⟩,⟨(R Z2240 u123 123),Z7274,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7809 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5203,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z6754,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),Z7413,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3613⟩,⟨⟨(R Z932 u81 81),Z5381,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1819,(R Z6871 u122 122),Z1819,Z1819⟩,⟨(R u113 Z2720 113),(R Z7550 u123 123),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩⟩,⟨⟨⟨Z190,Z4911,Z190,Z190⟩,⟨Z1180,(R Z6162 u123 123),Z1180,Z1180⟩,⟨Z2084,Z7180,Z2084,Z2084⟩,⟨Z2965,Z7734,Z2965,Z2965⟩⟩,⟨⟨Z504,Z5077,Z504,Z504⟩,⟨(R u96 Z1450 96),(R Z6470 u21 21),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2292,Z7312,Z2292,Z2292⟩,Z3359⟩,⟨⟨Z694,Z5243,Z694,Z694⟩,⟨(R u96 Z1645 96),Z6784,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2480 112),(R Z7451 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3649⟩,⟨⟨(R Z985 u81 81),Z5531,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1860,Z7060,Z1860,Z1860⟩,⟨Z2770,(R (R Z7576 u21 21) u123 123),Z2770,Z2770⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4763,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1027,Z5720,Z1027,Z1027⟩,⟨Z1920,(R Z7104 u122 122),Z1920,Z1920⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7620 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z4940,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R u32 Z1219 32),Z6258,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2166,(R Z7224 u122 122),Z2166,Z2166⟩,⟨(R u125 Z3141 125),(R (R Z7766 u122 122) u123 123),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z557,Z5133,Z557,Z557⟩,⟨(R u32 Z1522 32),Z6602,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2343,Z7353,Z2343,Z2343⟩,Z3432⟩,⟨⟨Z771,Z5272,Z771,Z771⟩,⟨Z1752,(R Z6820 u21 21),Z1752,Z1752⟩,⟨(R u113 Z2614 113),(R Z7498 u122 122),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3759⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4803,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1090 u81 81),Z5970,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1989,(R Z7134 u122 122),Z1989,Z1989⟩,⟨Z2833,(R Z7653 u21 21),Z2833,Z2833⟩⟩,⟨⟨Z344,Z4999,Z344,Z344⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6338 u122 122),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2209,(R Z7255 u123 123),Z2209,Z2209⟩,⟨(R Z3234 u61 61),(R Z7788 u122 122),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z600,Z5173,Z600,Z600⟩,⟨(R u96 Z1561 96),Z6738,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2389 112),(R Z7381 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3495⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5330,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1797,Z6851,Z1797,Z1797⟩,⟨Z2675,Z7533,Z2675,Z2675⟩,Z3825⟩⟩,⟨⟨⟨Z156,Z4865,Z156,Z156⟩,⟨Z1143,Z6114,Z1143,Z1143⟩,⟨(R Z2025 u104 104),(R Z7156 u123 123),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2890 u104 104),(R (R Z7671 u21 21) u123 123),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z470,Z5061,Z470,Z470⟩,⟨(R u89 Z1397 89),Z6422,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2260 48),(R Z7280 u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3321,Z7818,Z3321,Z3321⟩⟩,⟨⟨Z652,Z5215,Z652,Z652⟩,⟨(R u96 Z1605 96),(R Z6761 u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2436 112),(R Z7421 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3617⟩,⟨⟨Z941,Z5434,Z941,Z941⟩,⟨Z1828,(R Z6879 u123 123),Z1828,Z1828⟩,⟨Z2734,(R Z7558 u122 122),Z2734,Z2734⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4917,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1189,Z6182,Z1189,Z1189⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7190 u21 21),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3006,(R Z7738 u122 122),Z3006,Z3006⟩⟩,⟨⟨(R Z509 u73 73),Z5091,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1457 96),(R (R Z6482 u21 21) u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2316 u61 61),(R Z7317 u122 122),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3380⟩,⟨⟨(R Z719 u70 70),Z5253,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1650 96),Z6789,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2507 113),(R Z7459 u123 123),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3660⟩,⟨⟨Z990,Z5551,Z990,Z990⟩,⟨(R Z1869 u104 104),(R Z7066 u123 123),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2775,Z7593,Z2775,Z2775⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4774,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1034,Z5745,Z1034,Z1034⟩,⟨Z1930,(R Z7110 u21 21),Z1930,Z1930⟩,⟨Z2818,(R Z7627 u122 122),Z2818,Z2818⟩⟩,⟨⟨Z309,Z4944,Z309,Z309⟩,⟨(R u96 Z1235 96),(R Z6286 u123 123),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2177,(R Z7230 u21 21),Z2177,Z2177⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7772,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R Z561 u73 73),Z5141,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1533 32),(R Z6618 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R Z7360 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3437⟩,⟨⟨Z775,Z5280,Z775,Z775⟩,⟨Z1757,(R Z6824 u21 21),Z1757,Z1757⟩,⟨Z2645,(R Z7504 u21 21),Z2645,Z2645⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z5990,Z1095,Z1095⟩,⟨Z1998,Z7139,Z1998,Z1998⟩,⟨Z2837,(R (R Z7657 u21 21) u122 122),Z2837,Z2837⟩⟩,⟨⟨Z350,Z5014,Z350,Z350⟩,⟨(R Z1330 u25 25),Z6362,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2226,(R Z7262 u122 122),Z2226,Z2226⟩,⟨(R Z3262 u123 123),Z7798,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z616,Z5185,Z616,Z616⟩,⟨(R u32 Z1575 32),Z6743,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),(R Z7389 u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3501⟩,⟨⟨Z920,Z5355,Z920,Z920⟩,⟨Z1808,Z6857,Z1808,Z1808⟩,⟨Z2679,(R Z7537 u123 123),Z2679,Z2679⟩,Z3830⟩⟩,⟨⟨⟨Z161,Z4877,Z161,Z161⟩,⟨(R Z1147 u70 70),Z6132,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u48 Z2035 48),(R Z7161 u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z7676 u21 21) u123 123),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R Z480 u9 9),Z5065,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1419 32),(R Z6438 u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R Z7287 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3327,(R Z7824 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R Z666 u73 73),Z5223,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1627 32),Z6770,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2462 48),(R Z7428 u21 21),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3632⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5473,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1846,Z7045,Z1846,Z1846⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7564 u122 122) u123 123),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4922,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1193,Z6198,Z1193,Z1193⟩,⟨(R (R Z2134 u73 73) u121 121),Z7202,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3018,Z7743,Z3018,Z3018⟩⟩,⟨⟨Z519,Z5097,Z519,Z519⟩,⟨(R u89 Z1497 89),Z6534,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2328,Z7324,Z2328,Z2328⟩,Z3394⟩,⟨⟨Z724,Z5258,Z724,Z724⟩,⟨(R u96 Z1658 96),Z6796,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7471 u122 122),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3668⟩,⟨⟨Z999,Z5563,Z999,Z999⟩,⟨(R (R Z1893 u5 5) u33 33),Z7078,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2779,Z7598,Z2779,Z2779⟩,Z4742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,Z5643,Z1018,Z1018⟩,⟨Z1900,Z7088,Z1900,Z1900⟩,⟨Z2784,Z7608,Z2784,Z2784⟩⟩,⟨⟨(R u6 Z261 6),Z4930,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1199,Z6218,Z1199,Z1199⟩,⟨Z2145,Z7209,Z2145,Z2145⟩,⟨Z3078,(R Z7751 u122 122),Z3078,Z3078⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5110,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u125 (R u89 Z1505 89) 125),(R Z6562 u123 123),(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨Z2334,(R Z7335 u21 21),Z2334,Z2334⟩,Z3413⟩,⟨⟨Z739,Z5263,Z739,Z739⟩,⟨Z1712,(R Z6804 u123 123),Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R Z7484 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4785,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,Z5811,Z1070,Z1070⟩,⟨Z1956,(R (R Z7115 u21 21) u122 122),Z1956,Z1956⟩,⟨Z2823,(R Z7645 u21 21),Z2823,Z2823⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4973,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),Z6314,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2186 u122 122),(R (R Z7235 u21 21) u122 122),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3176,Z7778,Z3176,Z3176⟩⟩,⟨⟨Z579,Z5147,Z579,Z579⟩,⟨(R u96 Z1548 96),Z6658,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),Z7372,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3451⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5290,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1763,Z6840,Z1763,Z1763⟩,⟨Z2661,(R (R Z7510 u21 21) u123 123),Z2661,Z2661⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4839,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1122,Z6010,Z1122,Z1122⟩,⟨Z2016,Z7146,Z2016,Z2016⟩,⟨Z2864,(R Z7663 u21 21),Z2864,Z2864⟩⟩,⟨⟨(R u6 Z365 6),Z5030,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R u89 Z1341 89),(R Z6390 u122 122),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2237,(R Z7270 u123 123),Z2237,Z2237⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7804,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z628,Z5198,Z628,Z628⟩,⟨(R u32 Z1582 32),Z6750,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2429 112),Z7404,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3542⟩,⟨⟨Z927,Z5378,Z927,Z927⟩,⟨Z1815,(R Z6866 u122 122),Z1815,Z1815⟩,⟨(R u113 Z2714 113),(R Z7544 u123 123),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3861⟩⟩,⟨⟨⟨Z180,Z4905,Z180,Z180⟩,⟨Z1173,Z6150,Z1173,Z1173⟩,⟨(R u48 Z2048 48),(R (R Z7170 u122 122) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 Z2956 57),(R (R Z7683 u21 21) u123 123),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z501,Z5070,Z501,Z501⟩,⟨(R u96 Z1444 96),(R Z6465 u21 21),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),Z7303,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3351,(R Z7834 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u6 Z676 6),Z5230,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u32 Z1642 32),(R Z6777 u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2475 112),Z7446,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3642⟩,⟨⟨Z980,Z5522,Z980,Z980⟩,⟨Z1854,(R Z7056 u21 21),Z1854,Z1854⟩,⟨Z2764,(R Z7573 u21 21),Z2764,Z2764⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5695,Z1023,Z1023⟩,⟨Z1911,Z7097,Z1911,Z1911⟩,⟨Z2795,Z7614,Z2795,Z2795⟩⟩,⟨⟨(R u6 Z267 6),Z4936,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u32 Z1209 32),Z6238,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2156,Z7217,Z2156,Z2156⟩,⟨(R Z3103 u123 123),(R Z7760 u122 122),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z548,Z5125,Z548,Z548⟩,⟨(R u125 (R u89 Z1511 89) 125),Z6586,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨Z2339,(R Z7339 u21 21),Z2339,Z2339⟩,Z3424⟩,⟨⟨Z747,Z5267,Z747,Z747⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6815 u122 122),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2604 113),Z7492,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4792,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5958,Z1082,Z1082⟩,⟨(R (R Z1974 u70 70) u104 104),Z7131,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2830,(R (R Z7649 u21 21) u122 122),Z2830,Z2830⟩⟩,⟨⟨Z330,Z4992,Z330,Z330⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6326,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2203,Z7250,Z2203,Z2203⟩,⟨(R u125 Z3192 125),Z7783,(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨Z593,Z5158,Z593,Z593⟩,⟨(R u96 Z1558 96),(R (R Z6702 u122 122) u123 123),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),Z7378,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3488⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5304,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6848,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2671,(R Z7528 u122 122),Z2671,Z2671⟩,Z3821⟩⟩,⟨⟨⟨Z153,Z4860,Z153,Z153⟩,⟨Z1134,Z6102,Z1134,Z1134⟩,⟨Z2021,Z7153,Z2021,Z2021⟩,⟨Z2870,(R Z7668 u21 21),Z2870,Z2870⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z5058,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1380,Z6410,Z1380,Z1380⟩,⟨(R Z2241 u123 123),(R Z7275 u122 122),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3317,(R Z7812 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5206,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z6756,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2433 112),Z7414,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3614⟩,⟨⟨(R Z933 u81 81),Z5395,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1821,(R Z6872 u123 123),Z1821,Z1821⟩,⟨(R u125 (R u113 Z2724 113) 125),Z7553,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,Z3874⟩⟩,⟨⟨⟨Z191,Z4912,Z191,Z191⟩,⟨Z1181,Z6170,Z1181,Z1181⟩,⟨(R u57 Z2086 57),Z7181,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3000 57),Z7735,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z506 u73 73),Z5078,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1451 96),(R Z6474 u21 21),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,Z7313,Z2295,Z2295⟩,Z3372⟩,⟨⟨Z704,Z5247,Z704,Z704⟩,⟨(R u96 Z1646 96),Z6786,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),Z7455,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3651⟩,⟨⟨(R Z986 u81 81),Z5537,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1865 u104 104),Z7061,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2771,Z7588,Z2771,Z2771⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4768,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,Z5727,Z1028,Z1028⟩,⟨Z1922,(R Z7105 u123 123),Z1922,Z1922⟩,⟨(R Z2812 u51 51),(R Z7621 u123 123),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z4941,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u32 Z1221 32),Z6262,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2167,(R Z7225 u123 123),Z2167,Z2167⟩,⟨(R u125 Z3147 125),Z7769,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z558,Z5138,Z558,Z558⟩,⟨(R u32 Z1523 32),Z6606,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),Z7354,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3433⟩,⟨⟨Z772,Z5274,Z772,Z772⟩,⟨Z1754,(R Z6821 u21 21),Z1754,Z1754⟩,⟨(R u113 Z2617 113),(R Z7499 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4805,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1091 u81 81),Z5974,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1990,(R Z7135 u123 123),Z1990,Z1990⟩,⟨Z2834,(R Z7654 u21 21),Z2834,Z2834⟩⟩,⟨⟨Z347,Z5001,Z347,Z347⟩,⟨Z1307,(R Z6342 u123 123),Z1307,Z1307⟩,⟨Z2217,Z7257,Z2217,Z2217⟩,⟨(R Z3235 u61 61),(R Z7792 u123 123),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z612,Z5178,Z612,Z612⟩,⟨Z1570,Z6740,Z1570,Z1570⟩,⟨(R u112 Z2390 112),(R Z7385 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3496⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5332,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1798,Z6852,Z1798,Z1798⟩,⟨Z2676,Z7534,Z2676,Z2676⟩,Z3826⟩⟩,⟨⟨⟨Z158,Z4868,Z158,Z158⟩,⟨(R Z1144 u70 70),Z6118,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z2026 u104 104),Z7158,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2891 u104 104),(R Z7673 u21 21),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z472,Z5062,Z472,Z472⟩,⟨(R u89 Z1398 89),Z6426,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2261 48),(R Z7281 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3323,Z7819,Z3323,Z3323⟩⟩,⟨⟨Z659,Z5216,Z659,Z659⟩,⟨(R u96 Z1606 96),(R Z6762 u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2437 112),(R Z7424 u21 21),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3618⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5436,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1834,(R Z7041 u21 21),Z1834,Z1834⟩,⟨Z2748,(R Z7559 u123 123),Z2748,Z2748⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4918,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,(R Z6186 u21 21),Z1190,Z1190⟩,⟨Z2110,Z7192,Z2110,Z2110⟩,⟨Z3009,(R Z7739 u123 123),Z3009,Z3009⟩⟩,⟨⟨(R Z510 u73 73),Z5092,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1458 96),(R (R Z6484 u21 21) u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2318 u61 61),(R Z7318 u123 123),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3384⟩,⟨⟨Z720,Z5254,Z720,Z720⟩,⟨(R u96 Z1652 96),(R Z6790 u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2509 113),(R Z7465 u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3661⟩,⟨⟨Z991,Z5560,Z991,Z991⟩,⟨(R Z1870 u104 104),Z7069,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2776,(R Z7594 u122 122),Z2776,Z2776⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4775,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1036,Z5746,Z1036,Z1036⟩,⟨(R u6 Z1931 6),(R Z7111 u21 21),(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨Z2819,(R Z7628 u123 123),Z2819,Z2819⟩⟩,⟨⟨Z310,Z4946,Z310,Z310⟩,⟨(R u96 Z1236 96),Z6294,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2180,(R Z7231 u21 21),Z2180,Z2180⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7773 u122 122),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R Z562 u73 73),Z5143,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1534 32),(R Z6622 u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),(R Z7367 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3439⟩,⟨⟨Z777,Z5286,Z777,Z777⟩,⟨Z1759,(R Z6825 u21 21),Z1759,Z1759⟩,⟨Z2646,(R Z7505 u21 21),Z2646,Z2646⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4817,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u6 Z1107 6),Z5994,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z1999,Z7140,Z1999,Z1999⟩,⟨Z2838,(R (R Z7658 u21 21) u123 123),Z2838,Z2838⟩⟩,⟨⟨Z351,Z5015,Z351,Z351⟩,⟨(R u89 Z1335 89),Z6366,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2228,(R Z7263 u123 123),Z2228,Z2228⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7799,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z617,Z5186,Z617,Z617⟩,⟨(R u32 Z1576 32),Z6744,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),(R Z7390 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3505⟩,⟨⟨Z921,Z5357,Z921,Z921⟩,⟨Z1811,Z6859,Z1811,Z1811⟩,⟨Z2680,Z7540,Z2680,Z2680⟩,Z3831⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4878,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1148,Z6134,Z1148,Z1148⟩,⟨(R u48 Z2038 48),(R Z7164 u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7678 u21 21),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z481 u9 9),Z5066,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1430 32),(R Z6442 u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),(R Z7288 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3328,(R Z7825 u123 123),Z3328,Z3328⟩⟩,⟨⟨(R Z667 u73 73),Z5224,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1628 32),Z6771,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2468 48),(R Z7430 u21 21),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3633⟩,⟨⟨Z967,Z5474,Z967,Z967⟩,⟨Z1847,Z7046,Z1847,Z1847⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7568 u21 21),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4923,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1195,Z6202,Z1195,Z1195⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7203 u21 21),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3054,(R Z7745 u122 122),Z3054,Z3054⟩⟩,⟨⟨Z522,Z5100,Z522,Z522⟩,⟨(R u89 Z1498 89),Z6538,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u125 Z2329 125),Z7325,(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3395⟩,⟨⟨Z735,Z5259,Z735,Z735⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6797,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7472 u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3670⟩,⟨⟨Z1005,Z5564,Z1005,Z1005⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7080 u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2780,Z7601,Z2780,Z2780⟩,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,Z5658,Z1019,Z1019⟩,⟨Z1901,Z7091,Z1901,Z1901⟩,⟨Z2785,(R Z7609 u122 122),Z2785,Z2785⟩⟩,⟨⟨(R u6 Z262 6),Z4931,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1200,(R Z6222 u122 122),Z1200,Z1200⟩,⟨Z2146,(R Z7212 u122 122),Z2146,Z2146⟩,⟨(R (R Z3099 u122 122) u123 123),(R Z7752 u123 123),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5116,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u125 Z1507 125),Z6570,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨(R u125 Z2335 125),(R Z7336 u21 21),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3415⟩,⟨⟨Z740,Z5264,Z740,Z740⟩,⟨(R Z1734 u33 33),Z6808,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2558 113),(R (R Z7486 u122 122) u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4788,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1071,Z5883,Z1071,Z1071⟩,⟨Z1958,(R (R Z7116 u21 21) u123 123),Z1958,Z1958⟩,⟨Z2827,(R Z7646 u21 21),Z2827,Z2827⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4984,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z6318,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2187 u122 122),(R (R Z7236 u21 21) u123 123),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3181 u61 61),(R Z7779 u122 122),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z588,Z5148,Z588,Z588⟩,⟨(R u96 Z1549 96),(R Z6662 u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),(R Z7374 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3460⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5299,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z6841,Z1765,Z1765⟩,⟨Z2664,Z7522,Z2664,Z2664⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1125,Z6014,Z1125,Z1125⟩,⟨Z2017,(R Z7149 u122 122),Z2017,Z2017⟩,⟨Z2865,(R (R Z7664 u21 21) u122 122),Z2865,Z2865⟩⟩,⟨⟨Z378,Z5043,Z378,Z378⟩,⟨(R Z1359 u122 122),(R Z6394 u123 123),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R Z2238 u123 123),Z7272,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7805 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z634,Z5200,Z634,Z634⟩,⟨(R u96 Z1599 96),Z6751,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2430 112),(R Z7408 u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3568⟩,⟨⟨(R Z930 u81 81),Z5379,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1817,(R Z6867 u123 123),Z1817,Z1817⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7548,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,Z3863⟩⟩,⟨⟨⟨Z188,Z4906,Z188,Z188⟩,⟨Z1175,Z6154,Z1175,Z1175⟩,⟨(R u48 Z2050 48),(R Z7176 u21 21),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,(R (R (R Z7685 u21 21) u122 122) u123 123),Z2958,Z2958⟩⟩,⟨⟨Z502,Z5071,Z502,Z502⟩,⟨(R u96 Z1445 96),(R Z6466 u21 21),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),(R Z7308 u21 21),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3352,(R Z7837 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u6 Z679 6),Z5231,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u96 Z1643 96),(R Z6781 u21 21),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),Z7449,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3644⟩,⟨⟨(R Z983 u81 81),Z5524,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1858,Z7058,Z1858,Z1858⟩,⟨Z2768,(R Z7574 u21 21),Z2768,Z2768⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4761,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1024,Z5697,Z1024,Z1024⟩,⟨Z1912,Z7099,Z1912,Z1912⟩,⟨Z2796,(R Z7615 u122 122),Z2796,Z2796⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z4937,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨(R u32 Z1215 32),(R Z6246 u21 21),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2159,Z7219,Z2159,Z2159⟩,⟨(R Z3104 u122 122),(R Z7763 u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z555,Z5127,Z555,Z555⟩,⟨(R u125 Z1512 125),(R Z6590 u122 122),(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u125 Z2340 125),(R (R Z7340 u21 21) u122 122),(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3427⟩,⟨⟨Z749,Z5269,Z749,Z749⟩,⟨Z1749,(R Z6816 u123 123),Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z7493,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1083,Z5962,Z1083,Z1083⟩,⟨(R (R Z1976 u70 70) u104 104),Z7132,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2831,(R (R Z7650 u21 21) u123 123),Z2831,Z2831⟩⟩,⟨⟨Z342,Z4996,Z342,Z342⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6330,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2204,Z7252,Z2204,Z2204⟩,⟨(R u125 Z3193 125),(R Z7784 u122 122),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z594,Z5160,Z594,Z594⟩,⟨(R u96 Z1559 96),Z6731,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),Z7379,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3489⟩,⟨⟨Z883,Z5305,Z883,Z883⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6849,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2672,(R Z7529 u123 123),Z2672,Z2672⟩,Z3823⟩⟩,⟨⟨⟨Z154,Z4862,Z154,Z154⟩,⟨Z1139,Z6106,Z1139,Z1139⟩,⟨Z2022,Z7154,Z2022,Z2022⟩,⟨Z2873,(R Z7669 u21 21),Z2873,Z2873⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z5059,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u89 Z1388 89),Z6414,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2247 48),(R Z7276 u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3319,(R Z7813 u123 123),Z3319,Z3319⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5211,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z6757,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),Z7419,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3615⟩,⟨⟨(R Z934 u81 81),Z5409,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1822,(R Z6875 u122 122),Z1822,Z1822⟩,⟨(R u125 (R u113 Z2725 113) 125),(R Z7554 u122 122),(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩,Z3875⟩⟩,⟨⟨⟨Z192,Z4915,Z192,Z192⟩,⟨Z1186,Z6174,Z1186,Z1186⟩,⟨(R u57 Z2089 57),(R Z7185 u122 122),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3003 57),Z7736,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z507 u73 73),Z5083,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1452 96),(R Z6478 u21 21),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2310,Z7315,Z2310,Z2310⟩,Z3375⟩,⟨⟨Z716,Z5248,Z716,Z716⟩,⟨(R u96 Z1648 96),Z6787,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 (R Z2487 u104 104) 112),Z7456,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,Z3654⟩,⟨⟨(R Z988 u81 81),Z5543,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1866 u104 104),Z7062,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2772,Z7589,Z2772,Z2772⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4769,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,Z5743,Z1029,Z1029⟩,⟨Z1923,(R Z7108 u21 21),Z1923,Z1923⟩,⟨(R (R Z2813 u51 51) u53 53),Z7623,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z300,Z4942,Z300,Z300⟩,⟨(R u96 Z1229 96),Z6266,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2169,(R Z7228 u21 21),Z2169,Z2169⟩,⟨(R u125 Z3151 125),Z7770,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨(R Z559 u73 73),Z5139,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1530 32),Z6610,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2350 48),Z7355,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3434⟩,⟨⟨Z773,Z5277,Z773,Z773⟩,⟨Z1755,(R Z6822 u21 21),Z1755,Z1755⟩,⟨(R Z2626 u123 123),(R Z7502 u21 21),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4806,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1093 u81 81),Z5978,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1993,Z7137,Z1993,Z1993⟩,⟨Z2835,(R Z7655 u21 21),Z2835,Z2835⟩⟩,⟨⟨Z348,Z5007,Z348,Z348⟩,⟨Z1321,Z6350,Z1321,Z1321⟩,⟨Z2219,Z7258,Z2219,Z2219⟩,⟨(R u125 Z3251 125),(R (R Z7794 u122 122) u123 123),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z613,Z5183,Z613,Z613⟩,⟨(R u32 Z1573 32),Z6741,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),(R Z7386 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3498⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5338,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1799,(R Z6853 u122 122),Z1799,Z1799⟩,⟨Z2677,Z7535,Z2677,Z2677⟩,Z3827⟩⟩,⟨⟨⟨Z159,Z4869,Z159,Z159⟩,⟨(R Z1145 u70 70),(R Z6122 u21 21),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z2027 u104 104),Z7159,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2892 u104 104),(R Z7674 u21 21),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z475,Z5063,Z475,Z475⟩,⟨(R u89 Z1400 89),Z6430,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2269 112),(R Z7284 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3325,(R Z7820 u122 122),Z3325,Z3325⟩⟩,⟨⟨Z664,Z5217,Z664,Z664⟩,⟨(R u96 Z1607 96),Z6764,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2456 48),(R Z7425 u21 21),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3619⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5459,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1843,Z7043,Z1843,Z1843⟩,⟨Z2749,(R Z7561 u122 122),Z2749,Z2749⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4920,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1191,(R Z6188 u21 21),Z1191,Z1191⟩,⟨(R Z2130 u121 121),(R Z7199 u122 122),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u57 Z3012 57),Z7741,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z512,Z5094,Z512,Z512⟩,⟨Z1466,(R (R Z6486 u21 21) u123 123),Z1466,Z1466⟩,⟨Z2326,Z7322,Z2326,Z2326⟩,Z3385⟩,⟨⟨(R Z721 u70 70),Z5255,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1653 96),(R Z6791 u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2511 113),(R Z7466 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3663⟩,⟨⟨Z992,Z5561,Z992,Z992⟩,⟨Z1871,Z7072,Z1871,Z1871⟩,⟨Z2777,(R Z7595 u123 123),Z2777,Z2777⟩,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4778,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1037,Z5762,Z1037,Z1037⟩,⟨(R u6 Z1934 6),(R Z7112 u21 21),(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2820,(R (R Z7630 u122 122) u123 123),Z2820,Z2820⟩⟩,⟨⟨Z320,Z4957,Z320,Z320⟩,⟨(R u96 Z1238 96),Z6298,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2183 u122 122),(R Z7232 u21 21),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z7774 u123 123),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R Z564 u73 73),Z5144,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1535 32),Z6630,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),(R Z7368 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3441⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5287,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1760,(R (R Z6826 u21 21) u122 122),Z1760,Z1760⟩,⟨Z2647,(R Z7506 u21 21),Z2647,Z2647⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u6 Z1112 6),Z5998,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z2002,(R Z7142 u122 122),Z2002,Z2002⟩,⟨Z2839,(R Z7660 u21 21),Z2839,Z2839⟩⟩,⟨⟨Z352,Z5016,Z352,Z352⟩,⟨(R u89 Z1336 89),Z6370,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2230,Z7265,Z2230,Z2230⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7800 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z618,Z5194,Z618,Z618⟩,⟨(R u32 Z1578 32),(R Z6745 u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),(R Z7393 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3506⟩,⟨⟨Z922,Z5373,Z922,Z922⟩,⟨Z1812,(R Z6860 u122 122),Z1812,Z1812⟩,⟨(R u113 Z2708 113),Z7541,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3832⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4880,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1154,Z6138,Z1154,Z1154⟩,⟨(R u48 Z2039 48),(R Z7165 u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2950 57),(R (R Z7679 u21 21) u122 122),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z483 u9 9),Z5067,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1431 32),(R Z6454 u21 21),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),(R (R Z7290 u122 122) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,(R Z7827 u122 122),Z3335,Z3335⟩⟩,⟨⟨(R Z669 u73 73),Z5225,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1629 32),Z6772,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),(R (R Z7431 u21 21) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3635⟩,⟨⟨Z969,Z5479,Z969,Z969⟩,⟨Z1848,Z7049,Z1848,Z1848⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7569 u21 21),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3886⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4926,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1196,Z6206,Z1196,Z1196⟩,⟨Z2136,Z7205,Z2136,Z2136⟩,⟨Z3055,(R Z7746 u123 123),Z3055,Z3055⟩⟩,⟨⟨Z531,Z5104,Z531,Z531⟩,⟨(R u125 (R u89 Z1499 89) 125),Z6542,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u125 Z2331 125),(R Z7330 u123 123),(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3397⟩,⟨⟨Z736,Z5260,Z736,Z736⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6798,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7476 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩,⟨⟨Z1015,Z5565,Z1015,Z1015⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7083 u21 21),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2781,(R Z7602 u122 122),Z2781,Z2781⟩,Z4744⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30389 ok30389)
