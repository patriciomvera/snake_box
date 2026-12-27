import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s33458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 57349) (lf 57349)) (node (lf 11342766215) (lf 9150449844055423057960) (lf 11342766215) (lf 11342766215)) (node (lf 110514274869385) (lf 1071946878650048548) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943843) (lf 8781388847497343172622) (lf 16040943843) (lf 16040943843))) (node (node (lf 40134926082057) (lf 3309929) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226767) (lf 1135002771931267118) (lf 12819226767) (lf 12819226767)) (node (lf 16174915785) (lf 6051162634893771505672) (lf 16174915785) (lf 16174915785)) (node (lf 2105585) (lf 8117459186528457113620) (lf 2105585) (lf 2105585))) (node (node (lf 14429659287) (lf 1116999921515298860) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 1144040757645852768) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 8707745983091911983112) (lf 6376087579) (lf 6376087579)) (node (lf 17114816747) (lf 882795693897973796) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 8412417942723020161048) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 882803942651101196) (lf 8523341883) (lf 8523341883)) (node (lf 57731139264581) (lf 8781388846397831544844) (lf 57731139264581) (lf 57731139264581)) (node (lf 70926889525345) (lf 8781650085962545086532) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 9298185926231953539112) (lf 11342766217) (lf 11342766217)) (node (lf 876635) (lf 1153024867290767420) (lf 876635) (lf 876635)) (node (lf 110016824868412175078228012) (lf 9445615749340171108366) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112161729912964) (lf 3539315) (lf 112161729912964) (lf 112161729912964)) (node (lf 131954281660588) (lf 900825485033406528) (lf 131954281660588) (lf 131954281660588)) (node (lf 46734814781461) (lf 8117206978352254140424) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 9445804903823055896596) (lf 1859795) (lf 1859795))) (node (node (lf 1253527) (lf 107214866743354) (lf 1253527) (lf 1253527)) (node (lf 12819341499) (lf 9372063014101892137072) (lf 12819341499) (lf 12819341499)) (node (lf 68725718605909) (lf 8781650052977196253192) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224768189) (lf 8707863092075386617892) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10671595673) (lf 6862999529118679597084) (lf 10671595673) (lf 10671595673)) (node (lf 1441222253865320504) (lf 1153019920293822476) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1062975421309026468) (lf 9445615748240659480588) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 9482770506747171700928) (lf 1071965570348154950) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723149) (lf 9150395803058917769260) (lf 59927477723149) (lf 59927477723149)) (node (lf 5167947789) (lf 135802974437446) (lf 5167947789) (lf 5167947789)) (node (lf 69826438291503) (lf 1062927584633618446) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403094675) (lf 3178881) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 9372062987713613070400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 9445399573259522048008) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114357) (lf 7305793443383040573466) (lf 16712114357) (lf 16712114357))) (node (node (lf 837756402579759250) (lf 1135017070347386952) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738221977645) (lf 846775145363636232) (lf 35738221977645) (lf 35738221977645)) (node (lf 995415378645057692) (lf 639588119879991308) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 9445872513899808129212) (lf 8117459208518689669180) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368227) (lf 1116978477548699676) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1112496870032703508) (lf 1614019) (lf 1614019)) (node (lf 57731273498697) (lf 1062926485121990668) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326217) (lf 8781713150650979549278) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3195229) (lf 4764917767) (lf 4764917767)) (node (lf 15906218125) (lf 1035922479141093420) (lf 15906218125) (lf 15906218125)) (node (lf 7449731143) (lf 129754385449064) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762097385646) (lf 8117306064141126238228) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525703317) (lf 1144021518205829148) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123072213014) (lf 9371981927318366765128) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868617) (lf 738665112659066888) (lf 16711868617) (lf 16711868617)) (node (lf 13872528070710259515496) (lf 1071941381092343834) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361557) (lf 139646433230859) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472885) (lf 1062924286836965384) (lf 139101174472885) (lf 139101174472885)) (node (lf 1004422578034032798) (lf 6936669403027247153164) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 9445881518900173848766) (lf 1153024867290644540) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125906229469349) (lf 1080950779504492574) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 98416626303002) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 6051225688587089690638) (lf 66527500509225) (lf 66527500509225)) (lf 3277077)))) (node (node (node (node (lf 155655) (lf 3440943) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 8486403086197690269736) (lf 15503581351) (lf 15503581351)) (node (lf 1646789) (lf 1112496872717058108) (lf 1646789) (lf 1646789)) (node (lf 2056427) (lf 8117414147233648443406) (lf 2056427) (lf 2056427))) (node (node (lf 900803497552822404) (lf 3309933) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745468585) (lf 7084387492795500675124) (lf 11745468585) (lf 11745468585)) (node (lf 16107815116) (lf 8117197971152999383048) (lf 16107815116) (lf 16107815116)) (node (lf 111830139851395718072385586) (lf 8707854076080038838292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642887) (lf 1035935128356700206) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 1135043453861691488) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 8191246156226359771144) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034554964132026) (lf 8117459195324550135844) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10671579287) (lf 8486403077401597247512) (lf 10671579287) (lf 10671579287)) (node (lf 17114341567) (lf 990890333708189708) (lf 17114341567) (lf 17114341567)) (node (lf 57731139018789) (lf 8117414146134136815628) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926621089857) (lf 1153029265337155652) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 12416524425) (lf 9298194933431208296488) (lf 12416524425) (lf 12416524425)) (node (lf 1794253) (lf 999906881429028932) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 8707754993589701623822) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154370575) (lf 3424633) (lf 3154370575) (lf 3154370575)) (node (lf 434227) (lf 9371846814931498893376) (lf 434227) (lf 434227)) (node (lf 14832804051) (lf 8781289765007005958152) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 738675008263716890) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268876937) (lf 900827140743299136) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393243) (lf 806221308240166920) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767837) (lf 1152996279988322312) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 1071946878650482724) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105563720745112) (lf 8412580074508629049372) (lf 105563720745112) (lf 105563720745112)) (node (lf 17248559295) (lf 1112497969141694478) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 8707754992490189996044) (lf 1892455) (lf 1892455)) (node (lf 1157563659344281792) (lf 999920070535397468) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 1941677) (lf 8412553061706957799468) (lf 1941677) (lf 1941677)) (node (lf 1679557) (lf 1071965574978715718) (lf 1679557) (lf 1679557)) (node (lf 110621361578709332299202606) (lf 9445795893325266255886) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7748434236364146507923) (lf 107212585041944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1026930672914923592) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 7305604282303086018568) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547861) (lf 8781532969282489057306) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983952621714) (lf 1117009268907638868) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723839311917) (lf 1112496869227397128) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135028616360984732) (lf 5682263784414951669772) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 70927023726687) (lf 9445624781828193304636) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528357437477) (lf 9150611967044938924060) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 135799618994196) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 9445795892225754628108) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260685) (lf 1153051255569743976) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3162463) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 8855464070661142249516) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 135805658841192) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202605) (lf 9445471637450629873684) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822122132367603810436) (lf 107213658783784) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515671) (lf 9372081006510169096264) (lf 1515671) (lf 1515671)) (node (lf 16711852185) (lf 7231970428395444469768) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259417144) (lf 9445804907121590779930) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914386186389) (lf 1117018065000661092) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905906333) (lf 1112519958971924488) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329693) (lf 8191048000041778364428) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841393) (lf 8117459212916736180292) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6641602578041397330052) (lf 9150359772062875484200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 1071955127940530202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 8191048001141289992206) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490073)))) (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 57727112241161) (lf 9371846801737359360040) (lf 57727112241161) (lf 57727112241161)) (node (lf 647245) (lf 1112511166368432188) (lf 647245) (lf 647245)) (node (lf 59930565189677) (lf 8781496933888400261134) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 106507) (lf 3244399) (lf 106507) (lf 106507)) (node (lf 16174669993) (lf 1026919677798645812) (lf 16174669993) (lf 16174669993)) (node (lf 5839151123) (lf 8781280757807751200776) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 8707863083279293595668) (lf 2007251) (lf 2007251))) (node (node (lf 10330428896601853558792) (lf 963877534721294388) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622837) (lf 9150621013826612281444) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 9445624753240890982408) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492573) (lf 8781541981979301953572) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10671546511) (lf 8486258964412544385052) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 98415686778892) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 8781496932788888633356) (lf 130307497681061) (lf 130307497681061)) (node (lf 116061638510497148122693696) (lf 8191345269503022563398) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 128654538801314) (lf 9372080988917983051816) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925327) (lf 1062957276212330564) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 990869990327156750) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113260302033030) (lf 3539321) (lf 113260302033030) (lf 113260302033030)) (node (lf 1482931) (lf 1116998268757999680) (lf 1482931) (lf 1482931)) (node (lf 121510330785941) (lf 6936642379230459625480) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566565) (lf 7231970438291049119770) (lf 8389566565) (lf 8389566565))) (node (node (lf 1515673) (lf 1026927930309902400) (lf 1515673) (lf 1515673)) (node (lf 35738222026805) (lf 1112467182413004808) (lf 35738222026805) (lf 35738222026805)) (node (lf 105181121531399715726983244) (lf 5460875833932270125068) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224522429) (lf 9445804912619148918820) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12886196376) (lf 9150485866255372320796) (lf 12886196376) (lf 12886196376)) (node (lf 17248559293) (lf 1112511163281424398) (lf 17248559293) (lf 17248559293)) (node (lf 131407143297191) (lf 990868890815528972) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260675) (lf 1062970465587101788) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (node (lf 12684992653) (lf 8855301941074556616748) (lf 12684992653) (lf 12684992653)) (node (lf 14832738501) (lf 1071977664975962163) (lf 14832738501) (lf 14832738501)) (node (lf 132507192058031) (lf 7305604288900155785236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 1135014318682636312) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 1144024264971386952) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134423) (lf 8707556831907562078216) (lf 14430134423) (lf 14430134423)) (node (lf 1040503) (lf 9445624763136495632410) (lf 1040503) (lf 1040503))) (node (node (lf 51129237069845) (lf 1135024766928781398) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714830349899919687708) (lf 990890333439754248) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 69825498701911) (lf 7305577262904345001996) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985951) (lf 8781641074365243818044) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88255274414894044227608610) (lf 9150620974244193681436) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681079912863791333380) (lf 1071955127537877012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 6936642382528994508814) (lf 66528037642341) (lf 66528037642341)) (lf 3211535))) (node (node (node (lf 13355835527) (lf 3342687) (lf 13355835527) (lf 13355835527)) (node (lf 1564847) (lf 9150620983040286703660) (lf 1564847) (lf 1564847)) (node (lf 1695887) (lf 1071986465699643500) (lf 1695887) (lf 1695887)) (node (lf 16175194349) (lf 846758100785922068) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822230220957885309060) (lf 1116999921246863400) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466519) (lf 1080981565830070358) (lf 1466519) (lf 1466519)) (node (lf 136353804877976) (lf 846751503716155400) (lf 136353804877976) (lf 136353804877976)) (node (lf 8523849851) (lf 8191201135623248773156) (lf 8523849851) (lf 8523849851))) (node (node (lf 12684861589) (lf 1117019164512288870) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401632412) (lf 1112467182681440268) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 9445426597056309575692) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808609) (lf 9445624786226239815748) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8412526040113556504708) (lf 7084360464600666636328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1112496871106445348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 9445426598155821203470) (lf 7449976939) (lf 7449976939)) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440740) (lf 1134999473396383784) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 745551) (lf 1071960072789655603) (lf 745551) (lf 745551)) (node (lf 110016824881924623630630988) (lf 8191237152325639897102) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3020136461) (lf 3482023) (lf 3020136461) (lf 3020136461)) (node (lf 16174817453) (lf 9298185932829023305780) (lf 16174817453) (lf 16174817453)) (node (lf 14698569875) (lf 6051171642093026263048) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 1071938082557460500) (lf 2023603) (lf 2023603))) (node (node (lf 1261038683667218440) (lf 1116999922052169780) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622825) (lf 9372063007504822370404) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 8781641045777941495816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 8707854084876131860516) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14966841503) (lf 6641602571436743295004) (lf 14966841503) (lf 14966841503)) (node (lf 1441187619047702584) (lf 1071933684510515212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 130307497435301) (lf 8191237151226128269324) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304358969585) (lf 8707863110767084290118) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 7379508371979579588652) (lf 1417261) (lf 1417261)) (node (lf 1053962173398220994) (lf 1112519962998456388) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298240007368015970476) (lf 999877189581914126) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 18253725704) (lf 3416479) (lf 18253725704) (lf 18253725704)) (node (lf 1482805) (lf 9298185939426093072448) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 8191020976244990836744) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 846761399320805402) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590957988797898440714) (lf 1135014321366990912) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064504365) (lf 1112473779482869768) (lf 33539064504365) (lf 33539064504365)) (node (lf 105181121517887267174711324) (lf 7231763265011608305676) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139104127525053) (lf 882808888037507132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6644080675) (lf 9150539909450900865052) (lf 6644080675) (lf 6644080675)) (node (lf 17248559289) (lf 1112518859862933518) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365720617126) (lf 999876090070286348) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 9445804943405474496604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 9150485875051465343020) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 122057804021854) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762366017742) (lf 8781343814799604269076) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980840616371656237060) (lf 107212853477404) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516153) (lf 9371972920119112007752) (lf 516153) (lf 516153)) (node (lf 9076798001593970114710) (lf 7231862342004387381256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089207) (lf 999883786651680794) (lf 2089207) (lf 2089207))) (node (node (lf 33537050976269) (lf 131954482479200) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665309) (lf 1112511162878771208) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825364418591) (lf 8707529812508821061644) (lf 69825364418591) (lf 69825364418591)) (node (lf 140203773386943) (lf 8781650081564498575420) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905424130211) (lf 9298275991627431346204) (lf 125905424130211) (lf 125905424130211)) (node (lf 7822338331541218279556) (lf 1112492472388780058) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139051561) (lf 666610817155891214) (lf 57731139051561) (lf 57731139051561)) (lf 3457297))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 9372062976718496792620) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1153057310265835630) (lf 16040845519) (lf 16040845519)) (node (lf 1974511) (lf 8117450179329202356244) (lf 1974511) (lf 1974511))) (node (node (lf 5838659603) (lf 878307491996762156) (lf 5838659603) (lf 5838659603)) (node (lf 2023591) (lf 1135032458745249888) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 7305793433487435923464) (lf 6376104027) (lf 6376104027)) (node (lf 17114833147) (lf 9445579732637779984420) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832607389) (lf 1144046259834699888) (lf 14832607389) (lf 14832607389)) (node (lf 4362592303) (lf 1112473779751305228) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 8117306059743079727116) (lf 15772475619) (lf 15772475619)) (node (lf 70927023611969) (lf 8781641078763290329156) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6912548903) (lf 8412553059507934543912) (lf 6912548903) (lf 6912548903)) (node (lf 40136939708425) (lf 98417297391652) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 8117306060842591354894) (lf 16040960235) (lf 16040960235)) (lf 3457315))))) (node (node (node (node (node (lf 286725) (lf 3375401) (lf 286725) (lf 286725)) (node (lf 15503532199) (lf 9371810772940340330536) (lf 15503532199) (lf 15503532199)) (node (lf 1646791) (lf 1071955128611618852) (lf 1646791) (lf 1646791)) (node (lf 16846282987) (lf 9445471634152094990350) (lf 16846282987) (lf 16846282987))) (node (node (lf 79791760605869319544422404) (lf 3178861) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452239) (lf 8486529190285791756334) (lf 16040452239) (lf 16040452239)) (node (lf 131955221430472) (lf 6936606350433440595976) (lf 131955221430472) (lf 131955221430472)) (node (lf 1007733) (lf 8707754996888236507156) (lf 1007733) (lf 1007733))) (node (node (lf 10671546515) (lf 1135014320024813612) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 1117024657037197408) (lf 4362543145) (lf 4362543145)) (node (lf 6107586587) (lf 8781532959386884407304) (lf 6107586587) (lf 6107586587)) (node (lf 17114816731) (lf 8707745998485074772004) (lf 17114816731) (lf 17114816731))) (node (node (lf 17044242358287) (lf 8412471985918548705304) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341871) (lf 1112496869495832588) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971973) (lf 9445471633052583362572) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889525313) (lf 9445732872617296904260) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1597575) (lf 3178813) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 9371972902526925963304) (lf 12416524453) (lf 12416524453)) (node (lf 99740291233317385855844362) (lf 891820490371940420) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 110016824881924623227781164) (lf 8117459183229922230286) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 112161730035853) (lf 3252619) (lf 112161730035853) (lf 112161730035853)) (node (lf 131954281660584) (lf 8412616123096857378880) (lf 131954281660584) (lf 131954281660584)) (node (lf 64327672045637) (lf 8190993954647226564616) (lf 64327672045637) (lf 64327672045637)) (node (lf 1859763) (lf 7231862351899992031258) (lf 1859763) (lf 1859763))) (node (node (lf 10268876937) (lf 1116999922454822970) (lf 10268876937) (lf 10268876937)) (node (lf 105016045559963) (lf 9372081028500401651824) (lf 105016045559963) (lf 105016045559963)) (node (lf 51133398294557) (lf 9445732839631948070920) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 8781650068370359042084) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12953313437) (lf 7084360458003596869660) (lf 12953313437) (lf 12953313437)) (node (lf 1441222253865304120) (lf 1153057303689166860) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1099004218327990436) (lf 8117459182130410602508) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1157564759124410560) (lf 1153030364848783430) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 1417381) (lf 9297969755648862617644) (lf 1417381) (lf 1417381)) (node (lf 7315628109) (lf 1062958375723958342) (lf 7315628109) (lf 7315628109)) (node (lf 110621361578709332567834702) (lf 1071934784022577166) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161191059) (lf 3309953) (lf 14161191059) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 9371900862525073948744) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002017000365523092) (lf 6051225685288554807304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549861) (lf 8117450182627737239578) (lf 16980549861) (lf 16980549861))) (node (node (lf 981871590655615122) (lf 1144024269602144328) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738221977629) (lf 846751504722788360) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135028616763703452) (lf 8707502790911056789516) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9335178535360133824700) (lf 8191246184813662093372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1859747) (lf 1134992876326617116) (lf 1859747) (lf 1859747)) (node (lf 1630403) (lf 891811142442729492) (lf 1630403) (lf 1630403)) (node (lf 57731273498665) (lf 1071933684510949388) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178765) (lf 9445795937305731367006) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 1080958476085887020) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302181903) (lf 135805524607080) (lf 5302181903) (lf 5302181903)) (node (lf 9372022478413690945710) (lf 738671709728833556) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136316053) (lf 107212987695134) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515699) (lf 9150666034429723279432) (lf 1515699) (lf 1515699)) (node (lf 16711868569) (lf 8707601867903835865096) (lf 16711868569) (lf 16711868569)) (node (lf 113643749955258445950943288) (lf 1153006175592972314) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537361549) (lf 139646433230915) (lf 10537361549) (lf 10537361549)) (node (lf 103915996946589) (lf 1112518859460280328) (lf 103915996946589) (lf 103915996946589)) (node (lf 1144036915530088606) (lf 7231817308207136849932) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9408965512754617893054) (lf 8781713131959281877052) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905424130181) (lf 774711501327269928) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687899719) (lf 135800021647386) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205487820872) (lf 6936669404126758780942) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375385)))) (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (node (lf 15503515783) (lf 8855337967672552390696) (lf 15503515783) (lf 15503515783)) (node (lf 13490495625) (lf 891816092325429308) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 8191201123528620867598) (lf 1941613) (lf 1941613))) (node (node (lf 900812293645844612) (lf 3342701) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953444525) (lf 8412580087702768582708) (lf 12953444525) (lf 12953444525)) (node (lf 16107815112) (lf 8190984947447971807240) (lf 16107815112) (lf 16107815112)) (node (lf 2023669) (lf 8781641052375011262484) (lf 2023669) (lf 2023669))) (node (node (lf 7895918115861830975622) (lf 1135014320159031342) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 1144050653250650208) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 891787499989942280) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 8191246171619522560036) (lf 2072701) (lf 2072701))) (node (node (lf 10671579279) (lf 9298059816646293913624) (lf 10671579279) (lf 10671579279)) (node (lf 12819325103) (lf 1112510063635562508) (lf 12819325103) (lf 12819325103)) (node (lf 59930162274341) (lf 8191201122429109239820) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926620958785) (lf 8781713136357328388164) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 873787397950718084) (lf 3408193) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828755251310133384) (lf 9371981909726180720680) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925325) (lf 1112511166905303108) (lf 1925325) (lf 1925325)) (node (lf 132507057823917) (lf 8781541969884674048014) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81605370723245044522893318) (lf 3449251) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 483379) (lf 1026926274868412480) (lf 483379) (lf 483379)) (node (lf 14295916741) (lf 9445372551661757775880) (lf 14295916741) (lf 14295916741)) (node (lf 8121131109) (lf 8707601877799440515098) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393365) (lf 954870336271843392) (lf 12416393365) (lf 12416393365)) (node (lf 16845856923) (lf 630578722608611336) (lf 16845856923) (lf 16845856923)) (node (lf 68725987057741) (lf 8781713103371979554824) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719037) (lf 1153011673151111204) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10604478616) (lf 900805693824106524) (lf 10604478616) (lf 10604478616)) (node (lf 12953559225) (lf 990890333842407438) (lf 12953559225) (lf 12953559225)) (node (lf 61029942616163) (lf 8781541968785162420236) (lf 61029942616163) (lf 61029942616163)) (node (lf 3162371) (lf 8707863122861712195676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 12684992677) (lf 9297996777246626889772) (lf 12684992677) (lf 12684992677)) (node (lf 1810637) (lf 1153030368271532102) (lf 1810637) (lf 1810637)) (node (lf 110621361574202983892762670) (lf 9445804900524521013262) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1220629) (lf 1035935126880305176) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 1035937872303882312) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672278) (lf 8117261021547782684680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 8191246166121964421146) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286173) (lf 1135023667417153620) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 891811141637423112) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 8191345264005464424508) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528894308389) (lf 9298185919634883772444) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 1062947928283119636) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 9445804899425009385484) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293453) (lf 1153052355081388136) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3211615) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 9150611975841031946284) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695943) (lf 140749501890664) (lf 1695943) (lf 1695943)) (node (lf 70926084202601) (lf 7231970434992514236436) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822230220957885309074) (lf 1026927928699289640) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023609) (lf 1026937269984690260) (lf 2023609) (lf 2023609)) (node (lf 16711753881) (lf 7305757404690416893960) (lf 16711753881) (lf 16711753881)) (node (lf 16712114361) (lf 7231970443788607258660) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506572230805) (lf 1135032463510175844) (lf 121506572230805) (lf 121506572230805)) (node (lf 7084401006900703232156) (lf 1153019920025387016) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1585337444088922204) (lf 693631315408535564) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023841377) (lf 8191246189211708604484) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412526040113757855906) (lf 9371720700947792756776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 1112519960179884058) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487591464) (lf 693632414920163342) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522841)))) (node (node (node (node (lf 548899) (lf 3506485) (lf 548899) (lf 548899)) (node (lf 57728185999397) (lf 8412670153098246389800) (lf 57728185999397) (lf 57728185999397)) (node (lf 745549) (lf 103366106349628) (lf 745549) (lf 745549)) (node (lf 68726792478765) (lf 9445579720543152078862) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 122891) (lf 3285391) (lf 122891) (lf 122891)) (node (lf 16174817455) (lf 1144013269855109172) (lf 16174817455) (lf 16174817455)) (node (lf 14430150867) (lf 9445363544462503018504) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 8781650059574266019860) (lf 2007219) (lf 2007219))) (node (node (lf 1261021641035644936) (lf 107214464090164) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526441) (lf 9150666049822886068324) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 8191345235418162102280) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492541) (lf 9445624768634053771300) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14966579351) (lf 8855193845887406506012) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 135799082123276) (lf 17114325167) (lf 17114325167)) (node (lf 125909316706469) (lf 9445579719443640451084) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304359002361) (lf 8707854103567829532742) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 128655344124076) (lf 8412499018511429255212) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794243) (lf 1112518863486812228) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167116) (lf 8707854072781503954958) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113261375774854) (lf 3187075) (lf 113261375774854) (lf 113261375774854)) (node (lf 1532083) (lf 1135012667535917120) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 7231790284410349322248) (lf 14832804037) (lf 14832804037)) (node (lf 8389566549) (lf 7305757414586021543962) (lf 8389566549) (lf 8389566549))) (node (node (lf 85231410240267290920763402) (lf 1035935129564659776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738222026797) (lf 806225706286743560) (lf 35738222026797) (lf 35738222026797)) (node (lf 105180088500219139439820828) (lf 5682236762817187397644) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139104664527069) (lf 7305793462074738245692) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12886179992) (lf 9298059818845317169180) (lf 12886179992) (lf 12886179992)) (node (lf 17248559293) (lf 98415820996622) (lf 17248559293) (lf 17248559293)) (node (lf 1108016365720846534) (lf 8707854071681992327180) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3318163) (lf 1071977664976060508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (node (lf 15906349229) (lf 9298023798844391161900) (lf 15906349229) (lf 15906349229)) (node (lf 15906480325) (lf 1112519964609069148) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735759) (lf 8117261028144852451348) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83417800140907063963435012) (lf 878300893853155356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 8486529204579442917448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 8781343808202534502408) (lf 14967038151) (lf 14967038151)) (node (lf 974951) (lf 990876587396923418) (lf 974951) (lf 974951))) (node (node (lf 33537051025421) (lf 125357412614240) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714816837451367415836) (lf 990866692798906376) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690001951) (lf 8117234002149041668108) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887647) (lf 9445723861019995635772) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274378863047984037892) (lf 9150666010240467468316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 1112519959777230868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227497) (lf 7231790287708884205582) (lf 62129454227497) (lf 62129454227497)) (lf 3260687))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 1433743) (lf 9371981911925203976236) (lf 1433743) (lf 1433743)) (node (lf 14966972615) (lf 1112519965682810988) (lf 14966972615) (lf 14966972615)) (node (lf 16175194349) (lf 8707709960891962720276) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 1135014319756378152) (lf 1237015) (lf 1237015)) (node (lf 1564839) (lf 1035953265466703968) (lf 1564839) (lf 1564839)) (node (lf 136353804779672) (lf 8707709954294892953608) (lf 136353804779672) (lf 136353804779672)) (node (lf 8389615707) (lf 846766896878944292) (lf 8389615707) (lf 8389615707))) (node (node (lf 14832345237) (lf 1135033563021803622) (lf 14832345237) (lf 14832345237)) (node (lf 9298010295745849426076) (lf 806225706555179020) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023779) (lf 6936714439023520940044) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 8191345268403510935620) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8412526040113757855876) (lf 8412526037910170271784) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 891811143516471332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742819) (lf 6936714440123032567822) (lf 7315742819) (lf 7315742819)) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 89464347826474012186542088) (lf 8486529186987256873000) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 876623) (lf 1071960077420576828) (lf 876623) (lf 876623)) (node (lf 110016824881924623630630956) (lf 882783599270068238) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 81000834017453136196747268) (lf 3359091) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174817449) (lf 9371972909123995729972) (lf 16174817449) (lf 16174817449)) (node (lf 8043744303020015894674) (lf 6936615357632695353352) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 1153002877058088980) (lf 2056419) (lf 2056419))) (node (node (lf 1261038683667202056) (lf 1135014320561684532) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16711622809) (lf 9372081021903331885156) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 9445723832432693313544) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 8781641061171104284708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592731) (lf 6862963500321660567580) (lf 122608365592731) (lf 122608365592731)) (node (lf 11806492703664705601592) (lf 1071955127001006092) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134705543946405) (lf 882782499758440460) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304224751857) (lf 8781650087062056714310) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 810742497369554988) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 1153029268759904324) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 8707863079980758712334) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 9371972915721065496640) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295802005) (lf 666607518621007880) (lf 14295802005) (lf 14295802005)) (node (lf 16980582645) (lf 8707709964190497603610) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957989897410068490) (lf 1144021520621748288) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 33539064504349) (lf 806234502379896840) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715324264476) (lf 7305550241306580729868) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 9445872513900345131228) (lf 8707746011679214305340) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10699552943005363372067) (lf 1026906483659112476) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 2105537) (lf 1071955127135223822) (lf 2105537) (lf 2105537)) (node (lf 9076870067985174806694) (lf 8707863078881247084556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 1062971565098729566) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 15906218149) (lf 9298059827641410191404) (lf 15906218149) (lf 15906218149)) (node (lf 15906480269) (lf 135804585050206) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762366017710) (lf 9445426601454356086804) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626131) (lf 1080971123422527516) (lf 99516339626131) (lf 99516339626131)) (node (lf 466967) (lf 8855473093253559795784) (lf 466967) (lf 466967)) (node (lf 14430150857) (lf 7305649318299359805448) (lf 14430150857) (lf 14430150857)) (node (lf 2023655) (lf 8707863086577828479002) (lf 2023655) (lf 2023655))) (node (node (lf 51129237020685) (lf 136352529055840) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 98415418343432) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664121374) (lf 8781316788803793485836) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099734106334) (lf 9445732868219250393148) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229436579) (lf 9372062967922403770396) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 882803943590625306) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 8707529813608332689422) (lf 66528037642313) (lf 66528037642313)) (lf 3178773))) (node (node (node (lf 2751537157) (lf 3457381) (lf 2751537157) (lf 2751537157)) (node (lf 12819226767) (lf 9150422825756193669166) (lf 12819226767) (lf 12819226767)) (node (lf 14966972559) (lf 5239505895649074839560) (lf 14966972559) (lf 14966972559)) (node (lf 17248952557) (lf 882786897804951572) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838725143) (lf 107213927219244) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 1144039658134208608) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869907) (lf 8117450172732132589576) (lf 6241869907) (lf 6241869907)) (node (lf 16980599019) (lf 7305793448880598712356) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730837) (lf 1135043458626453624) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523358271) (lf 806234502648332300) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 8191093036038052151308) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590897) (lf 9445723865418042146884) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 6912598055) (lf 9297996775047603634216) (lf 6912598055) (lf 6912598055)) (node (lf 57729259986953) (lf 135800692736036) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726115) (lf 8191093037137563779086) (lf 15906726115) (lf 15906726115)) (lf 3195173))))) (node (node (node (node (node (lf 548869) (lf 3424553) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 900812290893873192) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 1153019921904435236) (lf 13490512009) (lf 13490512009)) (node (lf 1958123) (lf 7231970431693979353102) (lf 1958123) (lf 1958123))) (node (node (lf 110512261111941) (lf 3195245) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384938639) (lf 9150611976940543574062) (lf 131403384938639) (lf 131403384938639)) (node (lf 13826097352) (lf 7231754255613330292744) (lf 13826097352) (lf 13826097352)) (node (lf 958515) (lf 8781541973183208931348) (lf 958515) (lf 958515))) (node (node (lf 10671546503) (lf 878307492130979886) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 1135039055815114848) (lf 4362543129) (lf 4362543129)) (node (lf 8255135771) (lf 9445615746041636225032) (lf 8255135771) (lf 8255135771)) (node (lf 17114816699) (lf 8781532974780047196196) (lf 17114816699) (lf 17114816699))) (node (node (lf 34636696870927) (lf 900803494800850968) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575611) (lf 891811141905858572) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971941) (lf 7231970430594467725324) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889394241) (lf 1062957271447568452) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1335443) (lf 3309885) (lf 1335443) (lf 1335443)) (node (lf 11342749833) (lf 8855473075661373751336) (lf 11342749833) (lf 11342749833)) (node (lf 1695949) (lf 1112497972765573188) (lf 1695949) (lf 1695949)) (node (lf 132507057873125) (lf 8191246159524894654478) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 918828892453707908) (lf 3375481) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131954281644200) (lf 8486403099391829803072) (lf 131954281644200) (lf 131954281644200)) (node (lf 51132995510293) (lf 639585920856735752) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 7305649328194964455450) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 1135014320964337722) (lf 12416393365) (lf 12416393365)) (node (lf 12685107355) (lf 135805658841139) (lf 12685107355) (lf 12685107355)) (node (lf 68725718605853) (lf 1062924286098735112) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 9445732855025110859812) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12953313433) (lf 7379508363183486566428) (lf 12953313433) (lf 12953313433)) (node (lf 12953575613) (lf 1112492471583473678) (lf 12953575613) (lf 12953575613)) (node (lf 9003074083391570215076) (lf 8191246158425383026700) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1157564759124345024) (lf 9445795924111591833670) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 10000343173) (lf 10000343173)) (node (lf 1548461) (lf 9371756731943835041836) (lf 1548461) (lf 1548461)) (node (lf 6241755149) (lf 1112518863621029958) (lf 6241755149) (lf 6241755149)) (node (lf 110620845065368920025317422) (lf 1152999578523205646) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 878300893584719896) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 8486466154184659615816) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 6936669400828223897608) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 882790196339834906) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983952629915) (lf 116561319559252) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311925) (lf 1112492471180820488) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135028616763637916) (lf 8781289767206029213708) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9445872510601273245884) (lf 891816087292264508) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1351717) (lf 1144000075715575836) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 1112511163684077588) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 1152998479011577868) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195149) (lf 9445804944504986124382) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3293533) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 1116987273641721900) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 130849266532403) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 8707601874500905631764) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 1116999920575774750) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564857) (lf 9372026963314640552008) (lf 1564857) (lf 1564857)) (node (lf 16711852233) (lf 8781388844198808289288) (lf 16711852233) (lf 16711852233)) (node (lf 13872528070710259515448) (lf 8781713113267584204826) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12684861595) (lf 139651063988320) (lf 12684861595) (lf 12684861595)) (node (lf 139100905971885) (lf 1071931485487259656) (lf 139100905971885) (lf 139100905971885)) (node (lf 1144036915530023070) (lf 7305604284502109274124) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 2105473) (lf 9445795918614033694780) (lf 2105473) (lf 2105473))) (node (node (lf 125906229502117) (lf 8412490009113151242280) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848834) (lf 1112518860668239898) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487820840) (lf 7231817309306648477710) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408153)))) (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 9150485872852442087464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495625) (lf 990895284127760444) (lf 13490495625) (lf 13490495625)) (node (lf 62129722712109) (lf 846754802251038734) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 900812294652502150) (lf 3162479) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16174669997) (lf 8412616116499787612212) (lf 16174669997) (lf 16174669997)) (node (lf 16107798728) (lf 630578721601978376) (lf 16107798728) (lf 16107798728)) (node (lf 2056437) (lf 9445723839029763080212) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 878307492533633076) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 1144052852273938528) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 8707754990291166740488) (lf 14832853147) (lf 14832853147)) (node (lf 68727731888189) (lf 891802893152731172) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12819095707) (lf 9371846792941266337816) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 999897532962947084) (lf 12819325087) (lf 12819325087)) (node (lf 107598678058756990325784612) (lf 846753702739410956) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926084087873) (lf 9445795923012080205892) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 12550791341) (lf 9150666016837537234984) (lf 12550791341) (lf 12550791341)) (node (lf 1695939) (lf 107764152860740) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 9445624756539425865742) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911367) (lf 3473785) (lf 96217938911367) (lf 96217938911367)) (node (lf 417827) (lf 1035933474257371200) (lf 417827) (lf 417827)) (node (lf 14295916693) (lf 5682263782215928414216) (lf 14295916693) (lf 14295916693)) (node (lf 8121131093) (lf 8781388854094412939290) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393353) (lf 963877535526600768) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 1112466082901360648) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 9445795890026731372552) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 8781713118765142343716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 105563720745112) (lf 8412616103305648078876) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953559225) (lf 1112510063769780238) (lf 12953559225) (lf 12953559225)) (node (lf 57731273482311) (lf 9445624755439914237964) (lf 57731273482311) (lf 57731273482311)) (node (lf 3195139) (lf 8781650099156684619868) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 7379562415175108132908) (lf 11611185293) (lf 11611185293)) (node (lf 1941709) (lf 120958292394076) (lf 1941709) (lf 1941709)) (node (lf 140203907735787) (lf 6936669407425293664276) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004497941) (lf 1080971123154092056) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460773) (lf 1117002666804510792) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038163) (lf 8191047997842755108872) (lf 14967038163) (lf 14967038163)) (node (lf 16443416757) (lf 891797395594592282) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944730714125) (lf 117660831187030) (lf 15944730714125) (lf 15944730714125)) (node (lf 33538661785629) (lf 1112497968739041288) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690034775) (lf 6936642381429482881036) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457138711704186634616894) (lf 990895279094595644) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 55528894341157) (lf 9371972895929856196636) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904130) (lf 1112518860265586708) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 66527500754985) (lf 5682263785514463297550) (lf 66527500754985) (lf 66527500754985)) (lf 3326221))) (node (node (node (lf 10134610055) (lf 3277151) (lf 10134610055) (lf 10134610055)) (node (lf 1360121175480778766) (lf 9298185928430976794668) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1827023) (lf 140754065293416) (lf 1827023) (lf 1827023)) (node (lf 70926084186217) (lf 8117414150532183326740) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822230218758660702340) (lf 1035935127954047016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 1080980466318442580) (lf 1564851) (lf 1564851)) (node (lf 136353804878024) (lf 8117414143935113560072) (lf 136353804878024) (lf 136353804878024)) (node (lf 17249018041) (lf 7305757420083579682852) (lf 17249018041) (lf 17249018041))) (node (node (lf 121508719730843) (lf 1144039662764933220) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697964) (lf 1153057303420731400) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 193522637217886) (lf 8707556834106585333772) (lf 193522637217886) (lf 193522637217886)) (node (lf 70927023841345) (lf 891820485338775620) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412490009117514285188) (lf 8412499016312405999656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093634) (lf 846775147242684452) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751488355205353373736) (lf 8707556835206096961550) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162395)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 1026913080728879144) (lf 57727112224777) (lf 57727112224777)) (node (lf 876621) (lf 135802303348796) (lf 876621) (lf 876621)) (node (lf 62129722662957) (lf 7305793436785970806798) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 221195) (lf 3309935) (lf 221195) (lf 221195)) (node (lf 12953428137) (lf 8855464075059188760628) (lf 12953428137) (lf 12953428137)) (node (lf 14698586323) (lf 5460875831733246869512) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 9445732846229017837588) (lf 2056439) (lf 2056439))) (node (node (lf 1261038683667218452) (lf 1026927929504596020) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711688377) (lf 9298240002412830916708) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 990866691792273416) (lf 14698569883) (lf 14698569883)) (node (lf 70926889361469) (lf 8191345250811324891172) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12819095695) (lf 9150341751067296202780) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 1062947927746248716) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079493) (lf 7305793435686459179020) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002353) (lf 9445723866517553774662) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 128655344107682) (lf 6862999537914772619308) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925315) (lf 1071964470836232243) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167084) (lf 8781641049076476379150) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113261375897743) (lf 3219847) (lf 113261375897743) (lf 113261375897743)) (node (lf 1466531) (lf 1144019866924875840) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 7305577260705321746440) (lf 16443482325) (lf 16443482325)) (node (lf 7852564565) (lf 8117414153830718210074) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590831888008332066826) (lf 1080971125838446656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738222026781) (lf 1112470480947937288) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983196) (lf 6051171644292049518604) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139104664527037) (lf 8117450201319434911804) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1335331) (lf 9371846795140289593372) (lf 1335331) (lf 1335331)) (node (lf 1581241) (lf 135799216341006) (lf 1581241) (lf 1581241)) (node (lf 1108016365720846502) (lf 8781641047976964751372) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326211) (lf 1153042459476688988) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (node (lf 15906218125) (lf 900814489917128748) (lf 15906218125) (lf 15906218125)) (node (lf 13758931085) (lf 1153042462899437660) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735727) (lf 693635713455046676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980732527781374738436) (lf 878307490923020316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 8855464086054305038408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 9445426594857286320136) (lf 14967038103) (lf 14967038103)) (node (lf 974935) (lf 8707854079378573721626) (lf 974935) (lf 974935))) (node (node (lf 51129237069837) (lf 126456924258400) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472891) (lf 1112510063367127048) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701855) (lf 8191020978444014092300) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887615) (lf 999902478349353020) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414894044026257412) (lf 9298239962830412316700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 1153057304226037780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500738633) (lf 7305577264003856629774) (lf 66527500738633) (lf 66527500738633)) (lf 3293455))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 1958063) (lf 9150666019036560490540) (lf 1958063) (lf 1958063)) (node (lf 16040714439) (lf 1153051258992459884) (lf 16040714439) (lf 16040714439)) (node (lf 17248952559) (lf 8781496937186935144468) (lf 17248952559) (lf 17248952559))) (node (node (lf 2080579607) (lf 1144021519011135528) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 1080989262411497568) (lf 2023615) (lf 2023615)) (node (lf 136353670561944) (lf 8781496930589865377800) (lf 136353670561944) (lf 136353670561944)) (node (lf 8389615675) (lf 8707709969688055742500) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684861581) (lf 1117024662070427760) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808193998979228) (lf 1112470481216372748) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772459235) (lf 7231862344203410636812) (lf 15772459235) (lf 15772459235)) (node (lf 70927023743073) (lf 990899677141106756) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1368103) (lf 9297969753449839362088) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 990890335318802468) (lf 1646665) (lf 1646665)) (node (lf 8255283307) (lf 7231862345302922264590) (lf 8255283307) (lf 8255283307)) (lf 3326235)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 8855464068462118993960) (lf 11342766245) (lf 11342766245)) (node (lf 745539) (lf 1112519962461585468) (lf 745539) (lf 745539)) (node (lf 110016382146554406048989228) (lf 8707745986390446866446) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 94568470126724) (lf 3391859) (lf 94568470126724) (lf 94568470126724)) (node (lf 105564794618024) (lf 9372062981116543303732) (lf 105564794618024) (lf 105564794618024)) (node (lf 1744981) (lf 7231763262812585050120) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 8781713109969049321492) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 1144021519816441908) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 9150666050922397696102) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 999873891047030792) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224768237) (lf 9445723847825856102436) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606218043535) (lf 7084324429206577840156) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806492703664705601592) (lf 1071933685114978316) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008066820260036) (lf 8707745985290935238668) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304224686273) (lf 9445732873716808532038) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 8412526040109193527340) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241755205) (lf 990900781685899334) (lf 6241755205) (lf 6241755205)) (node (lf 9298240007367613317292) (lf 8781650056275731136526) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 64325524299813) (lf 9150666030031676768320) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206597) (lf 8707529810309797806088) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114405) (lf 8781496940485470027802) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008792731) (lf 109964249792584) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860085) (lf 1112479277041090568) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053717661) (lf 8117206980551277395980) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131196) (lf 8781532987974186729532) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351843) (lf 1035913683048071196) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1112519959374577678) (lf 565315) (lf 565315)) (node (lf 62129454243941) (lf 8781650055176219508748) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178761) (lf 1071978764487688286) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 4764803079) (lf 4764803079)) (node (lf 12684992653) (lf 9371846803936382615596) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 1112518865231642718) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 6936714443421567451156) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283283) (lf 1116999920441557020) (lf 117110136283283) (lf 117110136283283)) (node (lf 516119) (lf 9150620998433449492552) (lf 516119) (lf 516119)) (node (lf 16711868629) (lf 8117306057544056471560) (lf 16711868629) (lf 16711868629)) (node (lf 2023639) (lf 9445732849527552720922) (lf 2023639) (lf 2023639))) (node (node (lf 51131384569877) (lf 138546787385411) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021037) (lf 135798813687816) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579551) (lf 9445399575458545303564) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106302) (lf 1062952873401057340) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413531813) (lf 9372080982320913285148) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 1112496870435356698) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642281) (lf 8781316789903305113614) (lf 66528037642281) (lf 66528037642281)) (lf 3195157))) (node (node (node (lf 2751668233) (lf 3178857) (lf 2751668233) (lf 2751668233)) (node (lf 16040452239) (lf 8412580084404233699374) (lf 16040452239) (lf 16040452239)) (node (lf 16040714383) (lf 5460866824533992112136) (lf 16040714383) (lf 16040714383)) (node (lf 17248952557) (lf 8707745989688981749780) (lf 17248952557) (lf 17248952557))) (node (node (lf 10268893331) (lf 1026927928967725100) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 1080990361923141728) (lf 4362543157) (lf 4362543157)) (node (lf 8255152219) (lf 8191237149027105013768) (lf 8255152219) (lf 8255152219)) (node (lf 16980599003) (lf 8117450188125295378468) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730829) (lf 1144050657881211000) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228341807) (lf 846775145632071692) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 738667311682322444) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590881) (lf 999906876395864132) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11342766243) (lf 864783493874843688) (lf 11342766243) (lf 11342766243)) (node (lf 57729259970569) (lf 1062947929356861476) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 738668411193950222) (lf 16846266603) (lf 16846266603)) (lf 3227941))))) (node (node (node (node (node (lf 90119) (lf 3457321) (lf 90119) (lf 90119)) (node (lf 15503515811) (lf 8412616109902717845544) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 882808893070671932) (lf 13490512009) (lf 13490512009)) (node (lf 1925347) (lf 7305757407988951777294) (lf 1925347) (lf 1925347))) (node (node (lf 756688309476966532) (lf 3244397) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131404458745999) (lf 9371972905825460846638) (lf 131404458745999) (lf 131404458745999)) (node (lf 131955221430472) (lf 7305541231908302716936) (lf 131955221430472) (lf 131955221430472)) (node (lf 811091) (lf 990873288862040084) (lf 811091) (lf 811091))) (node (node (lf 14429708439) (lf 107214061436974) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 1144046255204073568) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 8117459179931387346952) (lf 14967087323) (lf 14967087323)) (node (lf 16846119099) (lf 9445615761434799013924) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882915343) (lf 8412616101106624823320) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 1112497969007476748) (lf 12953575583) (lf 12953575583)) (node (lf 64328477483077) (lf 7305757406889440149516) (lf 64328477483077) (lf 64328477483077)) (node (lf 70926621089889) (lf 1071964470836527172) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 9150620980841263448104) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679555) (lf 990899682174271556) (lf 1679555) (lf 1679555)) (node (lf 139104127639781) (lf 891790798524825614) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 9298059838636526469184) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 8707502788712033533960) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 8117306067439661121562) (lf 2007157) (lf 2007157))) (node (node (lf 1253525) (lf 1144021520219095098) (lf 1253525) (lf 1253525)) (node (lf 16845873339) (lf 630578718045208584) (lf 16845873339) (lf 16845873339)) (node (lf 68725987057749) (lf 1071931485487693832) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 1062939679261524004) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12953297049) (lf 7084387479601361141788) (lf 12953297049) (lf 12953297049)) (node (lf 1581247) (lf 882803942785318926) (lf 1581247) (lf 1581247)) (node (lf 1099008066820014244) (lf 891789699013197836) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1157564758855909568) (lf 9445804931310846591046) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 1417357) (lf 7084387488397454164012) (lf 1417357) (lf 1417357)) (node (lf 7315496973) (lf 1071965570347876403) (lf 7315496973) (lf 7315496973)) (node (lf 110621361578709332567638062) (lf 8781713106670514438158) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 878307490654584856) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 9371909869724328706120) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470535) (lf 7231817306008113594376) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980549813) (lf 8707745992987516633114) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983818403986) (lf 1080980471888609364) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738221912093) (lf 882803942382665736) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298154428528259072156) (lf 9445372553860781031436) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2089087) (lf 8707755018878469062716) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 8855464061865049227292) (lf 29140078370853) (lf 29140078370853)) (node (lf 1859779) (lf 98416223649812) (lf 1859779) (lf 1859779)) (node (lf 62129454243913) (lf 8781713105571002810380) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244301) (lf 1071986461069115496) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3342685) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884109) (lf 8486529189186280128556) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989263) (lf 130853897093224) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946281) (lf 8781388850795878055956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6641530511650192507012) (lf 878307491728326696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515687) (lf 9372062992111659581512) (lf 1515687) (lf 1515687)) (node (lf 14295834777) (lf 9445471630853560107016) (lf 14295834777) (lf 14295834777)) (node (lf 13872496543863466164280) (lf 9445795899922336022554) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832345243) (lf 1080989267981631588) (lf 14832345243) (lf 14832345243)) (node (lf 139100905971869) (lf 1071955126732570632) (lf 139100905971869) (lf 139100905971869)) (node (lf 1144036915261587614) (lf 8117261023746805940236) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 70927023841401) (lf 9445804925813288452156) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125906229436549) (lf 8486276985408123666472) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 1071941381091909658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807456308923179341512744) (lf 8117261024846317568014) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424537)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 9298059825442386935848) (lf 1384489) (lf 1384489)) (node (lf 1646729) (lf 999902483382517820) (lf 1646729) (lf 1646729)) (node (lf 68726792478821) (lf 8707709957593427836942) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 900812294652502148) (lf 3211631) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12953444521) (lf 9371846808334429126708) (lf 12953444521) (lf 12953444521)) (node (lf 5839167571) (lf 8707493781512778776584) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 999880488116797460) (lf 2007267) (lf 2007267))) (node (node (lf 31337759285257) (lf 954870335466537012) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 8855473108646722584676) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 8781541966586139164680) (lf 14967070931) (lf 14967070931)) (node (lf 70926889558125) (lf 8707755005684329529380) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14966579355) (lf 8412471988117571960860) (lf 14966579355) (lf 14966579355)) (node (lf 17114325179) (lf 1112511163147206668) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681093) (lf 8707709956493916209164) (lf 130307497681093) (lf 130307497681093)) (node (lf 116061638510497148659695712) (lf 9445804930211334963268) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 102266259734690) (lf 9298275998224501112872) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794255) (lf 135802840219716) (lf 1794255) (lf 1794255)) (node (lf 139104127590605) (lf 8191345238716696985614) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95668115988614) (lf 3506553) (lf 95668115988614) (lf 95668115988614)) (node (lf 417811) (lf 1080969471202164800) (lf 417811) (lf 417811)) (node (lf 121510330785989) (lf 6051198663690790535176) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131061) (lf 9445471640749164757018) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253513) (lf 107215269396544) (lf 1253513) (lf 1253513)) (node (lf 1548349) (lf 806222407751811080) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 9445804897225986129928) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653501) (lf 9445795905419894161444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12886196380) (lf 8486403079600620503068) (lf 12886196380) (lf 12886196380)) (node (lf 1581245) (lf 999897533097164814) (lf 1581245) (lf 1581245)) (node (lf 61029942616135) (lf 8191345237617185357836) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227907) (lf 9445732885811436437596) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 15906218149) (lf 8412580083304722071596) (lf 15906218149) (lf 15906218149)) (node (lf 1679501) (lf 135804450832476) (lf 1679501) (lf 1679501)) (node (lf 140203907735783) (lf 7231817312605183361044) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 1116999920173121560) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 1135017065582428232) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134471) (lf 693629116385280008) (lf 14430134471) (lf 14430134471)) (node (lf 991351) (lf 8707755000186771390490) (lf 991351) (lf 991351))) (node (node (lf 33537051025429) (lf 1117010368419266646) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810925) (lf 990866690986631176) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701915) (lf 7231790286609372577804) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304358985967) (lf 8707854098070271393852) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88253503491431971867082756) (lf 8855473069064303984668) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 1071938082557026324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273269289) (lf 6051198666989325418510) (lf 57731273269289) (lf 57731273269289)) (lf 3162383))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 1433767) (lf 9371972904725949218860) (lf 1433767) (lf 1433767)) (node (lf 1958095) (lf 1071986461069115443) (lf 1958095) (lf 1958095)) (node (lf 13577380161132323242088) (lf 8191201126827155750932) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7822230220957683957892) (lf 1080971124227833896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466535) (lf 8486529211176512684116) (lf 1466535) (lf 1466535)) (node (lf 117661972889752) (lf 8191201120230085984264) (lf 117661972889752) (lf 117661972889752)) (node (lf 1153058410315284664) (lf 8117414159328276348964) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312397) (lf 1080990367493259366) (lf 10537312397) (lf 10537312397)) (node (lf 9298023808194401697948) (lf 806222408020246540) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 193522637217884) (lf 8781343810401557757964) (lf 193522637217884) (lf 193522637217884)) (node (lf 70927023808625) (lf 8707755023276515573828) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8412526037914533249156) (lf 6862999535715749363752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 882803944261713956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 8781343811501069385742) (lf 1925227) (lf 1925227)) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 1035920280117837864) (lf 57728185999369) (lf 57728185999369)) (node (lf 647235) (lf 1062952878165819452) (lf 647235) (lf 647235)) (node (lf 68726792429613) (lf 8117450176030667472910) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 16174653609) (lf 9150611980239078457396) (lf 16174653609) (lf 16174653609)) (node (lf 14698602707) (lf 5682236760618164142088) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 1062930883168501780) (lf 2023651) (lf 2023651))) (node (node (lf 10330428896601853558792) (lf 1080971125033140276) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416524441) (lf 9298276031209849946212) (lf 12416524441) (lf 12416524441)) (node (lf 16846119067) (lf 8707854069482969071624) (lf 16846119067) (lf 16846119067)) (node (lf 68727329235005) (lf 990882084955062308) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14966579343) (lf 9371702679952213475356) (lf 14966579343) (lf 14966579343)) (node (lf 1581121) (lf 1112518859728715788) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 8117450174931155845132) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002305) (lf 999907975907491910) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 128655344124066) (lf 7084360466799689891884) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925339) (lf 1071964475467087940) (lf 1925339) (lf 1925339)) (node (lf 8855504637150434525356) (lf 9445723835731228196878) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1006739465) (lf 3391869) (lf 1006739465) (lf 1006739465)) (node (lf 1466515) (lf 8855464081656258527296) (lf 1466515) (lf 1466515)) (node (lf 14832803989) (lf 8117233999950018412552) (lf 14832803989) (lf 14832803989)) (node (lf 7852564533) (lf 8191201130125690634266) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590957989897477251082) (lf 1116999922857476160) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723839311931) (lf 806229004821676040) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121531399715726917660) (lf 6936615359831718608908) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139104664395965) (lf 8191237177614407335996) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2617548835) (lf 8412670146501176623132) (lf 2617548835) (lf 2617548835)) (node (lf 17248559289) (lf 1062947927880466446) (lf 17248559289) (lf 17248559289)) (node (lf 1108012517094375590) (lf 9445723834631716569100) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3514795) (lf 8781713149551467921500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12684992677) (lf 8412616112101741101100) (lf 12684992677) (lf 12684992677)) (node (lf 15906611405) (lf 1153057309057876060) (lf 15906611405) (lf 15906611405)) (node (lf 140203773452463) (lf 8707556838504631844884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371454885892) (lf 963877533110681628) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002839869819446395028) (lf 9150611991234194735176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 6936714436824497684488) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 9445723842328297963546) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569883) (lf 131948912312387) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399665325) (lf 999897532694511624) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 666609717644263436) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358756543) (lf 8707863105269526151228) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274414894044227608580) (lf 9372026939125384740892) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670172896167502018) (lf 846775146571595802) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738601) (lf 8117234003248553295886) (lf 66527500738601) (lf 66527500738601)) (lf 3326223))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 9372026947921477763116) (lf 11745419407) (lf 11745419407)) (node (lf 13893165199) (lf 1153052358504087662) (lf 13893165199) (lf 13893165199)) (node (lf 17248952559) (lf 9445579723841686962196) (lf 17248952559) (lf 17248952559))) (node (node (lf 5838675991) (lf 878300894926897196) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 1117018059967332448) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 9445579717244617195528) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 8781496945983028166692) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832345229) (lf 1135039060579942512) (lf 14832345229) (lf 14832345229)) (node (lf 4362592315) (lf 806229005090111500) (lf 4362592315) (lf 4362592315)) (node (lf 15369789603) (lf 7305649320498383061004) (lf 15369789603) (lf 15369789603)) (node (lf 70927023743041) (lf 8707854102468317904964) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 3154452519) (lf 7084387486198430908456) (lf 3154452519) (lf 3154452519)) (node (lf 57729259987013) (lf 1112510065246175268) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960547) (lf 7305649321597894688782) (lf 7449960547) (lf 7449960547)) (lf 3359011)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 9150611973642008690728) (lf 92919941079177) (lf 92919941079177)) (node (lf 876611) (lf 1153024867290284083) (lf 876611) (lf 876611)) (node (lf 110016824881924623630434348) (lf 8781532962685419290638) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 112160656171140) (lf 3473779) (lf 112160656171140) (lf 112160656171140)) (node (lf 131953073684648) (lf 9371846811632964010042) (lf 131953073684648) (lf 131953073684648)) (node (lf 51132995625029) (lf 7305550239107557474312) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056371) (lf 9445795896623801139220) (lf 2056371) (lf 2056371))) (node (node (lf 10268893321) (lf 878307492936286266) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751533025091634) (lf 9372026979807314968678) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555816989) (lf 8707863076682223829000) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224768221) (lf 999889284209819684) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8191210140077751713934) (lf 9371720694350722990108) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441222253865320508) (lf 1112519959240359948) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1099008066820260004) (lf 8781532961585907662860) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141303956250817) (lf 1062958370959196230) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 8486313016404165951532) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315497029) (lf 108863664488518) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 9445732842930482954254) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 9372026958916594040896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 8781316786604770230280) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114389) (lf 9445579727140221845530) (lf 16712114389) (lf 16712114389))) (node (node (lf 120409073901723) (lf 1035937872303685643) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064438813) (lf 846751500763291656) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763703500) (lf 8190993956846249820172) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9445872513900345000124) (lf 9445615774628938547260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15235063971) (lf 1080949679992864796) (lf 15235063971) (lf 15235063971)) (node (lf 581699) (lf 882803943187972116) (lf 581699) (lf 581699)) (node (lf 66527500755045) (lf 9445732841830971326476) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211529) (lf 1153043558988316766) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3178845) (lf 4764852231) (lf 4764852231)) (node (lf 15906349229) (lf 1026915279752134700) (lf 15906349229) (lf 15906349229)) (node (lf 6375989319) (lf 1153057309192093790) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762365821102) (lf 7231862348601457147924) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516339658901) (lf 1135014318951071772) (lf 99516339658901) (lf 99516339658901)) (node (lf 319511) (lf 9298194951023394340936) (lf 319511) (lf 319511)) (node (lf 14430150809) (lf 8191093033839028895752) (lf 14430150809) (lf 14430150809)) (node (lf 2039929) (lf 1062934181703385114) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 138551552344160) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 1062947927477813256) (lf 139100906021021) (lf 139100906021021)) (node (lf 1144036915530088654) (lf 6051225687487578062860) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9445881521099733975230) (lf 1071960072790016060) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905692598437) (lf 9371846796239801221150) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 1112497969947000858) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129453998121) (lf 9445399576558056931342) (lf 62129453998121) (lf 62129453998121)) (lf 3227925))) (node (node (node (lf 4899282953) (lf 3228009) (lf 4899282953) (lf 4899282953)) (node (lf 11745419407) (lf 9371846805035894243374) (lf 11745419407) (lf 11745419407)) (node (lf 16174932169) (lf 5682227753418909384712) (lf 16174932169) (lf 16174932169)) (node (lf 1974509) (lf 8781532965983954173972) (lf 1974509) (lf 1974509))) (node (node (lf 10671562903) (lf 1080971124496269356) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 1135033558256894048) (lf 3825639449) (lf 3825639449)) (node (lf 6241869851) (lf 882780300735184904) (lf 6241869851) (lf 6241869851)) (node (lf 16980598971) (lf 8191237164420267802660) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414155484147122316) (lf 1144052856904466556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228341791) (lf 1112492471449255948) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 8707601870102859120652) (lf 1876069) (lf 1876069)) (node (lf 70926889590849) (lf 8707863109667572662340) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11745435815) (lf 8412580081105698816040) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 1112518861339328548) (lf 13490512069) (lf 13490512069)) (node (lf 1941739) (lf 8707601871202370748430) (lf 1941739) (lf 1941739)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p33458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ce38c853683d707cc00d81ea850b01bc14280b2a28b125428c51438a121a92877c7a521de1e9a3f7c8b50fdd45061419114a27f009407650f58c0e43d289ec3c108920f62886c18b22191f1645a87c4a2770f1421c5139878201541ed51379e6a1c4479f4fd785663f5a20cc92f12761dc449b4417807e106420b8411094a14e41e7886390c6224c41c51358a0e1502899c71513a9434e0c590d2a2631c0c3af512f8e32187a896c449225710242424a318086432a517ca2f14321dc4518512985020bea885c5450a821bfc362910a865b0acc1c6832ca24f1a6c30185b70cc544962278488a2470acc19651218e261c6471b511f896e14fa88ec12f0361446e09381aaa23306f411a5117802e444244ec89d0d114456302865ea22700840f65111804207a2887c01f0161443614180b4a21712c4884d1050d491f7614188788f7f1efc45a87dc8fbf228c3ef4875915221d23f6c7ed116620ca883c4db0ac144161e386070871440e30491018c0e1a9287fc5070a89180630186010d4943360c790cca1fb103c24550fb8896121287cc027087143de2898144a1eb070c11b50f3808e04b4113808ea1e31a3c34d8742a1df1aec3a1503988a240e2052c04d049a0292876c3c70d4943ae302843893f7113c04f49f593f60cc44fa50e9826206c2873c5690a6d439601090cea1c7019443c50e1859203b286fc44b09114376126902e8f9b209c3e650db8966150286cc4b70a81218645a8860a1af141c2b250d58d8a1cf2869c0c10e89434603280b0a19f181411b50cd8a26050a865c459219305dc04f50c788521094862c6dd0db2157a861c5831b8543062c185891e5942fe17786a30b6942f636c86ed20b142ee01a8589042a220644083d0a17305e40d947f391261fca85bc1bd046d42d60cb8564a1671d4c2b247218e421cac35250b18dda13ca857c257053942b62b38864a1570adc15a802aa1533f8430f50a788ae17fc21c50a58322065417d4889888e00dc04d8fe10c39159e437888887bb01541ee45638ace10bc2b14653886210dc2b0464d8ca6193421c50518db20e3c828475f8db21d7a851c2b101be0c3c16a50a18cea122284fc1270365427617482e5033d215642a8422a137127429f4885916a221284cc6bf0ddd22ee45e88ba8ddf1b5c18c86eea12f14040c38134906b22d441a50958e721512849c13521233f943e1508f8f9a209c41e508d82520222407c8ab101d422e06782c0903722f440d508982aa393a7f8c6f91fe241da843c2030b6d421636b86ee912f1b5c44b5083881e1212840c4a90d49418e367830120c541fe36b8319112d41f61c9865ca0cf1b0c833507581c6150242cd07510b13fc6339873a90070b847f88802a0f71b1c16b507982be39c240ac15d1acd1ee63dc881485830aa416050778db21be43ad48579172215a83ac8bd1149201e44c8806a0e718b43a05071905a22a645588a8a0cb0d04832506f8d861cfa836c6f90e7941ae4038899115941a6158830b05a9419e314873ca0cb0c2436782a90d5e071c831c6e7057e418640688a69cdb1b0c314859d0d361cea726ce4d02aa39b2417c7b9105d1f9e45587e6a0bf032c08a505d80fa046244dc6d70d820c4437747bb8f76226c344505b901a1f9282cc2e705ca1d7434d85b4a0af033c0e58caea0ab15cc2db50539056203645c880ca0a31c143af48178f76205c1704805905a22ac40247e385c23fc43f1504f841219442dc504d8fce22ac41648978d761bba3f4c899112d1ede3db87e8a0970acc36c87050d490b4e15882d285af0ac416b50498dea0c7e155831ea08f1be43ae50458bfe40fa821c127208305cc0d9503f837a08c23f0c8930fc11d16286814285a30ac416847418e8a1a343a04fed8d861d0c501c69b0b3d28061bc83a105c23fc441445a78db6081c2bd85b48b43168434785a6801b280c4fe87711401001e0068007000213e4222815f0846026c7f6884aa07b2ad45838789161540ee17282f3045540e60b984bf0a8140de0608142a06b05dc819c04f013d40c6364859ca05f01347ef502d82de40ae025809e87530edc1d482faa053134c1f75027a026160c440c83b0bce1ece3d9888084cb099422d804d014140964438837914620da7eac04f1fa90fc61e183f0a047013c22a80a0a0430964050501f840616e280ec2090ae616d280dc3171fb14066227901788d6121280ac2750cb9404e1de843f0b0600d41e85011887e160c30e500f8a6e40363e4900b9126218a804c3bd087e162c02083d0a00f161410a81d2a00b19fc244500390761ffe43787fea00319c42fc86369fff167c33885b49ffb006c7fdc2471fbd3fe6237865c9fef006c42dc2551fbd132e265868910b622e444e483f916620fa7fac0210036022a7f9c2e110163fc645e88169fdf08940454fed91661f0a7f5c44d0ce23fa623784868f9f22cc3e74fe7823e0bea7f2c8b30fd93f8e3f788b50fa13f86444886f0f953f7e22780a09fbb1f1c3fec8a30ff921e623880b2891b10ac21884848917122c212848c90ef21e443b437786ee0aac199831e9fb7123c2654fd98db6080c17d4fd7871e1c141964fd588aa0f6a32bc6d90cae3f4e10485ba9fa33f4458e85d3144d3f462de85c314593f3e10185b49f9b0bf415481cd06820afa53dc37706f229ea370c6cf0dc1) (ReplayFast.packedGroup 6 0x489e05e814d113d48960e185a2a44707a40f6859705a9488633e872d0c71487e13485a90cb9478623091e0a43b145c195814681e3114c078521b89d206ca90cc02503d903c62cc913881d703c400c80eaa42f142c2869122a42b17fc1248230a42704c40d9520d88ae165c2c8920ca4231c8c352520f8a2a1a9289dc3b505451cce3998723228644ec352520da28615142a08723210147460a691d0a40310f4900520b88ee02ca904c3f7240510362068088a40f01940d08195032248168138086a40716241e85201894a0f3a8ffc261204547f60c580b4a3f71ea43d391f98df21d8a43fc38f0e0a1d8a3f2c87f0fc947de2b985b4a3eb10942188636a3e7429405880b500da44a28f8c0b100da0bea8f4d1230d1a1a6c37f91e8a3df070c11a51ed8fe6108a8f5c50110aa1fd409a44b9895612e43524fe7825a3f9a8f4c5a30c75479e1f391e5079d47862c483f723c1479641f8832a3c716241fe83d0a3c30f442d78833107e0fa28efc6ff074e0eec89181670e7d47761c59122a37f012425d91bea3b70a3c11847bd907e1ef2874c1b521d147268e491d6849b00fc1264401880201ac04451d98ea6157a8ebc0bd02a204d28eac7070659474e17d81038206041401551d1817a04d28e7c17708b2028a8e6c60f0a71472e252803f0886184c308853910c646728e4c7ed2339471e00f8088a38b091c8a351c39066470627f87f6a37f10341ec4fe39fc602aa8dec4d307d946ee1188233036a0c743d787f1027146e61fc83cea36f04bc046409d809a02728dad159010d093630e902523390276126809ca067115481951b3848e408a8d8c275054546be40e882aa35b09cc05a51ab82c245fa8d4c5ef234f09a48c148bf877619dc1514821904222fa8d2c15b006e026a8d1c16120b1468636f85e4a33f164c2cd86a49143144c450519d894a0f528cdc6bd0ae6167a08fc11f204d45fe028917ea333090c0f651939fca13fc8c98134a32f09bc17d51959fca13fc09c919380221fda8c8c4ff231f02f409c51898b5e0fa28afc3e922831914893c895108d441e0239106a21708941525107844a021a874c2690461434e04390bb874e457a859c45100a612fc1ef50a1a12606ca84bc5011171424e08e812505f5418e13e847d0169416606080e8a053142428585930d49409e110822905f53ffe23b8071016121361da90e8837706ec4264ff18566442a7edc47b220d22061de88808d2b1a5489348c387fa42ea444c091111122f62b98ffe917300dc84948b78f2a3fc245ac6af20c522ce1fe90269157090c8c448a388de4282450c4792165227e04a9096913b1b6482c489988e640a21e7c3bd079d0f4e1de83d287ab0ef41ea43cd877a0f321e8c3bd07a1223636a8fda8dcb1b3c37246e98d9e1ba2371c6cf0dc51b9e36786e68e9b1b443a6474b8da21d2a1f5c3bf07d504ee04a813a826702540994139812a04e209bc095026d0f961df83e487d30efc1f44135812a04d215fc2a9057d0b0e15482c28157024c05543e7877e0f9a04dc091013520c60b090d2904f11f48a04821906220823f5c8310fd50b8645582e08f6b209c3da4801904e20023fac8270fe91f5e41387d6903322d440c47ad916a1eb23fdc8b50ff506ee44c81ba90f7226443d47d991321f6243fc8b9113921be45c88b6903b22e440e47b1917a1ec2434c86f1185209643788248f5f228c3d74853914621fa421c8a310851fde45987f68f5722cc3d5485191662232427c8b310d11a264508688909b227c344442390a2108a425c84f0845206642684228ff3214c21147f79096108a170c81905c106ee3fc81ba8f631fdc0dd40158f6200523d6c7ad00291ed63da80148f5f1ebc00a47ab8f5600528a9c3bd07fa160c01a843f22a545f602483daa10f1b6c84350478db2411a1eec3c107b9413e36d904ea0ab1b6c82a501d8db6407280fc6db203d404e1fe901287e70f0c1f943ed87860fb23adc6d90eb51d8e36c87628ebb1b643ae449b878a126a1ecc3c107b11d8636c876081930adc06442d585620b522dbc6db0b6d3f4e36d8fd28b771b6c2dd45b38db616ca7e6c6b71f993f3e36d8fce8b6b1b6c2da45b98db616e21f7c3c307dd15f61e3857c87af0f041eb43df87820f7a1edc3c107b5136636e84d8a17f0f048be428588fa0a1234cc699217d463623890d0a3171e6c83f5045849e41127eac3c11fa94626139818b016a10c481f5187893a15028c2c07108ee224e13980b290db224c43650938122053405e90930135460e121903ea30301ac0918045080e02228bfc2fb024a0b24073517d80aa114425e859b07bd45ee23a8438a287142c8a15179845208840c6818905f5436e22890daa2ef10942178540a2eb062c3a281af003e03141d383b5015e45ce13b82fa912b21bc44a5171848607aa8b7c451078212cc1ef516d848609cc0de822f207e10c4304832d016945ae3a48646a2d311f48b3c27d0cb9459609781b2a2c7012422883c1096610341ec516188b240d28afc3b522b145760868181035545660339158a2b706ac0d980870332064c1da915980d20bea8abc5f10c8d45562d785e2a2a70f448a8d0250c39453e3c585eca29b11640bb9035848e028a3e0c8270f81023e2289034811b023400b808ea2971b0c39e514987821144259805507b1451e30282750461)) (q (ReplayFast.packedGroup 6 0x3bcc38c853909ee13e40a1818f1e3d457605e84ff01aa45748eb5307a60e48f2985c4ff23ad4c1e8dc88331fca422c73181a902c63aa48c8831d1fee0954903c5ff046946e68dc92071e2e110c21e8f2723fe3c02903d1b9089e05dc04780a31e0210fc12a8f26a373422c731885b19c200c4227920723723c5c98391b31e014c1e8458e6324020fe480b8f0ca373113c0bb90fb011e10bc2358f010a823c3424e91b8a40f113c8458e6310b6338401883f5240e3c5c0bb808f01463c0411c83bd079e127420192df0a923c34217850d0a0e437c7548f1f0cca18b404a845f1e4e4ae42f886791e51481e1fa908b1cc648042048f0090b7010c42d93071bfa0194021844f231a027c0d09206a60f28c478b84430086422c73181a90126113c04f81631d5202f427f9307081e1214236846b08de3c7c7868f29113e0efc2f891eca613218c29c530788ba118c78684050909216e42d8f26a117422c816c44f20594bde3fa8866a11735f48458dfd016e33840228123016e33845fd8bf9081e02340448229004245641d381b1091a0e341c88236a40f103c044508b9afa11c497b816102e63c5c0b88bfb17f2481c670802f235a11c47548d7d035206040cb819503223c7c13980b32116008478683bf08be4c1c7948679091210ac32f8fd7219d4c1e98285ef0be208c41248f26a60b13fc2228091232621543e187f5013604dc11c831d045d4c0e3e1809aa40f0114903918ca603103c04652f7a5ee2fec5fc81af0356048c67080b71bfa11c405a8277074e424a97bcbfb17f24bdc6fe847103224c0c8b98125824a4c02981c19517f62fe403790a521264c061da81b2a5ef2fec5fc80b722c2338297ac3cf10c614ca8b0d2051063048c0d941a997f62fe40a5916125ee338497a8d7d016e37f423881a91d52054c77983af036606bc08e812522e601bc85241a982962fec5fc883103163c5c05880b502be01bc13d8ef321260ebc0d452f7a2c2048c0a58bfb17f206cc902c123008a0e9c1d783b52456456405f9204a5eb45840a592f4a2c34bdc6be8e630296458478b815d1de64bfe22792faa5fb11c40c580b0a2c34bdc6be814b22c14bee12880a2a5ef398c0a5814d02b23aa497b8ef2a5f3062c8c652f7875e4bdc0c58dfd016e459467052f7875e06ba97ac44f20554bce16380e6a5e3051c977c0250469473602e83e6899f47341ea405788e2032c1e48ce124020fe478683c300e23ffc1f883ef0166041c2678485089e015c0c580c9091600ac2bd92e6a5db0304975c325028d045e161905b022d4ba644d81e88c7b1aac37046358c6a10ac31e52e78ca242ae10485b4840b00ac855820505f5201640283a0823303d408c46fd8df61bf421c52e5802e00840f84287850e4b8e0ca80b4a5c30f042288438a5bf11640bb8540a5bb18148c152db8d5e1b9a905c3852245422e0cf86b380e2482a182c6b3060a0d1484552d98f2a0e4c32a9046a5af1b1c37f912305ca0e2c82282d2873b0dec1ce464d8c9a1d7296ac44922f9428e1b390a2a5a7033c08a4ad7827a0cb2569cad3141a28242df8a0695a72b5c2eb85cd15a52b5e56e85c315ad4b462fc8638a59f005c1f852cd889a120a873c4f921cd4b2e8a187230a7d45be02a916ea53b0efc94e52c984e6181423e87dd20c610e4010818b23aa433a8b6c5e70f66211a455c8ab22d94b1e37f8234a58b090c0de84370a1a142c81f91dd04694b0e1ca8762a583052c11c809aa57f1c2c29f52bd8fee14e42f792bb8e1618e295cc5410a9213dc38587f71106187a810c04d20414ade21886538ca6157c1ca875ca4e7201c4085037a4e640da95ac19703614ace2f78818a56310dc31b52af82ce14342a052ad886e1502955c4a9096a48c2954c17724790486098812105f5476623c91d8a54f108c8058530a54b05840c79036a45f18f431b86fb245d4a8e23d819701614a861dd81b2a53f0eec15248019002222a94ed1890be24a1a94dc72d0a7d45be2cc916ea53313fc40c51eb817a47aa94bc19720c54a5624e83cea50b1b2c94252938dfe448a948d00303a5036e01580db03e14a3e8f283d0833b0674058528d8a22182421c528b8ace1fe2944c0410b160f52943c84310954a160f282d2a5071c2c84d440780d60f0c2038898a5030c04371526b808649aa93fc50709a649fc21c857907e549fe26985b507e549f621f83cea4f7213c42f52798a8a150436286fb0d4949de3da883d07a149d6382838f0eb949ce1c68146a40300fc900527180ea16d41f6526f8b1e1654352526da016108a3eac8950fa949ae12380a0a4d3210c3f8526788ae18da932c7cd0135498e0328892a4c319f431c525f8d86167a92ec4650fed45ce05891730165496e18782d4a4b348cc04d5257827a08da92ac1bd249944a613f9128a2e70e448b9525389ee10e2928c16b0182051a26bc4d70935493e2808134a1c304ac870518988c24622926c25b03d9492e01081eea2f70f0c8bd505982d64162924c07505f5491e24e80bd01a94916266849aa48706f48cc5241838615f291fc5690a6145ee2fc917aa47b116c13080a2a477061c45c523984de08c2868c19708f6434291bc50123a148d625b80ea87cb11842d783e4a467423c1e852318bfa48be2fd86a4a45b0304915c0e701d21b3416952298c7210e438584f70a71) (ReplayFast.packedGroup 6 0x1ef4041536f8d664db605b8e1c947304bc1128f030452473c6ce81b3217205cc79d82d11cfa08ec15d840f147128fe8e78d9d1f163e141fa90fb08d63dbc80f83fb0b5e34041128229025e410c78190b91cfa3cec168823b057628fa9b5c025028d4da608681b0a6cf010c7ef53658ad21a047c650b9875e42e2062c0c50312050a9b1c30d05a14d8616581e8a6bf05c41d98374a6bb098c2ff934ea6b7165c2c886a4a6b31b7c44d85eb0bc6083c2bf81eaa56310a495853578e3217c478050f9864a08ca194c517065243e28f4c24f223144e622491388143091c811845b0bfe028400d8231046a09c48f4426788b6099c051535584a23f7a9a9c44100760f3a786c4c51e194d462258482a69f06f41928234a67b11ac99e4e8580ba0fa242dc70b0c3110469a78411089611742018e8508c6117c6ee8e930912141c0cb885aa69f104422e90faa30f052c8c34bd3837a08ba298c3cf10c614c2208cbd31d1611742428489081e102465f8e991cfe104433f8e9c8823199420d84112026160c41d85670c321c443408ea0a68b20ec2b3861897a74d14742845f1d26118c6ee845d17a22f4c214844f032e158405880b50aca135400f806f0726048417d81ab03620ee41d6875d02fe0cac0a45345a68a3a4c23391851bb94d367f98304a69711241ff83d8a69304340d95345878611745e88bd309a6100c44c83ed002e01d49a285b5268f1a8434793470892130a9a3c6a10d1e15cc1ed84c2a68b100c1e1889909a64cac277831b00e606642b09343885212129a0c0c709354cfe226867b09054cf62018484a677065c7ff53398756088c152529b88ae4a6a969c507214d0b6e17f92d2823703ec446411382360b6c089524986021b92039c0732491115622a83d8a66f11ac23684d8a66b1d243215333881e04a427a532b88064caa998c025003603b289fc051227e07c2997c2190dcf41ac373532d837a07c2995c4d309d94ca693982c2a1f343e40a35327913a157a925c0172495424615d8589042a27ca544c46d09090f7e22883de94a70144076802503dd291e23190d0946f02f444f40fd88e2437a064c0fd0191283639c87370b39282635686e4933b26746fa8dfd0b0637fa4cec99d0b12162c720499d9c3a161470d499ba33e01541ef433f868e0d3419f8a889333266c19d89990662267219dc99b066a0cec51b45db8bb628342e28a08946b02f401b81392122026a4cdc99b146a0d0c5234a4b82f20dc2521d32714a6290c1988a4aa64f4c9c523833d146d4c9e19b834514694c9607f819ea61b038c9864623830206ba30dc61b082a188a991d15900554c860b984bf00a603ba98fc03500662fba98ec1790e62150a98dc59d2633093c2d153178b1616146cd5315a11e026a801c3d12006075a989c6dd0dae13c2988c05b00be321a56bcad7241606c2461c3bd1185198e36d86d90cc54c3636682d69afb35f42c58dc0a5030e441c690cea48f12d48a147b985821a263dc8688940307dc5004add80be118c05549cf8d5e4a022efc5cd139d176e2ee85c915b9171e2e385db0bbe289a8d6c6db0db219628bac05101cd42a62c1858517dd422e22384411861042e00c801702153f6e237867509053c360c085609d5320d4900454980be0fa22a1c54308521522731c06504052fee238848497f31d242ad485b816a15947ed92d90a7d05f60be92fa8fbf091c7ef8017040709cc43c41a98032027a02bcf0d1e2e015c42d8d7d04063384988867f1e4e111c3408f2b261a199405b8dfd08e2422c731803703522fec5fc90a901363c043e3870b0e261f7c7798179075e06cc8ba8549021a491c75450a984720904779827302f20ebc05981b3053a01bc78fc31704553c3642d8d7d0406338498886791e524c3405b8dfd08e2422c7318037035246141398f0d016602d41df8461004206040c593051d513c0622390a90135015e42d8d7d04063384988867f1e4e111c3408f2b016e37f4238908b1cc606a4224844b09023c0478b80570e2220e480590e71e3e065c8d6531190b635f41018ce1016e37f4238848b09120fd442d8d7d0406338405b8dfd08e2437c78b84452116398c01b81a9089211347808f27240220f43e6809b047209047798273075e0a82101cbfb17f2080c987c12f081e0234245829b036206640c990268407103c101812f011a06c414d848aa3af059c3a250d180be0f9a101cbf91e3e080c754818d17f6062481391b6840743446fe846710b635f48eb80491e021104101908b1cc6024491385010fe6108c207848b261b19fc33c8f270be23ca2868c85b1afa475c0248f010882422c7318037035243448c6847125f23c7c0c08ea90a0222e48e88fe510be103c87d8f17094a472429c86171e4e113424251d7881e475a8adc1810332064c055902704d2456c0d1829ca60f144c0c78560a3af122c246812f01120234010917d852e22f6148823084072fec1de83bf1e023c342058449009211ac035917d07e20f6404584870d92080c45e485b90b6453478b51b9a322035c19e8538a2bb1c6429c485ba37220e4805908b1cc606a422793071e4e110c42d816302ea3aa477984ff0e3214e424e84a51e02102402783d890b74c1c7938443089e46e441c900b0fc220cc7f2908b1cc6216c6708031035240cc04f8f01003212948ae8ea925fe))) (q (q (ReplayFast.packedGroup 6 0x40162269004a757055475f874b831609cc3a55295a52a45da933c5ff24cd43b61e290eca033100c80c53a98dfa1cf29d3c60504654b2623583ff090d3fa6196822e8aaf19e47f441b98aae3d941e084492366364c05b8e13259206e29d2c471089212129d1c0b71c2619e40dcc1b91ec14e861df84f908be1fda9cfc4091fa94e761fd929ca73715fc1eb52a58a264a92948c50d02ce436a2abc55723fe364a2abc0b70aae384a92ec4f90a7147562ff8230827f04fc8ea50d1a5220f42439c44f20691ff61fc90d08f73134c27745e588da12222abc471089219fc2048486837306e427ec8ab1df113ee27c925c83733d9c0dc82151cc633da0dcc585047e00e422385f10cce187444387fd03a606e4009800b03ae222c3e68853106e220c428883f0122307c610887319ee398c70984690fee155c7a4806b080a11ac1f890fb0b523d4c2f291a509fa13ec18086af0f71155e90485af23123cfc1f5864307ea11242ab8a891eb521ce05b8e1304e61acc7a4882187f6462240bc5f10cce187234ac69522451d2e23880b48adb205c439856c8cc30e0437b831f10421d2a32dc6610862196a830d38b20c2273a9ccc0c1028104760b0811d031206aa96ec4d50ac11c6e13a92dc8deb1bd438d5397829a05446d953958d9a038c92d53938d56175c18486e2a7230c242ee86e8a71f12dc16a4555870215529c6c4e901cd4e2e35782bea7130c2c9c3c6c705a549263579248a70b08940f6538387261d82829c39920a60afa9c0cfdd03a91d3637b874ca6ff0c3436581e105ad155637b85550e992016181880504314df618882d4a6f70c4436082d2a6f319e486f53778d3616729bac67d26e71cbc31c53718e7218e284ac17921294dbe223809aa6db20dc42553658806122a846c04521191d5e3ab81990ac94d663b08389072a4472841c46d21054d2602382c5044e07a2987c4d30abd4bb639b86a4a37b141c2368564a2f30bec8948321045d456e0b492eca2270c7411950b5889e2a223cec79d03652ab618782d0954b11cc8de4a1780be46224fec27d0d6521b611d809a908b04a404642598636225a042ca1722b6340433c8f8b0d023e347c280850cca21b44228f6f07f611842d7805d246e210442388490f8a22543d987c1154a0a744fe8aad0bd6190c10a87470e923c0c7bf825908da367424280b7085242d470e4aa58cca09a48278649154a1de45654845942e456c680846b108a12142278d9d016e09cc70e484588d6285c8ad88451a0121b650b86790d021994042915b1a020a4c14c886c9433005c889486d891a3e2c7c2886d1ede0fec2d792371432211c36f87b30bd64d649874af38042169c1f84a199f0a0fec8c182310b42169c5694a17a2b6340433c8f8b0d023e347c280850cca0fd48bc84031ede11842d79237108e22549b289fd0532285c32185ef046200847fe887926da367250bc665010a19e43408f8d22b634041fa91791f0a100c7c58f6f08c216bc91b8847112a4d944fe847f09021dc43b38a170bae0ebc50c895515fe2bcc37e9066943316cc347869b0ae61cf457c4a179f0a3e2c7b785af142e23a450c85b30dfa1a3c1d7873c93fb3e2c7c28f6f0b5e48dc42487c1108e225442087c500ba118414e8aad0c861dc43b989fc955b08e420a824704863674781802f01360854041814b269127f64fe8aad0bae16cc2b98aaaa6cb19941348293209e19248ccc7710ee62ab28bcc6791f163e148cc85af22f14c3e10a8f028c8f1de4323519987ea456c68086791f163e1433291991b3a437478182150bd621f441f9179246f11847425199a2b634049b683f522b6340433c8f8b1f0a0214332827310f21acc00b802100b23dbc8c488470f6617ac2f182150afe4664781517988063dba8a0c46122823a128adc085205f04bc9804c33808e490a021c0431ff528fe2358405147301ac1f847bf8ae616ca042c08507ea3e1414887bf1a020fec7b7886d88d621163598e1d090a113c3e9c0b71b391efe04283f50cf20a5c14887bf010a0fd451c8f770cf23e2c3408f8d1f0a0a5c1488c3118663dbc80f85af261e3dfc24693650e9208cc8288b008f7f11ac03587d2810b19e414b8291108a38743df8d01025e021402c805f1ede11ac20287d387e23f3c2d385790461021614d81b314723ddc14b87bf1a024d9c6ce8445044a3c0c01c86791f161a047c68f85029602140b88f3b0e821c5411d809b14b61f0c202883f23123dba042c7bf1a020a6c6188c33223a02148bc8ec6810b0a6c3408a390f7e340488e81811cfa052c33c8f8b108a38742348f771f1a0a5c1488c31186613fc05e8085026a1fcc3f787d310d6456c7bf936517f1021600d8085091a08c23dfc8451c3a28e47bb86791f163e1414d8297041e016c05b8d9d1fbe113c81780a3005a012c781814b02ea058c73e8f3b1d8e02f415d84ff0f7e04340d88181026a1fc44219189267a3dba3dfc0830f7e034a422ca391eee19e47c586811f1a3e14148847110f21acc05a819700b23dbc0c08f7f231211849b284f90e922114436855a947319e47c58f8505360a5c14891cf1b3a28fc51c8d0126e206cc0d8816702e606047638e7d246e4dbc7b7523788c216bc02e80b707d2387442092b50fde48dc7bf53719a0200bc2258f85041e043499e8f6f08c216bc02e83e90f7b) (ReplayFast.packedGroup 6 0x2d41c382a0a433006490c53c385620ad40f853c184460b240f553bfa01a026a0cec06d03394ef616593bb82e24ee61d78374a76f10a421b8638a3e701448f981eb25ca07c410e8223275e0ad48f851f385620b248f982f7276b01bc8b953b380e23ffc0c8917287e71b6c36e807107e54ec60a981591959423e04d908f079d4ebe13d8195015d4eb627f84f919994eae90087ed261518d612f87390c694e8e900908f1ec94e662ff82490c6d4e2e12f8c4698cb1094632538988c247329c2c5010fed4dc60f592e5052202ca9b0c05d18014a261119288a6af0ac41598372a69f0adc1598146a21f103c87d474582ce062c8878744a67f05e439c8457058d4cb62d79236a62b030402882cb01dd483e28b920ea61b08d48ee8230a5f30144165932ca5b711ac2018486a5af47d480252d588f6065c05a52c9803a00a40f45289858a07aa93bc6cb05a54936346869b0b4547c685291f0a48b1b7408382fa86270a7c1508313045549062ff82351ea648928b5c46522d548ee1fb83d0a41316bc58fc66b0e922c7a8f4c6c30b45478e16581eaa1a3010486851c984824d5a500c3031401045e17f8116a32b00fc8e4424d888609328c9c09523290cfe04a919281430994050433b867e0cea8f0c501247528d60a68a34a3bf01048f051cb875e477a830c42123951ff623187fc8bb70c0483045c78b8e176a8dfc68121bd46960209208a33b00cc8f147b1855a1ec28c8c03f233922d615488b48803094c200518d88924b228b0c3012715152623185488e9b0e043a6515188da4cfa22cc24b269d05f622c817ca1a7113c05150a3887e4a2283ec35b25ad3fbe18092da850f11f41434f678a1e49127b2c445234922860c788a09ec305448c84f5b887e45441e8436186c24e227a9c5ff23d1115602784549e93181c9204ef9861e4c326c9c6c7214531be35e86ee98cb10c431c4c518cfe18e2623c45726e130d61d782a4983311bc86f4c0187ee46225e7c06b080a21ca5ccc3f509152d962369004964b11ac80242c78a1a1512102c50d02ce15120c4c0c1023e0ebc0b0915b064a091421b9399046a0dac11981890042006c1638204947315a45fc48998d9616723d5c27505410a9e1e1889883ab09d487c404ba0fa196200ac093054e2c940258b99016e2d947a98c5103aa30d4224804908164b5489e8067093a0bcc3d591f71472311c1df8015237e2f3a00ac2af055a0aa401b815b002a035a3d5c04b173202dc5b281d5186a102c96a804900b2017c0458c471b2628e20eac1d500962e6405b8b6518ca3d4c6288445012600ec3d5805900be311c235840515e642345e7815b18321f8441c919d0afe162460087db808e4e123d5c03b077a319415782ad0f561f6c6378c47080a01ac8468bcf02b63062637c3bd00760abc15687ab1066111459282a71df20fdc7a49209240231bc6008bcf0cfe442c112812321a53d4e0258b99016e2d940498e77188e017c2078e77188e122c33f8c6518de3d248b18c349e93111c1df82af055a00ec2c183f724ed3cfe41983d09df30efc15782ad005a012402387ab186a300441992089d7f06341d381ae9cef11ac20290fa9b2715cc7e74cf780a24d825f3c269207d00563f08014809707540499367089e2d947ef90230146016c016804b186a2f3c1de8be698330abc15484a501ad2f9e15782ad0f5e1fc4155814b02ee058c5f341d583aa091c5cc41d583aa02dc5b241d583aa090c60041d59b26091c5cc803904720ab41548c190f961ffc67b81d49833091c5cc8447007207141228c1904722c94153809b029605648b08bce9c27102c96a4d93849231ba67bc58518c92f9e5f3919118a128e62358a389843112c5fd4c1f8a0e14fa08fc165064606340a0406780ce022408f808a80cf01a40338fe7204e02320a1c18f028515b6122832104e208ba0a1c51302ca050a200c5ff064208ca087c10f19ee019479f840b08922a240878cf7025e043c67b80651e7e102c96a8049227a1b242008089011a019c37784f30956136227ec23f01350616225933c80cb043c67b840f021e33dc27e8e1300ca4a8c7ad92f91d7e14048c6818108e206146c9844100763d8484690fb1cee3d4c8e485831eca11345fd44fd821e33dc0c28d93088200ec27e806b08d6101487d8f53211a39dc252815b025e1214044844d008e3d9477c9289047e4c5227ec10f19ee103c7a4856d1ec20fdc0878cf7030a364c220803b09fa210441a92091df221ce0238fee89fb017c27e456d80be3d841fb8017004215b4419883f09f915b67b083f7030a364c220803b021e33dc90483d11df215fc2c18225249a3d9227ecf6123123d9c0dcc679091506de2d78880830b0614087840f19ed06160878cf726ce04bc04682970915060e033933709e5043e27e8d93021e3afc0b7c16310e5043e27e8d93021e1f7c709410f812a13f46c981b91e7e00d41de8c1f1842016c439814b02ee05bc86e8f531cee3be421e84a509fe02f49d1883310723f943d587e120164c2c44f81b701aa14cc0c18185021e15b29d1c4fd1b2621cc0dc8f3f02ee3d4c21e90dd1df200d48f18f6089fb02dc7098471200a3d949d184fd21be3d4a27ec0b71c2611c48028f6503723cfc9d584fd0f8e20dc8098f6089fb02dc7098471200a3d940dc8f3f088200d404d823f09f9)) (q (ReplayFast.packedGroup 6 0x26c0a581b30e36150e2a185f1283234622a1c58320225004333870b0a8634626f7c70b28d5150ea388542867f51f419f4bbb80e60a9a19fc33f048208e41dd803b088202441de82a50542088c10e80b716ba2d6c67894250e3609c468a8d2705f617c40808d1d09f620cc1e892010afe4f5c65d433fa8fa0cfa42dc2b906d90cfe42d83bb007611049d180b719761c6c69385f108d2049c0d981b1029605840c0809b199e0cfc3e1485b87761104a3780b71a2a437c2368d1d208632ec8f09473199d1836340947d0076110430583c90c1a26741e8883d0f9a20ec2b383bb17764ce46f78239047e0a9415081ff04ea08ac70083190be2199c42d87a89bdf110401d860d0c160f244ce947d07a220f43e68bbb26721f042d083bb01363d940a5815502be51540d9810d1e7e2baca0094690be22ef46ee81891bdd51a6a3e860d0076110430583c9133a0f4441e87c10f9a2eec99c809b02be0eec0a581b3021a3cfc9fcc27528b12bae385852f0a5a1ea42748aea9e7f00ec2208df31e7e326a99ccbb51bfa515411f809b1eca05540af8dd91bd606247064bbb8c1a2eec11f82411bf250946f94bbb877651f4306803b0882182c1e4899d07a220f43e687c11776026c0a581b3021a51ec01d84411bf2328479fc21527f12eee1dd8dfd1c62509411f8e0d0136410c0ac8dd88c1b1a0438d947d0076110479f858307a220ec3d9946904720eec15282a1041e088c10e93390bde17c43068bbb177a17b40de82710dbe08d417d87a7020221fa99cc441077651f479f858300760f44419883b0ace1ecc38d948128d208e4152820f28de0874111933904720a84220809117762ef413882fb020238f49d084031c55520638d947d0076110479f858307a220cc41f883b0f66159ca3482410472160ca3e83bb054a083ca4090df284a11ac64d8e1126c2381a07fc0ff035d520671a947f8be24ce633385ed0c321b7c38587a89e7f51f4a34824104720eec01d844101220ef45d98bb51c1a1a040de871b267215b41528e43043a17c417d81011c72509471892f909f63cfaa12d46f263a139c85c410188da064c24481b1085204042b052f98be209047068239088202441de857f0c2e4be46ec920102b6105c41987f709f613fc71c8deb03265092a3ec3f528df1a0424554698e3651a4a3794770d0251ee1dd803b0882160c1e8883d0f9a026c0a581b309165066a0c90dea8df00ec22094690b060f4441e87cd013620ec2b3871b02be0554a3c901128021994a3754798bde17c470884591bdd51de6508e3528eb17c43339152a8d31c6c1dd803b08820ef47218681091617c4a348e3121be11b471c90431bb24c0c6f5947382ce50640d954698be2110404883bd27463764a3484fb1c724a946f584ff0996100c713547189d21ea2a37c70b02960eec0d987a909d6122aa36c257277951ae27587a8a8d300ec22087c30136052c84f5467a70a333aa32d3db1c21518e048883b106620f42b387f70f9a1884292809aa41f483c0a454618896228a311c14b0c4541060919040a8bf3f9c8da545d84ae0a928e4c15f2391516e26984730ac1516612282a0a8af162c31053f9a7f24f9aa2ac42d084e1222a29cbab175a465a267c03b02b6129412684cf1ec9514629f9081896a4202a27c44b1fb5133e21087c920161f1c41b843f099d513601d853f0a8a12740a5908e82db14340b685449f4f3e9c1fb8fcaa897511c6875449997e129468c53cd85964f32a23c3f907ee349a88fc44b223d3e5e7cb94291d9951162258c1ea467026c2bf9232a88710ac32e5303829a50a498154418be2199c80841b78b0606da91dc4410076160c91d41b7888200ec33383f7036d4f2e0b393caa2bb129427c915c835b05940d6543f896e150aa1ec1bd049605e4118842b0a8906ee15681baa87705cc2a15439824e05cc2a181ad06c203aaa0bc127096e505aa1bc15b0e223c02870c05121c150d622f938489ab0ac4076410b89aa042aa19c6c30b4950c60bc8542a85f1824118430b86160beaa16c4ff232950ae419942988ca4e12a13c17322fd509622c832502ca10dc0a25423a15a186aa0fd20110c6507aa10c4e70365506e804858b047a506aa0fc4ff094a0544299541d8dba1b642b1541b8e324fa2a0cc4e722ed505e0b980e8a82b049c0b882cb01d5504e38c81570a6d50460b8940f875a06caa06d2011aad502e36b84f2a813140494e5407a70e03aaa02ca3d26c62792a01d3f70469500621f83d1204a18829ffc49d24f94ff62f884faa7f720dc93e53f98016020a9fbc31d0271132e2f884610fed128e2f884611031127e251849f09954fd61c487609ecf12b47b353f38e922b927b3c0c31ecd073e15d81cea7e313dc2b253ef8be2187a529c2c914a54fb6214855ea7d70d8c0f753e99076159c30d51eb812a47aa9f3c58b21a14f962c58f5aa7c70ac415a81ee85a30774186836305a1480e0209202a7c302fc8ba421f844e087c17d53df81fe0bea9edc1bd27b54f7641f9188a25300ac05f9128a7b7092c67b53d98be23d6a9e8c047044e4f429ebc24b25f10fce23b83f2a7ab04fc11b53d3837a0c94125822ea7a30b240f453cf8ace18829e6c0c102d245d29e5c50d02894e1604a9384a7930c941b853c7a48e150439b9142a48f15149238542a4a3143492853c584f6) (ReplayFast.packedGroup 6 0x8e412c8ef300ca272c3d58ef6939719b401d844107a220cc41f883b0ace17c430c87111dde02dc66b8e77142e3bb212cc2390f5608fc6f98057007611041e8883b0ace20cc04883bd04b239a479885f108d2199c30c87f7139605e40b28f1d1d5e1474a0f49cb877a024411f82591e6217c401d84411be60f4441984690fee13dc41d85670472015c33386190e1602dc673860b0792168404c8fe50f9e26b44e3837109020c944dd85450a3a272a12cc4410c160f242d08239047e37cc01d83d11076159c02b8099016e20cc7f287cf0cda09640bc81651392272c38886190be2418473349cb9cc22fd45fb8ea7244e3c5409781b10302064c0cc9027011a0a74202826915ba3c224e4cce519ba17c4388861884b326a40d989bb0f0a1e2c4e58259139102fe19f8a35007611048ad8e0329220f4441e80b70f9a026c0a5949d017e043c0a9815f181a19e423790df1a36315462b9204981b19e423791b121be346c76b8123008a08a491640bf867e28d4a4e803b0882456c701949107a220f43e6809b029620ec2b380b7294602fc336861d0c3617bc38987110cf211bc86f91ad19da303490240bf876a0e9c0a5867908de437ca508123008a48ac00f82b7017e021c9028fd9051e1b6432d54a3867e28d4a4e803b0882456ca4883d110761ecc2b3860b07921684a51866d0c3619e48d88ab7041e52963bf85eca9470cfc51a949d007611048ad8e0329220f4441e87cd0136052c05b867908de437c41894a199e2057c68a549d807611048ad8e0329220f4441e87cd0136052c41d8567016e5274087815f293e5284a208c7718f2481469754a198da31ac9028d28a93f00ec220883d0f9a026c0a5883b0ace526ca208d2f20823ee2a4ec03b08820f4441e87cd0136052c41d856727b2524ca4e866d0c361c4c60e8cf518364812a4ecc6718d248146935493a92619b430d87130e2233d48208f508ab702a42ad5487848a09d48a3829d036a521aa4dc8311a5152661d7909ea92f091453454939062349aa48c58b2777160c02b515b8c160f242d0803b088202441de8239047e09047018ef300ca160c33683d1107620cc2b380b719ae456c77b867908de09d4302914715aa19740e181c1080a16da8adc5f108d218643fb870b0e2213dc88f8eee9c070ebc6fec171213d37ce2c18c188f5719e43d54c19847e015a0c4d15b0866062251ac60b0792168419f803b088226741e8883b107a159c3e68df3075e4eec6fe809b146a19947018e451bbe199c9d18c189c07199430583c9133a4fe4a494a3582960ebc30e861b0842091451a8a5e9bfb37cc9dd83af0076110430583c9133a0f4441d85670b420cfc11f94911bfa380c6e7814b02f219b46fc87112243418430c4df38076110430583c9133a0f4441e87cd1076159c19f8df30136448433294971c8a043c333815f1833392c60c8e36a92f199401d844107a220f43e6809b0cda524c706846f02be437c71851218c3a186c2f89497021e392ca4a9120a92f1c4c3888e111c1252562379378a77700ec220860b079226741e8883b0ace168419f83af02e252441d7803b08820f4441d8567067e09149dd8665054209d4a498e450cce392aa49c66d27b2390a9ddc3af149e187430d8a690be21c2c9dd889b14d61dfc33c8e4aa92308fc6fe8e030cda02644d489c70cf226ec70087850be2186251ac70b048a293c1b88785063a0c946ef8a351be137ce11f82411be5523e0ac815f1d19523678e93a31cd1522e2178429090d522604d8cdd02be335aa03c12702e612dca03943ea90f083c9f353ff8076110404883bd0cd217c430f8f01110e052c41b93ff257145fe060917ea90b33b49d18cb08df71cf437d86ff2907090c11a54818cd251fe2f8947aa7d3162c9f49008a8f71c4ca39c1591e0151c60609416a8d719a49f75469a1be05cc8bb5461821a42e2a2cc3af28b14f6633493d8a8bb056404d51e384ae478aa26c71302a63c02a0cc3af28b94ce611291b6a1ef1b5c36c87a6a037402402b433f867e3cfe207946e96831a5c2ce4aeb825e42e2306d34928bd150e6ec93a31c610cfe306833f28fa0eec01d84410d0202dc2a18239047e0a941508ce1041e09d42c18ce507a220ec2b387b328fd150e34094550c160f242d083bb007611042a193a31e7e160c1e8883d0f9a026c0a5815502be06cc07f8aeb280217bc2f893390d0211bc1dd8275054222fc32e824520760c5c5a08fd89e7f4e8c01d844116ba338465d9009107a1f3404d815502be333c0c48cf08a8751bc34083bb0076110479f858307a220ec41e85670f9a026c0a581b301fe150c340846f114651842158b5104ea22fc32e903b20353cfe340803b0882338468a858b28c2112c86f8d27085e17c4a26870b28010cfe340833e9bdf063c0b2832521ed0cfea3e860d067e160c1dd803b08820f4441d88330ace1ecc7f28f3f1bde08e412082a5054202dc1078223043a51fc38d8b6916ce33d413882fb020203fc690816502e2334c9138cbe81ff03fc0d94defa8de515401d844107a220f43e683bb016e026c7b2814b02aa057c0d98def28021c6c2f89339997e2da467a818919a53cfe2c1803b08820f4441d87b30ace0eec79f823904820a9405b820f0e3651fc68c942519e93cfea378583007611041e8883d0f9a20ec2b383bb016e)))) (q (q (q (ReplayFast.packedGroup 6 0x7c40f592e526c2007410e927f1c0d101611c8101017e0cfc01d8441075e10142c183d1107620cc41c85671fca1f843098ddf0e36392c12c870b1836052c0bc81651c6e37c425280bd1ec2035c18e885a98370ebc1b88bab063a0c9471b8f611be12eb6220871102b644825d5c3af035e112c1b8816d071a3152309c4050cda00ec220858307a220e43f088331fca20ec2b383af048208e408080bf067e182c1e483bd037a1c6c2b68c1b0e16184c3888df3029605e40b28bab1bae2eb471a8de7017a50a4717846d02720db4a41822f05720b34162842b086e181c304945301ae135e244859d0d4a1274148921909ad04e618e8327026604e43ae818127e137ce38581bd0ada0ebc9dc837126ae0b141928c55034e2eb462bc0ff05f5315622580ff035e43fc0cf4c1b8e3606f430c8259084217bca3c8ddd2906053405e93f68c1f043406c4405875e08e408080bf067e00ec2208e451bb21c6c72185f10cd210141e8883b1072159c3f086190e161c44718817914964ee419282b9058a37ac09680bd01ae1274a184405817e1c6c72181bd0ada2ed45d983af047215fc94481a705f64be4718817901fd069e10e826f053904b60de856d176a2ecc0a5815b029a38c46f593d30a1a03148cb4101817e0cfc01d8441080a0404096858307a202dc41d883d0ace1f34a20809b034e183c087815f0e3634bca4f8c7718f2306a307c25705962fd438d8d2e834f00ec220812d0b060f4441e87cd0136052c41d85670cda186c38587130c1e1c6c12181a68c1f095c16593b8825b1c6c096803b0882183c1e8883d016e1f3404d814b18aa31b46358d291836526a62ac03b08820f4441e87cd0136052c41d856727b231a463394931836349a307c12d0c1e02dc6948bf782460894980460f8afe00ec2208091077a2fdc385860f0e261c447af8f4d08d205cc51a943b09ee12749fd884a97ef06f412187db17ee307605b8d2697ef00ec2f884690cd23c0405b94a11397112c9ff412d8e3600ec12b817105964ee438593d70afe500405b85f117ea349a080c405017e0cfc01d8441020204b42c183d11076159ca20871b13952b563858a34939738444e58e4a825b040420280bf067e3914706812d0e36390a096c051007617c433491c9289a38c4a388dea8203101405f803b065e0ebc12b817105964ee41b5870b025a160ca0085f10201101605f833f047209042028ad500ca2fdc38d81a69837048c418d0bb220d069e01d84410b060f44419883f1076159c032805110620e9c1da8c55034e05cc05b8c0d1836307462b8cf498ab0ed41d3803b0882160c1e8883b0ace20cc0288091077a02dc62a8c1b183a33d40918c57844a46d262ac2590e16315a418c03b0882160c1e88833107e20ec2b38065077a20c40b980b7181a306c60e8cf50246089414e822500a206f49e882712369303612c871118a920c604880b7181a315c4188cf498af20fc2f8846904b21fdc38884f7146a31566768bcf142e3d02606c60b0e161d0412c904119e92fde120803b088202441de81bd0e363d7c2f884690cd22fdc2bf83d1107620cc2b387f70c3213dc3858711223e3d325fbc2390fb602dc6784ad5817e0cfc11c82cb02e24ee41d7836b0dfe182c56a4bf580a2048c1129111220d2b561d793d70d86410c39d4ab78be219a430c4405848202fc19f803b088204b42c183d11076159c20280650e36384412c870b0e2238240b9943e946b112c2a244058076110405f8241025a160c1e8883b0ace08e41d7817105964ee41b5870b04b2040638d810084b317c4333861882030acc165817128ca2ef4111821d06420402096cbb3176a38340de93db02e20b2c2b68223043a040684993e105f502fe19f860b007611041e485a1146a02fc12c949107a220ec41e80b70ace1f3404d8101288204b41d782c70cf211bc86f8bf5007611041e8883b0ace19b430d8ad50e26103ca42412d820200ec220825929220f4441e87cd013620ec3d98567016e182c1e485a1025a101433c846f2362437c1078ab717eb523c0874ab78cda186ca528ab6939719b4389861a880b0964a4880b7020204b4220860b0792168433c846f21be521ca46866d292d0dd63858a4f27721dfc44d8a6a825b00ec22083d11076159ca20883d0f9a026c09682c7858e043c0ac8ea0858f052c336861b0e161c4c3888e751ea2053422582c71d7904b601d844107a220ec2b39441107a1f3404d814b0c160f242d084051a5e3a849d1814d048a3ee47748375064a06cc39b836b025a0b5a202c66d080a186a1bac1b328623be41228374880b0914527878514bd040601d844104b252441e8883d0f9a026c08083af13964f643d5867908de437c20293a302b23d32202d0791d0d040612c949100ae00ec22083d1107a1f3404d80b70c160f242d08405290e09d4302867908de46c486f865f235a083ca5093e7036a433c1599051071e04048134405807611041e8883d0f9a026c20287ab27b2272e08781591d351eae74c81591ebd101601d844107a220f43e6809b029620ec2b380b7080a17c49ec86211d361c2c0a6824506e20c9477144059a4e09142078a5684b3182c1e485a1047208fc1208df304b20ebc1da8ef300ca19b44e58ef704ea18148a3867908de19740e181c115aa0a7c8438405045509666f98241047e) (ReplayFast.packedGroup 6 0xff42c18241047e08e41fa833f088202441de86f3025e122c246808d052208c4309c0210c251bce66b8ce51932339c66d85f108d2199c2358185091a2bcc66e89c9046a220c19287f709fe330a309c01b01110b1e120823f047202e41fa82c71de606f43088cf1008e0894306808d03d2048c365925a8c2302dc70642c7847202e41fa860b0882380c60c82c7091612341d783c9037a069c22c91830ada520c5a08ccf05220acc65d8b5d024204e485c81b106b234540c081eb09fe15fc8ca42c7867e02e47018c1907ea0fe424680b7058d140e24681bd29060acc2459183052215b422c83af034e11ac242850306b207ac0f491f7259d140e09c80ff035e431c0cf42c7888237647138e45030a06f422c8e31290637ac252871102b60c7427f8f6125ee14e20edcef9036504e60d38121036504b6048850123da489a080c7110be2110404883bd0ad213e427d92a711060f2c55b40bfa77a05c41d782cb06d60acc9ed93d7034e0c8411186c30b3a1a5c62b40b9867e00ec22080bf020202e409681390b060f4441d883d0ace1f34a20809b0e360b1a09cc0b9020204e433c94950a86076c9d1848b081e216a0edc6790916103c05b8cba827304b405c8101017e0cfc01d813903b602dc6948375844a40ba0edc1db0a0615fc1ba86650cd2122c2078c1c86eb00ec05b83750c1b08946194503807611041e893d9107a1eac932437599e251fc69341db80763a6473884690cd21c4c8e489cb1d0d04e67228dd91c865204706412d817e1c6c01d8441017204b42c183d1107a1f3404d814b1076159ca2080bf04ae0ebc080833f0272442c332861b0e162eac0ed8ea127463ee20edc3af04ae089414e870b06e20e2c9dc93570e220dd462981db034e183209cc0b9025a04e405b803b0882160c1e8883d0f9a026c0a5883b0ace510405f825702020cfc65f8d2f274619b468c86130c3504e601d8441017204b42c183d1107a1f3404d883b0ace51041978101017e0cfc09c8ddd1c96053433694791eb504e638d80be825b02fc12b83af0172040430583c9037a15b409681a7168204e40bc850282730f2430580bf04ae06f405c812d0ada0ebc0d38b41020204e4281c0b709af32ec9d18d1482730f2430580bf04ae06f401d80b90e3604b42b683af034e2d045d587d90e164a242bf80b7280217c4693412d817e1c6c12b80b902020cfc01d8e451bb2390c9d185f127b219a4718857f02f24a240968df31e0102e608080bf067e02e409c824109ae00ec220858307a220cc41f883b0ace043c33682390e361bec05b861102961c6c0de860b07924b1422581670a06011c11285ab8fb607a4365925b0b3a41a4046910508fe442a281c03b0882160c1e8844b016e20e43f0883b0ace20cc33681c50c1602441e483bd19ea32c459f8b43198a17c42348259017a50a43fb870b0de61c3c67785030a7e11b424e910501aa035c81882b905fe0afc0f5880b041e1eec2d588808df71c6c120803b0882160c1e88833107e20ec2b3810f0cda182c16280b70c2330347a88bad1ce9135e12082390c1600ec220809107920ef40de871b1ebe17c423480b719e2011c11287db03d215fc365925b20d20f442ce808d221620cc1e3857508fe120492987f6858b06f4962844b146a150436286fa827300ec22086110b060f4441c87e11076159c41983af017208e408080bf067e182c1e481bd0e3615b40d38b4118aa052c0bc8165016e3a9c1e4860b037a15b41d781a71682160c2208091077a17c423482590fee1c2c27b8df1079206f42b683af034e2d0438d8fe5007611041de8b5116aa32dc66580bd2852344c236813906da520c11782b9059a0b1421586070c12035c26b82fa98ab0f2430580bf047206f42b6833f020202e430883af034e2d0401d84410b060f44419883b0ace02dc62a8e689683011c11287db03d20ac41668b410c1939a638d85830472110404883bd1cd23a9e68c8d2f197e19b45d64e69875e069c0de856d0be211a412c87f70e164d5c9dc8371058a0c946e88df18e22377e27f8cd49ba32d5462b4c55817e0ebc0d381bd0ada1c6c1e48bab01fe42e43858c55008e08943ed934903d22834158869705f53156220858300760f4441d856704b22da45b381208c271c2c5d54611875e02e411c80bf067e06f42b681a70c2231b4635860d016e34a2306c047044a1832308c0bf04720ebc08080b9034e00ec220861107a220ec2b381bd0ada1c6c309817902ca02dc6ef803b08820f4441d8567047217c455b8c550e22011c1129349189a313ca2f4613817e08e41d781010172069c01d84410c220f4441d8567037a15b438d80b70c26374455b8ddf9d323ecc6938bad0cca442a6e8c70b0e224d5c9dc8d15189e0b14023822528bd184e5d590b90e162adc6348c671fce349a308c71b037a08e42bf861125121f6c309817902ca307462ac44101220ef4234885b016e32ec6678c1ba3864802309c239075e069c0de856d0c25216e05b8d148fb30ebc309c0ff016e10165ae8b5b05f502e61208239020202fc0e2833f0c1600ec22083c9077a10146e88e0d021e160c33681bd0e360f44708883b106620e42f88567107e1f8430c8bad0e161c3c70492c5089628d429f814b02ce12746f180bd2852035406b8e0b05720bfc15f846d102244143ec90310172)) (q (ReplayFast.packedGroup 6 0x4f642c18f551e9a11942674b559ffe062c1f9933b0be247cc428870b16aa1c4c5a84b5587e60ebc94493b305620acc1b64b519eaa3ae49818e7090a319a42f8946b1e02220c428916b1d1e053476c4abb957201a43058239157619b45a84abb84722ae403484710eca182c01d844107922d442c183d11076159c3d9827310f24b5405a802100de01b40ca87610c16460c55d85ef0c312d4613980be957722ac8c1807f045e0ebc303820f04460acc2f691790ece1dfc345859d157502fe23880b50316060443c806d00de008400b83c9115602fc8c1807f045e10dc3038223056645e43458bc917c616749d581f1189e0d6ca1e4b4384e601a25a0c40307e12ae603484710076110455c8b410cca19a433690df0fb63ecc1e8883d0f9a026c0aa827323fa3b825a0cab900d211c401d844116821f6c1e88f5b107620f42f785670f9a186c04d870b0e261c440a5827310f202d40108231046e091409f8a351ea12d0601d949127b12ae60349185047e08e40348471007611041de8c190b060f444198ab91e2209cc43c92d5016a0084791818b0462117c75685ef27092ae641f8471077a17c4139887925aa02d402c818b23123a94a148f0a9117088c15148878bde069242dc71328d51c3e12b928888f74b5413d8197283a4a8c037847b0e1d202e184932e8fb30e5c14e470f824247c41da92b48a4709cc96a44cf8e2200ec2208091077a17c4334946b1e02220c44387f7106e148c93e433f8b1650020cec4712546065c96a819d002e00840378a1904f64f8c0f782fb05160c3c0d841a584e6460a05cc3af215d01fe45583af04e60a72034c0b907ea06e403f806901720fd419f803b088202441de848b0cca1c3c0d293390fb2160c1fe84cf1a5e32ac66085f1239251042348127021e220c3fb93cd1bbd1f6605c83f5034a4ce403f833f1a5202dc72241a58e1e02e41fa848b0cca01fc034833f07aa133c0d28fcb1f4e3a841fe91811a5d069605c83f5091619943878069067e01fc1ea84cf007611041de85f123921874087888b0fb20ebc3e6809b0296055429781af213e396c0c781a48e1f01fc03480b907ea0cfc40593390e1e3ed41fe8d1a8e1f061438785831a52214e1fc8fa2901702e41fa848b0cca01fc034833f07aa1c3c7da8fb907fa0fdca208d1b1f2a221c3ec812f236e28fc429849d09ea083c2d491a08e1f0fd424586650896061487d8fa7085e17c42208ab90c390f562c585831e5506962f880911e02187c0ad888309f63a5203fc06901720fd401d84410916199433c807f2672202c0d2871110b6160c1fe83f70c36221c4458567106e1f341ea809b093a148c0a5815f02aa1c3c6699449262a33d2387c3f5088202441de85f10ff2117423484850e1e325c64f8429167f063ca2d485b834a1c4405c83f500fe4ce424586790cca01a401d885b1a4e17c408094371e0234740aa8b3e90b706940348af90f96159c42d4af98076110404d8f65016e052c0af8e0d2932376242dc1a50e2202e41fa848b0cf201a4220946b016e390a0d2c80b01720fd403f9339091619e4332848d00d200ec220885b0b060ff41fb8d191a0e17c4a208883110e222c42888370f9a0f5404d849d0296069457c8d12901702e41fa807f2672122c33c80690896061487d842f1016160c1fe8ab92882512a405c0b907ea43ec217844b1512061403f9339091619e4332848d00d2202c3858713146a05e467883f91e89202e220880b1a4e34742f8946b1106214457cd1a722d5202e1fc80b71c4d01fe05c83f5091619e43328069067e182c01d84410792168440587111682133c30d888b0fb21f3404d814b0a52297c57c8297053246dc50a81b3213e01fc0988cbb0bc2225c57b4b4188820f2c3ed87d928d5202e05c83f500d2122c33c880b0c160f242d08665007611045a0812f236e0a5c14d81b30296026c3e585671686160c5278a5f0f0a186a5a1cfb31e2e17c42c5861c968302e41fa8069091619e4405860b07921684332848d067e00ec22083bd10b6160c1fe83f728ee346468384690be251042358af31106222c3ec88510f9a127404d814b034a344c3a4938522d6190c66582690b9e3afc1188761052e288a0d2c46b090a10a45a88aa5054e134ca2d932b041613bc2af81a5033242f46e8485b9a2a02dc718480b8916199401d8441089643ec217880b029605e404d885b0f961f1c2f88567106e1f6c1ea92830c352cfe65d92a5199d2ae601d8441110e222c41b87cd07aa461c04d49c995f22c5c3c58ab890b700ec220809b0f96159c78090110c3a1c4c2c58ef2901710bc2208a3522ee1c2c24e87d90c3651ac3edc58b0b063ca23ecc03b0882221c41b90a327760f523d5cbe917d60bea387cca91946040465046fb88ce1fda080c46502011bce388946a8a07226c0f742c7848a451a034c0b907ea06e4379823901720fd430583c9037a0b1c023822510e6183487981e9011a01a4365812305aa15b45a042c78de606f405c82c707ee0ff42c1824104720fd419f860b08820f24245848d2306520c149827104de0acc2818b4d19d6048405f90b908b206c465a8d0719920604a164503837a1234a41831d0566460c137827109160a4c0c28503021e33b467a8b4519361c442f884690272048412c814b0362220c8c9813d19891bce05c82c707ee) (ReplayFast.packedGroup 6 0x1842084c129021231e633f90fc904b4b1c9864109904a04a40848441007631e42bf83d1107a1f3405b809b029619fc6349499294131e662d8128904b04a4084844100762094718867f089a380c706815f15f331e404d482595f22ed45d98123824605cc41281b295f304a408484410076329433f844d18d238c457c8c798f8e20dc1e8857f273131a625b946898b719fc226939898af17fc9864c558a0e05cc2a04c53888200ec627c15f277e211260ac17117f30ebc0d947eb8fd60452422c71521cd04a65fc80450252103c4228089004220c6245848d22f92096091883124090d4614d81b28387070411b411d84e209bc8504109888200ec11c81c3182a313c0288109044a026433f844d054a0e5c306857f07a220ec4128f530bfe06f418e863903d21c2c15c83508213313c11c8c1503860cbc084844d0cfe3d4c2ff9045037a0acc31c826f04e21bfc98680b701822d7408e4109989e014460a81c3065e08e45d98bb51ea617fc82281bd04de19fc226863927321b0c37f935b21da4c340618515005610e42358077021212b424d4c4f838608ec02b4c15838608ec1978069079239047938575016e349208ec11d2355303611786092415184619286390e6a49020e1c0690792380c30880450472048c7ae8c15182619fc2268c0d044a08a42ff93990c72493436185a324ee070c98680c102c2039a308ce030c21310605b8cf298670ebc86f82a1035e42e42368c1d84e24c92200c271080130661d79042981b021c85d82a48c2318446784bf980d2349405b8e4097d71ce422b863a97d311a4280818717f115d6121857497930894023860d037a07a4365925b260115d61128047175a18340de81e927a21b2c2ce8697078e1a6c2ba930d04620304138932289ab0adc26a40bf84ae110401d83c9017e478c0a59232874b0e948ac4bad85620ad40f440c9844a4f6c0644b5588de2d52422c40f10892d5633c8b518c0a4052064c225008e18340de856d269207a415882cd0b3a1a5c35083c70aea46d48ac802b08b203225a1c40f10e52c8e238937895771274a22488b88d6222a55cc32521f208bc21b936a9397100c277488b88064d42185c2b10615221e13a90ce90a7487439e47db84ea445205fc0510596478c67b8025037e40c407740b1907e1f0a034c0691686438c0348b430d6602fc1fa80b128de1f6c69483f71a211f6e1fe8852817f01a405f8b4321c502fe03480bf033b09f423e90630fba0a1414386b325aa062c0108679099e10ac32e865f0b6e1a6c3af885104fa433c41382450e0a0cb205fc0b100d200ec22080bf033a11c45a192d510f202d4037818b032a221c1e885830fb6319c6348fcb139647c4340888a910f20f43e6809b0296221c1dd946f0d0229468fd84eb0365221e0a5847118ee31e477491f1029a0ed484f8ea0836f13ac8fd419d817e02c4034860b007604045a192d508e221e405a806f032a272c0db819d0446221c428868104ae43dc86f91f10d3e4b0c877419d833a01a20dbc069016200ec05f8101168611c405a887900de272c0ca92d50d6617c40db90df054608ac18c91fb007604042f88441077a0f547d18fb507a21184a3149cb87760ed4443cc6b18da42920dbc6650d020f547ad41018be2160c3338f5a817f02c40348239047e02fc5a1810108e221e442880b500de01b463b8c79032a01fc11182fa820302c44288f30817f090411f8239016201a401d844101220ef42f88b430d664b542388879016a0164037818b0202214408780b9041e02fc2c181b707a23b44a158f9c817f08e430580be90a30eec34082a082030c4c3408f2b1e4a3c4c7578465281102c605883f5037201a42389263016204045a18886820302c40348101288e09cc359944b07fa3e82080c85100d211c405883f521f611042f8866904e61acc96a80b50316524430e888313960ff41fb8d090202341a4e5c3bd1f2e0fe423094671a392146058806910a209cc443c3f5091a460a428c069230a08fc0588c1907fa0fdc66d40b180d211c43b280b104fa0a1414386790d664b54267842b0cba197c2db869b0ebd133e33c8488816301a401d8ab9157602c426785830cda221c7ad44cf80d211c46338c69168621e405a806f214a088c0cec0b91155065e0b0917e81632aec55c806908e200ec2f8866927b2160c05888790d664b5405a801f00de01b40c58195032e095c0ce8713239251347668ed308c2272a0cec03b27b2160c2f88441077a30545a88c13284e2eb20cbc76500d22ae455d80b125aa11c405a81950ec2062c43c806f002e1acc01d93d90b0615fc33485f108820ef450c93c3044647c46208c5b17c611843a49303099e29dc5e48c4f0536410a058c03b27b2160c2bf866900d211c43b2860b08820ef413d8b55032e1d84058828d04ae437c5d687410e26472459187491f5102c6134866901222944058818b033a2fa438991f310a129463b28a1925ca0a44147889b14a229dc3b98a74833b09a42f88091031606440568be923e606745a84be98cd217c46208c5b17c645ac28084a3111d067694483af23e645cc42882b105661c2c1b6419784f609dc23892a3032e005ca0e819d04460a249e191f096ab09a401d93d90b0615fc33485f100d211c422083bd26763ffc0c58b55051a095c86f8bad239251347694bad8076))) (q (q (ReplayFast.packedGroup 6 0x424220803b176e2ee46538e0f047637fc38d8e47027238cc9008833107e4d84714840326ca51bc2468e490e82460c38a829104de09c4507812100fa262a09cc71b1c8e06f422592c5030a38a402e93611082212441a87c107a20f3c2bf849d0a8214fc0b388250862437c8df8139037a083c1488083230608bc0868830827307ac92186c7003a4ea2069ccbd016e376a064c09900ce042409c80d309ae0dd406483af00d2110401d83c90b42183c1e7883b10661ecc7f2812f081e447487e81b3236e51bc24681810cca0a440b2820f130e3aac77385891592453c5514987847202f488981328c1f0f242d0849d094a3c642c4812f081e261c27a946f019e226c54644d795d6034a064c239079203241d7806908820f242d08e652406162441d88390f66402c3078e891352135c0b28e5709fe14cc29c840f28de2a8c3c28e9e93531274097840f21fa13d48db86650dbe083c2f6460f9cee52547418e9d03b7017c8ef40d3827202dc1d7809900ce08e40348441007632f40698d172402129457c883919a21f84805816501b2347c27c85390e1606cc30793b881b3063c0d740d381a601a409c80b716be2d8c0338cbd075e026411c8441007605e42259495175642e40d780ff1a561cdc086818108d206fc2a0849d079e20cc41c87cf0fc2036406a82b900120dac055838d04d2041405c41bf96be2d8c286850722864c940df856c81a704e405b806700d232f41d7809904720424220803b0792168467192030b1220ec41c87b30fc2034c68b84a515f2076c66840d396be2d8c1d7823902f21844a1289a919a230cc69690b9137602f4332810d0f16034c2bac1c70bd904e609c83750ae9183e15c860e8aeb04e403380691bb60ebc04c823900760f242d0899d15d638cc2528af91bda076e0b28325136e076c1b5413980ce01a46ed8bb9176e0ebc04c82390212110401d8575136638cc57c8ded02ca3afc09c49b3a17204c485c810d292a391c1d78179175650946538897030a38a402e93610b5e210442488350f820f44041820f0bae30d414e904f13a115d60348ca700ce376c1d780990472042401d83c90b4237fc4ce82150aea38cc57c8ded02ca0c944c7836b06e20c3483d4575933a16841d78179284a52545d589a9131e39244dd87270ef240ec3ae89cc8903061469581cf942e3432082c223043a0bea06dc18d06464f2a033c067039e08e408483c9016e02642ba823900d2110401d83c9077a02445b18b5f1c060b1468b81bd0e3634ac23481270902058466884ff01b615fc1e888330fee17bc986868d26ed036e0b081bd00a2490c06d81b1051e303411840db80a2490c10e93c1037a06044d9829104e2515417d810501b526ce01d83bd046217bc98244819a2e33cc84f83bb0e8234b438a866b1366237c4e189d508fe15a424082931a3e4a3411792a524152d561d7817116a90b160b98c690d020b125aac1af21720e3484940678212073c0348441016e380c5da8067240608ec419883f23023d1c231805f23be0fa47b185a916a9019e022806917fe2ff45e483a7081e019a5e4cbfd17fe011411c840f223a4234033848d00420e3411a4bb599c6150e05b823b19e5073e11c83c9039e150c2bacbf5059615d20e7c09900d2073c71982390212110401d8091194e150c701871b1c8e16ac08e89cb0afe0f44419883f26c24d9471449cb82c237b427f871b1c8e06f46538051077a07c492180df043a4d94a2a8e2901b64d8423080771086212c08285ef23b606c208ecbb9176e272c42883bb0239272e7078e331c921d0433591328b5701a438d8e47037a11047198e031c1e042401d86811c921d0438a85ab02c237b427f8bb50afe0f444198839107e402c9b08539108a38a424e8e3b09a6049c4e54bb582c206f402881f12486037c148822f230620c63048ad68b57383c3408e490e2a237c4d9847f0902270c2b48e3b213e446c952928d05263fa22a1c0691bfe08ec7018e0e839f31a403481ce89af103c4d641cf82e61a0460c8e0f04760b146ff4109821216ac4188543039e02dc87e84d696bb13fc29c41cf839e16ac41885430472042404c80b716ba43f405b8441077a024468a844d240212945b2883310723474805846709f24af25aed0fd1975150e41885ab039e042422083bd012237642a18e312402129411c815b106620e4805844d16ca38e427c92bd08ba40125adc16527912be690088390fc212949d580bd03024da406a45ab906243f42d548318cfe073a2d5c5ab039e0424220803b016e19fc5b28cbb1a3a437c218938b19e20564418809b23c21f1c667883702ce4a52418c431271633c45ad8b5d047208ec8fa8c6519c21c8c90691831ea6059c8ee45ab821237640e78457088200ec33f900508624e2c706815915f238342188bb5176608e411d91f518ca015c391920d037a059c98641cf821201a47208e97016e34940e78fb1274608e42d58f5d04762f2479345ab9d2e3ec490088331fca0ebc097911d036606040b2930b1dbd073e03480b71a4a3a5c220803b0b5633dc7ae815901361f2c20787ff236e4ce410788311e4e06d40e74cf780d202dc5758d248b5701a405b8d2508960f2411c8aeb1eba08ec7938225008e06f496285aa9497031c0a346118a1a05e41928a4b028e1c9c39b8025018e440411a41298bfe) (ReplayFast.packedGroup 6 0x12225a1c42909110f7624e83dc96670ad41598243045d11de038847707e12b8e0b9812724692b265268b5e8293144c15982b702912ade39c943086e7098c1b9426782ea099a553c035007e2cca507c167141d2a8e15982b1075e095c1b54a8d85660ac412e83af06d505260c7814894b708ec5268c1682830acc15b818b02ca05021b9c2b305621ce40bc837294b30ad4159920694ab18c42d2425184a2408a443c2b50566221a526c2b5056609249034505844a1412507c50d269d282e8098db093ab111c120885a87bf159c1ef45798af216d2000c101288200049ee8882939b407c3df85a703d90b1616288468ca710c4266865287bf114485f805507be15fc2c9861922864afa410c05d1041272e1fc85890b5e08548b6936093771a0424449b380ba11849ce46f388861bca4d4c057133f404c8f29360932f1c4455b498b8b5e199c1fd82150b0a45b491b47bd87f6017410a87bd2311261e184821891fb13e477f407f848601fa47bd23117d522d6400861c90db054c01c886c912349a48e848718aa2190a3fac7f510e1222621884252441214e2c284d6906323dc0e588fc837f16140df47b99476278c0e58a5e8f5b090411f8eea8e6f056415d938101351c9e29083cc8d97223c448883510860f4400091888d2f1d1c2af4647979a2f2c17d460f8afe47d2306c6970b4516ae5bc8b7705f5161e13992148a870f1c21384350c7247a431b4505808e2eb226bca6713ca173453544c1829a3ad2258c273048a0a72250cc7118e60bea0d6c18b03591206726815302be394a162c8950c850ae625b929a84d7072c2eb88b4839f168c36586c9266106fe11f85f10cce22220b6c73102d906ee39392ec83370914118411d885e10948bb90d50a89036e25880c301d1034e2e38ae315b6173450540bfa76233140a68cb080d705c439c943e80cf01ac033810900d20f2420790fd06ea46dca3785a1052e0a6c52b8a55149a1624797878b0f0a29648c58a5a80d702fc0358067021201a4220803b016e33cc06d80d32746056468b809b292a1f0c0c28d2b107e073a06dc069016e33cc220803b01b6345c0af809b0f861f1c3e4883f106e402c1e79203093a338c093811d1a1a285c38d8d2a823b100c3dc946f1a3e211469640db80d202dc6798b63088200ec225949518d205cc695868101b612741e78833107a20fc3e68a17013634340a9846b19a214347f8925081b734b4695817319e63154a1d85411a3e41dc286850b0e923344833873d02a61aec4cf89cd13b60a5c2eb899681b303640a9815f1da9036675d81551e9d02fe035806700d2110401d83c91c1e02fc06c8e332746057c6ed809b0f8e20dc1e88bf71339036605f806900d6383c0338109088200ec1e4844b01b2376c0ac809b0f861f1c2078185107e20dc2ab8e2907a2391c4ce918900b22d0a06cc0bf00d22ee45db81228193100c289945b054e066c03940bf80d2329c0358e0f00ce0424220803b017e376c9d181591c66026c3e1883f292a061472393611c5102fe05f824300761104033806900d6383c0648e3302be026c3e3883707a215fc05f8ca70212024438d85ab1c8e272c08e40c9817e01ac16240bf80d2329c0358e0f00ce0424220803b079237fc4ce82152406434441d883d00161ffc3e687c10106075c04d810d05720aec0a5815f02a6376c7198ded01d631a4225850d0182130434088530a8901ae0358375017e019c03480c901b24e8c05b8d1681b3380c03480d28193042403580bf075e095c0348441007605e4225949517561cdc05b90b9035e34ac0df8541093a0f3c419883f142e061468640bf80d2019c03580d9044a02fc06440d980d2019c06c8e332746380c6ed40d980d20424033806b04ae0ebc5dc8bb7088200ec0bc9425089652545d58e492172391c0dd8ddb136605346f680db0a1a036482385411c761d242738a5c837705e41d78257059602fc1b5821d16a904e61b180ec80d701ac084806700d2110401d83af027206ec901883d0f9a026c0a5916483773c649d18dfd1cc904e6575806a8193376c9d18aeb1c6501ae03580690212019c22080b719c6480c419883f0192034c9d18d17292a1202064c03b0882480c41e87cd0136052ca4c406b80ce0424034844100760f246538dff133a085490190d1107a002c3e687c10106026c086814b17f1019e0848067019204e403583750472025c0dd812f081e43f48db848d05360a4488e81b3046604f40bf41db8b522d420ddc069088200ec73b949503b63c3c79681bb0b5e210442388350f660f3c24e812f081e43f427a91b70cca1b7c10785ea83b7110411d8f4703b63d8a0ddcf0f142e3cb2035c1390192019c11c810900d2110401d8e0f047637fc0de871b0c1a011c1128e470afe07a41e886cb1066496c41f910700b201ac8c48e288273032404c8067021201a422080d3027202dc5da8cf30e3634ac23481bb1a2e4804252883b106620e444a883f2016285c686840326ca51bc24686651a5a1d048c1871504d20a4c29c853b154e108432341bb80d22ed438d8d2b08d206f45b085430472110401d83bd0122112c96281851a1a017c2d791891082211c4218835112a0f441e785810b0e1274250853f0a82059c6688825017a10c42f787ad21be212c33285050c8a09ac0dd413980d2019c06980c90472)) (q (ReplayFast.packedGroup 6 0x439a778c589042a434262ac4b718a93b8e22083d09dc317fc1278f53037a18dc31c85970b22209437f90ed0d4a145421c4ed98212363276bc47120093b4e13a93a69cd3077473441fd83fa00aa768c377235e0e6a75dc67509153ae6380875a933719ec96d43a78ce24b32157c2bb00050ab601d815f24b108a622692608443467c4cd86a50d9a07c20ebc2ad055e1ed2085c15115f1022609791b704520884044819903264914a059026811346dc097941d036242ec1d380890216409a0e8c42b2559000e0eb800303a13ade2c585851ee93ad622184ff012a26ca501c68d14053abe350869b0a313a9e3408b60867f010419f4ea58b92287a587c3c31d4928767538b0f143a16fc5124b0f8bae17345874ea78bba17142e88a1a9d4b11ac21c4ea18bb239ce0e580568817100c5fd4049881601247094b3f8a262cfa737c4091511120e2368482881b103c85a4183889a15ea024c049227a12ac097912d011a103463781828d931b2426186a1206139a6186938687ab3f241ea8f889ca70c449c74e4d85620c3417d4e0f872647e21bfc37f20910e8e0ee937a873f1e4c83b42d987460b641cf4e0b8f3219522bdc46f0af5265e221899680030fdc00045438782150a0d3c243034d37f61df94349be712dca1c4df1887a50b2677c46f19dd2a360ba8a8c9333113c2ab40c1818240da35cc6b913310c7e1c0831e9bd7112c5444a5b847e296a6efc46d21bd363e0de948283ab18140ea4d8b887a46426b0c095237533ce230929c982f10dc93c4287850e305c7318cf2982f0a1c2388c17225a3cea60bcc171b1e1f7c1434c179eba0ff460b8d611e8d305e2208f5d1b163bd48ce8833107e0ff460b828708f60284238805d08be477c7428f630b5209f433c9443099d362e455828698831c0421c47bd88124522143c28708123cec2078cf3006a383c02d84031e8e3d7405b8d8f089e437477a83751ec6477c3de89cb087a04343358f4f021e05dc950437588de133a143cddf1e8e362c2278d8f1c1e0a1c2038c40850f377c7a38d8b08963d3c2278d8f08923cec70780a1016e122c67986790d020dd48178a3f00ce3d8c08785a11f9e0a1c3a4856915f61a6c3ad4ddf9b16113c6c784491e7637447ae4dd9a6ca193c2af4d8b9b162a240504d8b9b16363c7078c411bb24cf47a34dd99b16155c1f08f630a96363c2458681021e3d743a485af1ba23cec70991630f7e3d3c2b49359160137461fb80669b17383c80b8f471b1649ac6794d8ba3663cec1fc805f205a1214739846f1ec6362c7a79201106620fc6008f5c9b1712142378f63091619948d98f3b2192013477a89cb1eb935f60b189fa9ac346140334d4d80661ef267bc50725bd2f3e1238234850f0a1c7ae8ef507ee2f3c7a342878b12162c7ae428588fa0a1414391f087730ee490944cb877e132a677c3c1089243aa5dac449176931e69528eb08f4b0eec3d24c1187a2218c29b463b904a18ea607c471225512ee350859e8247122c3158fd4814312ec6c580a123663cda050c4bb1b16048c7ab923d02c60282091c4bb1b1640b473781231e96129421e83bd181e382c04990dd1de2113c8518833048e3ff4051914702c63d6475b84690be24702607c4bb0fbe362a25dc4bb08e2304237bc833107e300225dcc0f1cde382c02986f71e6d014e02984ba981f303c608d0051eae01a48968f36981f382c2378c0f1e6e3d640918f4b02b61024245867f1eaa3d5c0df8ef106ea3532607ce0b0def01a47ab867f21fa3532091c12319de28c46c58c790246458c677413f863a3d4a091c123292a3d62091cf55027e382c09190df08d63d0c60786f71e6d303e4cf8f5725523582091cf55024639bc0188c0f1e6e0ff46088f4308d633dc33f8d8b1eae473c11c81009823267c33f8f56981f04fc70586f7811e358209fcf5508962fec09f84091e6d04fe09f8f5908962fec1fa8471024639bc01886f719ee362a37bd1cf047209540808f56827f112c23887dd0c0a0a0c0108023087202d409f90ce824740b46c581231c1611c437b8cf71e6d1bde0918e0b08e2437c81c84bf2166142ca1d86f720cd048e8168d8b1822303c0914d61816e362a6a6c0b719dd33de03490051ead33c633f806699c3194480e4ccf8c52497a3a2c4710e8931e679b806918f23d5a091c0b7024633ba0eac24503a91036024840c8e4f160c2f8843f077a221441a88190e4e0962032c7110e32019257cc03f15f132c600c91c698e3092c88c4c6982b6403c7b24c33942e449c6064c198852109456e8f0d148d303633385af0be211843224bffa7d607b232ac65507261d725fad3171ae92bbe2e585d515dd2a2e1c58234869f0d241a78a8a979735f45e4c5830b1235fa52bca6714ae172c5354ae3825e103c0468291091512ee20484bb227915e603a857882d714340b5854086c3410c0b98ae306c250fa5dac40b15112b068fb83da8c0f181c2cf49cf831e475a2bdc6710911081e103857b0b6d269e0de9128934717744e749a1857e49cc10d499985fe033c161433b93ae274c3b889be8673266419d833913420ccc4d1433986820ce44d34ab5956a2b04558877716152b063ba878d15812ad63c487870ede2ad25d5c051059607c25bbcd891a9a05446b045fb8bf615f237bc471237d0c7e37b831e96c3113c2f24b5588e2) (q (ReplayFast.packedGroup 6 0x29cc538877114c10d1612e832f11560cbc126825d1cc62c4451786790d460bbc17189c90b76175433f885318c208ac5fe82150b5e0d144f38a29053227ba4e4c32f04ba0acc15886b305260a3452188538d3e1a4c33f86810e791756126867f1885141634f869305660ac41b6836b02f21cea126c50504860b8c17782f105da0974731860b0a0a09342ea8405172200bc14686b3187e1a046358a2f10a62ddc61683f927b1214e30585050d261a8c2cf825d051a21e400b844908120f6a126c25d1cc61a8c34990dd049a167c9cf45d585da1a7c33c86810eba0974282828d0d660a5c14c8699145e17c4731866505620adc2ea8b851696312c01780691846214c12b8c0b28f647245e193211879214e30586a30d26167c5f98585042a27dc50d864114451756282828d04ba21e402c82e30d261a0484282970cf21a6451785f10c16199435188530b3e2b4c2ea91891082221420490a9163a1872429c2430a0b182c3518693056a0acc282859f0b3a01545d6450585c61a4c340908504ba11c433c86991cc60bbc158937104561ee42828c6b10a630123dcca6b13d2290453886078b8639ca282c25d1cc60bbc171847105624dc411582ed0d3e19e4340875d0a0a29bc52289eb13a639ca282c25d1cc60bbc171847105624dc411586930d0242143b88a5f16320ac43dc805684bb28bc33c86a30d3e1a4c17682e304ba19fc34086990eba421451f86070a0a4d9c2cf8e13139229f45bb8a6714de29ac320877314660a4c52749c998c2310c5ca8dd10109181e12e86790d3228fc349867f056a0acc14689c918c2310c123823704862e543038dd11c2630c24e4c6930d0219fc34f89c9048a1cf24e4c24304ba19fc34986a30b3e384c5bb8a2f0d0219e434c8a3f14fa0a64171908505da1a7c3ae89c913ea2aaa53ecc6b1896000461d49f785c61a4c84289ed14fa2a145438a830ee61734635425d93ee097402a82b50566090c5d6cbad14af0a44117425d8cfe097452b8c61010a2c445ca8b0b87fa019a52bc25d14ae30b40348b9094af097451785f10cca295c8a98ba71701295e349867f0d4616741718681210a19e434c825d168e2ca42c1806707ea175414b8a5693ef19fc12e8b0b176627dc98f8b4700d22ca25d9cb11176e02dc5ca49f785de0b8c11586790d321a4c34090850cfe1a8c2cf8a2f04ba2c2c4fb85d502022e045a38ba7816e2e9a4fbc2ef05da0b8c17889f696170bbc171822b0cfe1a4c351859f0d02421417686790d320974178840915a627de5d98405016e2e4212ed1b3049b19e4351869f0d260bbc17682e30d3209345a38c2d0cfe1a0486e859d18621d748428c3b04562fbc42982150532097439e89f6849b1a8c3498b0b038a168c33f82ef05c62c2c0e2822b00821a4c340908505da1a7c33c875d0d3228bc332902d049a16242ea84d702020a6412e8b1118ea1cf410a89f6849b010417782ed05c60bc46308405178e17c42c5824d1eb631341fc8185187d2c2e33f8b1716162f4e86e8056962f43745fe4b118cfe2d7a585ca2f0cca17c48a990dd167528be33c869305c619fc3409085145e2c2c588824318ce1a6435186930b3e2f4a588c2ed05e20bbc17184a118ce1a6435186930a0a167c4298c02961719e434c8a2f147e31247318c670cfe1a8c3498297044a4d9c2cf8b9b1c26374461b4a2f8cf22d9c15a82b3145e0a4414b822e945f19e417682f105de0b8c33f84a118ce0ad41588a2f042a300c86e8b9b00d230dc02a824303d128be33c868118ee0b8c349908505da1a7c3ae867f145e0a644f189eb0ee227a2517cc7705da1a7c3ae8693001a27dc39e824513c61e2c4f449f7801a28bc3b6877f0f0a2c2a4facb11162d11de1ff847693e305d497d49a183f226824f7c2b3056227c419e89f6868b0acc15889f505660ac419b834513dd2f4e2078ad28cc3287c50a8a230ee219825bbd491215230b258ec447087e2e0258dc46f22592bde2ae8395020e1d7c34e84d895572aac3bf8af68c4b19fc63290048c0f18943034a2d87121d7a512cd631b2e05446a748579b66365c2c58d788c7b15bc31e468788920f5a253c8ad114e21ec42b858d0d0e129a4eece89272e3b5243bc1c900ad04b6233812c85f30be49da487590ea05540a88d5c90eb36dc0a68e8c8ad721d42b5456f915e21dc2b749d393d6175c53749d18efa1dac4ed49c3884a10a42b24995839217824c9c77113b926464e089c30ece271240acd6b1b1a055c6d844c1884e10cc2a04481902a2644240815b0981264640a8b768dcf10bc5a145e183ee202a2efc1f7130e0c2435686e68237156408d45cb84862f4a2e3c5c7226e0a1a2e3c7150e263dda069ca2d01a6171c2e585e1144917164ca85df132217144c945df8bba177a4cac99513a617244e84b118ee21df458d4a2d81a6171c58e85cf145917462bf85d11bcd205658888151a92055c6a94815829e2052588c15909012b4e56985d5962217042ec85d5144d2c4658885cb0b9e287a588ca1b0bc22c4258cc9e30bae299258bcb19162e1dac57b45d18bae17444774de791e225d42e98968962728747e88b131d4a2c42370c52f0a5a251213bc98720d61b82057c0b71bcd01be0378277015d3c2e2c18d8c840333cc67c41fd840207f2768c3791da13bd6235912c930b01f44c24ef38e22) (ReplayFast.packedGroup 6 0xa1a057c15b029a025c06589d30cfe27740348ec3089210245fd80ae93a705340ad89d3049a3b0a4e9c097019612040a683af02b6052c0348ed516ca097c15081b3035e3b5c60e46018ce64b42257d143095e180497042c181a20b0226ac317063213ca06dc4d52286115c06d92110a8d04e609c80e8934f269c31c49c98cf6437a4d3c7250e6a43b24ccc839201620ec2b3815d0e3214e42108618930713e4388923e84ff070413f91d491131b1c16a4859817a13fc2529201106620e47f287e1201646e242ac43d0c7218dc385857f18211fb606f8aac843307dc10c450589f21412130c44f10aa40b472e844f10b23bbc01887ed050e47fc1308eeb014610f4252888902960f3c419883f13062d9405047ed889e1fb47758999014211b454484890806015c33c8eed133e3bda4ccd02d1cba216477787ed1dd61294018844f111249f4419883f0886260c0a59034930713e444492f50ad24cf40878eed1146117c7428ef70b5e015a444c3fd00ad1fb642c8eef0886113c81190331cde102411c814b01423f544cc946f0afe3bdc08786690fd9216604792a914623bac1438cd7292a3bdc0c289a91dd921569358cd690a7473c415c017051a02ca40ec4430fdb1c44a118ef28f7304141514743893a4e6a37dc8250c711a8e7b087ed1b151986304832718e1143e236850f087103c620480f08b63113480043f180ea16c41f846479ffa4712320d051046d175602e91de8b5711048ef4575816601b414f93c50209141604986fa89af01444d3411b8d5a046c42c86e4862b0c5484244a18722474a243c39127bd101635c905b05b50e06288855e8223020408843758d824df216bc6c106220b5a10dc6b703964ca410d434f86be4a4a15ac889237d052675c90770c71047612e8381149a30c4351869f0d260ac40a48b81205a43745468bbf17de169460382bb023a309c3a1871916ee2a6208ec25d070205245c08a8d149a003434f817721be122c08e917709ce4a820a4c381056a09745a3800d029203f45d3414987020974613834f185205245ed84ff001a0e0415a825d168e2934845809118624d946168c23136630dc94b8ba6869f0e0412e8c27001a13e41c08a4d2116024412e8c31056a2d1c9b28c2d184626cc26b4345a63218ca178c3f902110a3e1fc8e8484bb0a3c12e800d0d460bbc17682e305e24d9424585b707ea0d3c1a28441149a31840338c4308e212242159167094201748ef831f17f90d3e12e82b507020034351869305de0bb417182f1056240b486e844f151a168c1158489069e318458b864721220a1a1a7c26123e90d165268b94851f097415a8ac884bb0ad400682ef05da0b8c178843f04ba4374227828f080a2cec96d8b4b07ee46944198489107e11c42378b2f142e2d9a147c2b504ba40b4553843f070243745bb844f051e0f4441d87b305de0b8c11586a30d26182c2d2800d05624b6c2db8345069e2c4c50e84e509d612242378375133e199c0808bf30aea2a521bac2b117a2300c10a89f31426033c4c1434f84ba113c15a90dd07022ddc8168aa7069e0dd4633434f801a113c96d8c3f087e0f4441985f116c231642448dfd085e2f840b1934e851f00341fa83fd07f2522c2438c3f08622c3a12ec505087e182c15a83810d461a4c17782ed05c60bc40348b290b3a2e441fe90130b0620ec2b3825d278601445b9828f075e2a8c0a5817902ca2e2457c85aa851f0ac40f58b7d0baa221c5998b9b051e0d3c12c45d5801a0acc1588a4914d228f4336833117420eec527425d97221a4c1c0860b0d46167415a8b29001a0bbc171822b16f630d410a825d13c9141611c82b500d22ca45c8803507fa0404282459f8be211a442a4505910e2e6a26bc887186d0e6e3a990ee870310241a2c00d09150c7e1398b32856b003487e424d8812122a006c00d047219fc340831f056a07141a28b95049a09721a2c00d0cfe0ad43408239049a296a15ac67f001a08e415a82b3068a0e045fe4345801a08e433f8681068a093442943458cfe003411c82b505660d141c0ca570d461a4c15a82b103d207ac02a859c868b0c7c0068239056a0acc158825d06da0a4c117431f85c61a4c34090850cf21a6433f800d04721a8c177936721ba08ac811859f09ae0c7c02b8c0316762fbc569899f08062fca18fc4d70d0219fc00682390d3e1a4c15a82b3056208f418f834518250c7e00682392046437426b8b770cfe1a4c351859f05c64d9c340908505da1a7c33c875d05620c7c10a81c716d62a6c5488771152d0c7e00684d7047a08e481190dd16ee19fc34986a30b3e0bbc171936704561a0484282ed0d3e19e43ae869905660ac450f89f913e6286c5118a150602198418f83810c821dc440e89ed10560a4c1cd89fe89af19fc34986a321ba167c006823920460bbc171936704561a0484282ed0d3e19e43ae8b5f162e318463a8085042a162450f8a230ee228521a2c22f05260db40be873a84bb097411f824117d909765bd823d16f909361d78504801b093412e86790d461a7c34982ed05c60ac433f86810d32318463a875d210a00342ea86b308ee0a44146859d139207ac3dc85bf09ad003617186930d024214176869f0cf21d741a2824d0cfe0a1c63a8c610d3209747318b11145e16bc4e48299052e095c5fe8215001a28ac3b98a269393)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x386471092091c3d0b4695788248457042470d4099904a08d415291cb139e2c3c115809917262e7c116cb8f170e16bc58f8ba284572e945a280b716fd026604c8bd518da05642e24099845a08ac04c833a845b08b416887750f0e2a741a689da85a30b443b7809913810b46549834d138908b61168a6113c6299451d81f90b921abc40542c38c5218bc244422d8eea1e1c53c422b94ea29dc3b88a62844f1c8c2c886c30dae13949ad914309c2126a069c63114b2034c37c86d903c60074313862f0c6218a49ad850f044e086c217822b2262012c179840320a908ae3cb82a4843711bc21c40d38436034c113ce0f2089034e069862f1fb5034e10d86f90db2079c0f185910c4e18bc31886c30c521d7c176935b044e034a10dc21b08f20e9a10dc6270c5e007437c86d922a2411c176850f26b5034e37c86d900a2013400c81c51fd60e7c83b92c30ec621fc3b2872f0e5a1e5c907821b02fe120406989b10672176c4d2422787260bcc00e83f50a1e052411385b71ff1089e00b847507de125c8bd413981da04e49bd421b85e61d542da4219888611547ea849d0afe508c29c41ff88da122c24484e127d907f601884a5087a0ff497a41e588c2457a0eec31703fd044e37c86bb0f261cf2088c6bd0b3903963ca9046811b089c023808d1fea0c3c0f440e385fe1adc0e585d90586086c40982df0f6e044206fc6a90efa1b9206ecae715520c1c1168a8f01ba22b440380e3061e039452e8113065e4a1456c81dd15d20d2c19b89b5153e037c16887ed142207142eb82190c990776187832f250a2b641838d9313424e1c4da8a11038a0cd42eb86748227039452e822d151e038c1878ae715522b443c581131b2626841b289b514224e549428ac315b214a42eb863c8227039452e8ae7045a2a3c06e88a710de2aa4568878b15d21e8c354810f06ae0d8c54f89b50a5a1bd2072c0e315ce08b454780dd116220bc5548ad10f160b641a4834715d2364c4da40e381c628445688aa9131a2b9c1168a8f01ba22c441788af0f6e1e2c18383a105ba4172071cad115522634573822d151e0374458882f115e1edc3c5830d01c6077452e82d9060e0cbc1a4833315d2277c36380f520be0b52071c22d151e0c345688aa915ce0374458882f0f160b6419782d30d9a13d206ecaa915a21e2c183894314122b0c071898d0dca1aa43558ae915b20794508937f061a078406580dd01ca4e1c0fe832f045601e4089904d05b1079618386e50d562b643548ae90dd21a1434186cd05621b3c9c885cd15ca2b8436d8ce10ae629fc6678379140207941d080f714ba20a4563881b09260ddc4f686a481c72aa41838ad10f162824561939501c628444f78a5d27262b6419783070dca1ba49c886830d5217345728ae915c20d6c6708a9f1da229fa071caa9060e1e2c5048ac301c64dfc56c86ab0dc908b65738ad115521e2c9248aa915a222c44178ae7045a1e2c16c422d8f160c1c1a0833114ba2a7c1168a7f249222c4417875693df28249c98ac315b2079477c433386920ccc574440581ee10124f6c6ff153d0cce1998347153e26d41c6c13d071a0d3a4f4c6b7057d26861b28e688eaf0de41d0475383ba4d8a33ac219153e19361168a7e8c273104326457d8ad2396c0578d708ad7072c04089a08abb15ac37242098cb2082432f44cd8ea619dc8ec84e10f4d0e169469108843f081c2db83c7005504be20493a48113112c86c40499eee3adc77e4045881e122c097808d008a0a6c0d84045881e04bc046804528de27b2022c107008a1a44347840f09160034097808d011219e426c8fcf147d01162078049008a122c10f879f020e0e121dcc44b0a7d0e1609781b3081e12343098ae324ae103c246812f0c262b8c731819f070a08da10fc12f0092103c24580450f3e06cc3cc879b0dda19ec33a8107001a123447b8613011a27a45da846d216a101c6f5818f0eae133480f821f22b21684846857d02fe1a941938708808b103c024848b020e003424688f7025e184c0468cb113d22b8c27a8493266e44b487d848513de130c21384d9008a42340c787570aba07f48ac83a907721e8c1a782368093041c207848b001a04bc04680490dde13d424989ef011213624f7ce772302130a4f6c4ef213213ca1c2c385071a44724f4c6dd281523de21793428d2b1814867819b1fae1a523d5c0af029632b43d58ccb02be526466244878e5e0b2c131935e83ff07fc24347ab86c22cdc59c87ab198e01a46689005096e45da3d5d0b3207242fc81445fb84c623da105cb03160a1dfc55740af815e05340ad80cb012e052c1058481199604bc5fc420b841605340578159029617ec034916315d63ac22fdc0690f56331a105c14d015e0564065814b041602fc4f48cd08417082c5758286841739dc225857b221e10bc8bb8a350d8a1ce43918bd917ae04bc20784a9011a122c30986a5203e18a42fd40ff8b72413c1058878815f05340ac814b015e02dc07f8de308e244b475880691dae0a1a07fc9e901fe37b40348de50f57436c217912c832b47c4090940e81ff03f4006844b267a11c48969495075e42e40d780ff0262065417c91f10f562f745f18bdf133e2f924f5c74908ca0b162d782c5104127a639c8a3513cf10bc80249e5a48e4f1c25481ba93bb0fe403343ed8dba1b6c1f649d380d2) (ReplayFast.packedGroup 6 0x19cc0ed842d086a19cc8d681e703c2109c1e383c107860a244b790870b6e1744177820901a6259a144c1e7023a10b421a8673235a078421383c707820f0c14490870b6e1744104834912d2034e19d80d305a249342f28a2c851310b421a8673235a109c32c82890c020cec800434983c21dec2ee88eb067623ca1a3c4270ce64e6219dc435084e0f1c21687330df241ba0f3c1e1086a0f0421681e7185e0cec61c867323590cee1e083c3184a1b6c2d7866b0cfe25ba0f3c67f03cd0ce6473877f11e10cde1f18f6c83cf04740f342d185a225dc4ba877f12690c3e187895b12be1dec4ac4335849218e2187c30f12ee1e1c4bd430f8f021df44ba430d92261de448e42ed85da1ddc3c1897e85db25e43b6897685bf020446842d185a224e43bd893685a31e243c1897a856f055475842898cca10d4216865d12e20a242ee88ec84371b1c0f741e7886a109c12f89a683c307840f38427085a12141fa84890046224c67841e7884e10b42448665090a0fd40f08045078200741e1821b0452401415b902d1afa432c7ef935521ba08e408785a103cd07861e183c11ee201146828f8907f60174011842d03c236841148f8f2312211c44a80b71c42401443c8f8d04d23032114c427085a133a0f3c1e704520b7c16182d11f490b7e77481331f710b461618fc913963cba161c5f129223d6a15bcdad192637146e5899f1b9108a66608cd50266346a10dc035007e324c8168cc083cf007481690cb1d363a3474f87410b0601944b54133829e04ca0f0c01d1ff504fe2169004826710f401f885881d71b0c2ce40db84ea1a5205dc32504a64bc2026c5991b3615fc05d8d5701b636c40268f530bfe116418e86a31ad5036e2cc804d0b2228345c985971722450c22b866128a1013605d8d570b32366c2bf804d1b6203ac6b580db06563d4a075c13f0d45036e5c98b9126b6165c876857f0176355c2cc8d9b009a36c46c68591263617fc06d8db9089a143a06dcd8b1072402c0ae84a5087a13e442282271b8a1c2c114404d97262e440268167241901365c985910b2e2e448a18d8d0176355c2cc857f1ad602f40a7813f01b61a742fe872303c220cc7f281330302013407541e19b36355c22b909b007e0f4c5878da7008a0fe464640eb9fca463c28091bd1b71036e2c885970b3206f498d8c5681a7113412d8c50818f113433d8b54817719fc05d40c398de4ba205dc5991b36165c2c88b9300a2036c6d8843d024e01146468035172215fc0638dc501a60f4441988391fca402c05d849d095a4d6c061872528d9030e6d8843d1b1a1c5419b8db9254a35ac40a8b5c8177096c6d8805117262e448d18d6b09fe078407480eb004a02ec06182cb24622054a0141e1829605c46c6884516ca36e206dc127096e05cc06d40d3991a0fe422692db1b4d031e093805117262e4424380c726b6030c25680ed21c24a140f0929e818f16442cb869d0e3a1e94026d04b1ea500b615b80c726b5006600c81e30c6218a494f401983ce0fd400c8051009a00b42cc870b01a6086c5c88db11726355c6cd8dc5094a0cdc1768db88437086c06981e707ea00640288047003a00b42cc86270c5e18c4314870b0afe345467f8cbb1a521114771815b094a20e419b900b1a3a11b4914421b81a6079c00e85990c4e18bc31483f5016e08ac2388b430871034e0f383f500320144023802d0c5e18a4385857f066a086c16180d31dc620cc41c883f201612242bd847108d60b4416f830d02b602dc16e430d861a208405b8e34861b02dc71142df888202dc16f90e71c464d8471a42df9c4a4d8471e42d188820b7c168815b21ce328c6848d2105a7017c60042d19a32328450b8d0681a70cd410d82c301a6011c2cc862f0c521224238846f08d61efc168830d016e0b4a186c2d51c290b4667e8d03241233e2161c62f0c52179210dc01900a2013400e85990c4e18bc318857f14b2086c23682ed087250745c58b751706144c0c08df116f1086e3148599066a034c026821b1b320b0c237846b0f7e367c9048d94843718a4317821b085e122210dc33503ce0fd400c80d3009a007401686270c5e18a4385857f0872086c58784710f7e0c3c21e830d05a10c3e6d78db52412368a168c43d07a220cc41c883f2016439c168430da51e034c0288047009a189c3178629067231f496d830d061e354219cc33503ce0fd40f1802d0c6218a438584a502ba0cdc61a80a0866f10f427c85690a610cd60f383f500320144026802d0b32189c385857f066a2e846d08ba31aba36dc252843d05da36fc27c82270a6221d40ae857d08b2043a176c01d0c4e18bc17643358c5e18a42f2809103ce0fd400c8051008e00b42cc862f0c6218a4385857f066a0ef42208ee3106620e441f900b066e346c6608d2302b6129427c841725790cde1fa80b7091215ec238846b1c964cb471643359a0a02dc24484711c410cce05790891cf10c3e4108d5a861b11bc179c20920aa1962176c50f08da1bf49ad42df996a325450b8cbe85bb37544108ddc85a336946de8a171a7d089e21e93091b15006600c81e78c52122a04cc6d709d9006631480fd0c5e189c00e8047058610bc10d8591208a42ac00c86290d8618c4026805103ce296411387230e5a1ce406981e30036071404c908105a10b66957922719910b5605b8cf885a7)) (q (ReplayFast.packedGroup 6 0x3ac0f08785009223a416fc433084e0cda08bc0eb0092034c0f082df05e6169408b42f3878216844b5877f12d10b7e1e383c1027250cc166c9530f1625a209cc3c7078a1b5c2d289530f1a1de44b385c512d9045e4b5878512a503ae06983c101d6168407580490a3617242be81e1078e0f141e18931022e003416689390a7a24bc49586b50272239c843918b126624dc19d877112761b640dd82f3121a3fbc25381cd052e23e209cc57d12620b3449c80d30782045c042800d01d601242e483c7078a04e41b482df0376144c5f841398afa172402482cd127214f449586b5125e03ac28d82f3121a072c1ac89370bae04e21acc0eb0afa0b3449c892f05e624340e5811701a610d401486bb0e7a1bfc11b852d1266170c02b42f38afa034c0f086c726f61cf449b86f90ee224ea166c57d03c20e9c2be80d30782045c042861711f2078438980eb00921724166829711cd0b360bc83c11dd64dec0e5890c822f17242be80d303c224d42878435078e00a41e2892f0eea1e1c49d89370d76044c82585d881d71724014801d01d60b34179811706ce0da40f842f38b9200a4075801d059a2ffc197857d126201240698433084e0f0404282df121a07c435b836905e624dc19bc6ef0d7e14fa16fc36706c624e430b88f8859b15f40f082cd12720b7c1d342f3926207141e38029003a0f0c48681ef22c2421c408893310f616fc2b8858c85bf0b3407580490866109c014801d0a7e1afc72986ef03dd0b3607580490a3617242be80d303c214f4497892b059a24d43ba87871276044c49b42cd8afa24c40e28029003a0b3449b907f0a050b3635a857d01a607843b8893b0df20d3439e89330d8e16fc4868139894e3fba075c04901a60f1c1e080eb01a60f042198427078e40c429f41178afa143a024c5c9022e10d42be8049027224e2024c57d01a607841e082cd0b4224c40248711010a3e1449a85bd0ba60d22166c1e10afa0e9c1e080d3078e04440f080d307820b342e3889b005200745ff829703e10b360f0857d099d092e1b18358822f17241e081e101a6045c2e382cd06c60bcc12582de85e70e4c0f042df83c21e143c1895901a616940f08785078202143888efd052e254c48981cb11d10b360f087850f06034c21a8029059a0b7c17988bd0b4a23fc4b3849b0c2e174448b42f381a616941e082f311de23fc4b3861703923c0a179c0d30b4a07841e080850e223bf447d849b0c2e144c47542cd8782078406985c70052007417982cd17fd0bce1e081e101a6171c21a8029003a0b7c637835903e10b7e0f0877f0e1615f421a802905a20b7c1f14117886a045c2e4813981a61d041b4802906be08d208bc11702710b7e11884350052195438282348273121c0f041178b92176c1b68601022e0d8c9bd41178c02246c08b86ef01a616944b583c1003a009c35f894b05be23441798139019e39f42c28e7a85bf0f1c1e083c309d6138c843894112a225cc2e08336822f246c06985a512d61adc1e088f303963bf408b81e108660f04216895f09c615a477f81a10ac1045e1e083c511a20bcc26e86bf0986254406580f709ca0b7c08b42f391a20f0400e8027129604e417945a5878e0f042d2460181a60f1c1e081110052007444d81ef12be07843c6829712ed0db6014801d06da030c44d81f08bfb25dc3c6895e86db172406983c70782126c1b685a58d7a169224dc43500524dec1acc35904690db62ed896b120615f406981e1086a0f04014891b068207347818eeb0c2a0db44bb8231064e382c24d45db8b92034c21a80290e821aec39d86ff0bb30da411a45d18782021478181cd11fd17262be80d303c223542e485d111ba23643c2877911be238435d86f90e7517462be88d50ba207822e4c57d11aa07842e488dd0ba31e2c46c45c98afa23542da80d303c20f1c1e286d711b21e343bc88db11c2171600681bb022516d621984270a89166603e8ce8843700a400e86c30435165e7eb82368afb51542bdc299086a00a4a2a829304610d361e383c3069915ce479894112d63a8448d42cd878e0f04014801d0b42167416681e886670ccc51245438a8615cc4b2876712bd15ce3b8877d12fd150e4bd897d0ed6256a298c6c5098514b61e383c30ca23f4a289c831038e072448a450f92720784267c9350f0224ba256d04b04690b7e16f8940892f125c24dc97f0ef2257a24bc7850eda2592249c393090f25ec3c5895e890325e43bc8958882f24ec3b8892e87c725f43b6897a868f0f8c1a3897487c71e243c6895a87a70e5482342e398de0b8a1d3c937073f1df449743938efe1e144ad4377919e1dfc4634365926a24dc3c3892e86b724ec49c876b125d0d3632785b286930f1c1e18933210e239a1a3c78b12b10d1636c86f921d90cee49b85bf12610bce0678e5e85c70f1c1e08029003a4ba435e85a281a719fc06941e789d6021a069c11d084e078406982490a860b8c0f3842d1dc10b8e1e183c70b660f046128c2f187216bc335896e818700a400e80c2851331bc0f440d383ce078421a83c1085a0f0c33991ad0512034c616834705e60cec1874289885a10d433991ad084e0f1c1e083c31136082414482e706321bac2db90ed05c6196437c834485c7109c1e383c1078a4b242d1922e851310d42138897210a1af4319420985c61a4c84240d3885a) (ReplayFast.packedGroup 6 0x39449740f581ca24dc0f080eb8af60c3a069c1e10e8e150c0f080d301d61da43b5895881d725dc3ba895e81a7034c07584eb09ca2344270895f1136252c4a8891b0aa203dc06782ff111a1fac42e40eb819a034c075894081a703340f0876b12a61bc40f0876b01a61d1c36880490866109c00e842d004e1ac408b84eb09ca2324270889b128a14fc4a6855f122603b424780cf01ea3a3c74385590dc2238c0d188d8822f07843b580d3022e251435f8314822f07843b58049079624f207ac2a90b12160434486b881a71d1c06981e081cb07841cb80e50e8e034a072c1e10926078407280cd051103960f0828901ca25fc1a689730da6226c48d82a905fa03ac4a084e5129603d437784e109d61a344a888d11c1603dc48582db06f207ec3f140f5923625ac014801d11e607bc30340eb913625ac0248029003a0fd41e5894b0d7e1bbc0f7857281cb07843c282d701ca125c14486550d1a1bbc07540e585ae03940f0878500920f1c1e18497120e2bdc1bc894d0daa03d4637889b0dde421c4a989130d7e255415482fd128a07ec1e5893d09d6232407b934c81eb078414480eb092d039616b81e10f0a125c144890711c60394075c0eb12a6033606682e281d715fc4748029003a226c1a681ef1226181c4aa40e586f207843c28049078e0f0c637889b0dde421c4a989130d7e255415482fd128a1b4c0fd83cb127a13ac464830501ea3fca066c62b022101260f0857d019a0124069c49706b503460bd893b0eea24d2024c0e501d61b5c1e383c506da03ac35d80d10092052c0698433084e0f0400e80270e7a1bfc0a3809f01cf039c0578d85029e358a073ce6b1c9e054c6a740e581d61aec06880490296034c21a84270782007421687410e760ca408b40d1858203ac024814b003a009c06840cd81d6226c07580490296007401380cd01a34e3407740cd8afa0344066890d127203ac024814b01a607841e383c1078a16d42e3836f20961afc495852f01c9034607586bb04120d12066c0eb0092052c06981e10866109c1e0801d004e0b0406684e90a8e03bc068878305be02147bb852f128d0346024814b003a0b0401380eb019a13a407784270866151c1e0891b1296034473c852912bd03360a1804902960b0400e802701ce16d406981e107821e0c16f80851cfa245c06688cc85bf01241a583c1066644da0a1c04902960b0400e802701ce15f421383c111a2246c06683431cd60dbc828814321fe0b7a160c89b01d50a261ac85fc81d7078416084930582012414480eb03c10a26160833705da0a2219bc2d7058315f40f08937067215f449b8377023a0d1436186c712620b042eb85bf06910bb6024814b003a009c19b82ec86ef07842be83678936106219cc39f12710cde2be81e105621b1c1a2841705621b1c1a2849a858301240a5801d004e0b04176c0ef096e01240a5801d004e03bc362857d01a6078439d86f90936105a160c0490afa034c1e083c50512243418086af05da1d041978fef114e2034160853112550bb60f0857d0092047420b86f90db2052c219842721da1b142a0428983c20f1c1e083c50f161e2414486c50986126c4ac86d90df20034840428985120bb2199c049029610cc01382df028e050c82842ed8092052c21383c1003a045c06987410092052c219802725d50b7e1e0814b084e007408b42898092052c2604117813e0cca075c14b0866109c1e0801d004e126c4ad86d90df2129c00690ed0d8a1b1c2a080ef1292246429480e581a239e2024c11701d6034c0f083c7078201242ce86c30925012614480e501d60784014801d03de07c402487890f160a5c4ac404985120394014801d03e2045c07580490b92078421a842705be14f41b4849b12b61be42538655255e165a16fc11701d60b5e24981e085a30f1c1e088988513034c0f081170b9203ac125849282230f1c1e0811082f712043c6877712c9045e08b80e501a60f1c1e08029003a05ec08881ee82f705ec02485c902e60dd208bc17b01d6078421a83c700520f141078289074e0bb408b83a30d8212b208bc1e1051203ac10783a7022e0392144c0490866109c8c5833682f705ec2e480e501a60f1c1e08029003a04445ff417b87260b7a08bc11706b2180208bc029003a0a240f840e580921724072811726f605ec16b411781ca03ac2e480d303c2045c3bf8487049707841b382d0822f039407585c901a60784125811705a31b1c836849a849710d4014824a822f078406983c10afa0b44042897b0e26039402485c90fda0ddc08b83390782007401180870b31045e0b9936281cb03ac0f081170926045c07581e101ca0d1a253c78d0f1625d2072c0eb022e078424d867925b210d401480e5071e08da24dc49b12ca1dcc4ad449b8f161de44be42f391d21e2c478411781d6034c0f082f30d76045c1c981130dde0f8e474877911e90e9e07581e120fe23bc3c688e887271b5c02483c7078a0db610481ba822f0bcc35d85c90092045c2bf80eb01a607841e0836d0d3e2fbc39e83690a250db635d86d7078e0f041e281bb21da044c37f830d03963bac198892106c71de449342f3822e15fc17983630ae60b7e16f804886c70124219842709ca14fa179c11701d601242e480d303c20f043c282f306b2021438989130782072c0bc8eea86b31e143c1895885e7))) (q (q (ReplayFast.packedGroup 6 0x14f404f80e1050e2dfc0348c0881c310cc21690c50dae1b7428d80e1020e0d0c0798b8f096e05645e2410791ba234c47088d7060e1abc2a8855c81e724742a8891081c3244c1a188d8819b022c26081e101e6039436e86d70db20334489894512ca25344ad82fd0236068447140cd83c203cc072808b0a36020406683070ade0382066c6d90dae0bd401380cd071a475c1a740f3820e03cc98941078102022c38f8729078e0f1410686a481e715f404580810a7a06ca072c08101161c7c3948731078e0f1415886a505d6222407284b72625039621984271b2641d2066c91912460bf44be8331073a20a445d874d0aaa152c07280f311c9022e040945502f6073404586a70d861aec36381f5041e15f4040876506ce4b6414e9073065e0d7406683030f1629ec48c81c720a5033649b893104d62432045c1cd02f65154006857d01020d1434081e106ce03342be81e103ce0d9c024820f010200a400e8023085a009c1e1889b112e07bc173831b0116087c80294910516349408380568517170c2c48ce300fa232a0f3c9310ef225b20e6d455001a15f404081cd068a034c47383e303e90736a2a857d01020f1c014801d07861b0c35d86c703ce24c4473890d052e421c47c81f11266073419d805683cf020435d945503ce0bcc0fac68103c1079e21a802922fa51520bdc57d125e5154040828b1226038c35386c30d76254c0bd88e90396079a0bdc297052223ec483837902f5079e4ad85d720ca079c14688fa81c715f449782fd001a02041e383c5068a25941bd81f50d4a1bfc4908331073220b4407829f01c607841b3918b019a23a44a981cb13d10a7e316862911f63f344a9428ba8aa00342be80810d8e0d1414f867d05150a7ea2a800d01021b1c1a2857d125e038c145c1e111360d9a071c00d068a25941bd83c707820f0c3b286770f3616742d9895b12a6038c4aa41f5925e0f1c1e086db0dae08a44aa895b03c20c1c33e829f074105ee17e83c707820d041cc882d101e3f3415f8953038a47a2068c57d010203440fa817a81c3038492486e50d5a243a071c30701c60a2a0bdc34706c90346068817b125d03ce079894e84ef1b7c2be808106ce0aac1a287870f1609da155c57d125e02041b3895b068a1e240068958853f20b4454828b0b3a254a145c6ab0b7e1b8a13bc00d126908a636b86d906cd0836006945483f324b42a8893a83eb1aec1a240e181c21b141e083c50a7a130a0e3c1c5078e0f0448c81cb038e25a448086c314a907b6295851d1031079e4ad85e1120d072601d9258820f01f40e588c481e70f141e1810709b103964be855112b5038e83883a08103515404080d3852e10d401488bc8117007401181e70115020604094548187361438c8d968103030c340808081870f1c1e188f3018625ac07180d300ae170c4b982290b65034e07180c312d6034c4bd86d711e610d421983c7078a07240e5890312360ac4360937b11361a941ab87090f325152071c0d312f600a4061801d03de07b40e2896b11e6226ca2a8765078e0f0c33b879f051a16cc49c890b01c625cc1bc85c31009030e069897b086a109c1e383c10d7a039498d859d24c2030a072c0d312f61af41e383c10b45034e47981f501a61d94072890b03ee03cc4bb82a3053e17741d883b7250a246c4d188ad100e261c0e283c1085a40142d040f38eca0f1c1e083c30cee19f43df859d0b4225cc35381c50b9a09da072c0d303ea0f04014801d01ca19f414682d103d21682072c0d30dbe0d6c94f80d38dbe0784072893901a60a4c18740d381ca24e4069897f07121b640fa88f306121b3c1e383c10052008c485822903ee49d43ae89250d1a0aac1be81f90b460a641a681c5259208344b9830b0b9a03cc401898683f3078436f830e83eb1b7c0fa890b03f20784072893905160a64187428b91e625ac2eb86ab132a240a0fcc1f507761a0415141f591e625ac2eb86df078e0f0c1ac8765272622b43f4836d03ea07e44b985bb0a5a195c31f89770f4219bc145861512050db64b588f30dbe175c1ac8765272622b440389870392240c146835b85161ea21acc96b11e600a400e80e512720a2c48181ed10ed0b0628482c0855300f4154434b886e4ada0e7c15d039d02ee2ff80ba8693110c4c1433d84be4dd219cc47113750cde2218ef2866711344cd43298d9a394a08bc037022d0c1601d8ee285db11ac5a042e3889644d216fc4491cdd0b6e23a83f081031c2c04042d7887a306a094c25302510b0634e8652855308ec39b4289887a4bd2104ca0f0c2107ee01b9436839f110c8ae41938856305a091c1232045051e2228c68828715dc0e741178482520207bc3bf094503ae093941081c707dc0fc8908810303940f08433084e03ac2be892f0f0224d406780e30a8a226c04040e381d6226c07280eb0afa07844978781126a033c48680f70101033e0668931009213a449583cb09d624a2040c90d03c21e0449a80cd1262012400e8027118e020449580ed0a4e0f2c067892909c23a1c496858908090206066893107820f1435f84e509861bbc49480cb11ce020407140f781ca15f407581e1125e1e0449a80cd12621ac4069893b069a24cc21984270a7e05e40b384e90d7e13947eb88c70dde24a448f82ff11ce173c19e856a81eb064c96e40eb83c203ac0f080f50efa) (ReplayFast.packedGroup 6 0x90466b43898d86280c39e4371806600c47304209875e0914104436b847a216a013c58f0b2a12cc2298027259649ba0b5c4bf02d50cd61d9872106e107360b283af048a0c945ad836b0d8e1cec3048388835b17fc19a418b82ca2ae208fc711039901be1d7818b035a01bc09093af003e047a1a7c2bb069d0e7638d8df487371c6421e858b21460e6441d8421279d0e6621e930921450dde1bb8a46872f408c1c9c23904310e4611c8a18801314040c3800887134bbc90e43858b160d121bfc7250c71046621f93451b15035e3a489d681ab13fc05e930b1ec214e406a80d706fe0bfc40f87e702310df60c78165035d0dee27f84ca86f313fc27c8eca856f0adc79a81531d850ade0af82b686ef21243eb8adc86eb00dca2e436f8cce47221b6c3fb23990d3e1a7861a86cf0fcc6124365839e218c900432382ba089a0cbc0571d0e0aec7a640c18182065a014c179076600a490d931c80531cc4014418d8d2212ea0a2c18d064605121a1c4a5068648021b1c57f07b90d3e400800285cb11141a7420b8eca2c1c9fa907705ca082a0e3c4570e72097c9c593b7038d0d7675c875b0e06038a1adc16703e50d6637f906e86af21fc9c18236869f00e411d8c4e869b2c1c4f0855915e10c3655a830d069a1e2c3bc8b20869b0c3455a8abf0ee22af21a0c165149507ae35d81ea828b05940a242bf824e0afa19dc5ff049e18e2172c7610eb60b94346908486630cec1a080af1d01034621e80d083e7093c0f9420d88ae0832058c443016102662838098858b118416242d7812a0b5a159c2b306610c9e220832685df11cc987421b888a086a146c44305190ab617782ac8443015411043478daa127a1a2c04120050d0e221899885af0ef416b42f98126167a17bc3fd1de10ab617b82f8833f111415641038206067a1a0c33b02aa02bc72840d3887a034a06ecacd15421dcc06e433b9b4635440a88d6486631c1c24c86a4865300d401f803b18f907ae44d86ef03d5082e105832916121e2455943298f061e043bd8ab0813f0e5404f43278076423a18dc99113a2264c4ec41f1837a093c0f8430f872a0e4432f430d956a40f45818773155d0c261fe920085a306643ac856282771c2c168400982760024055430782ba2112181c43d1b16218c0684227894a089a144c15b05110c0611d82f4851315a427c84a5007e0a2217ec68b0c190bd62c481c988820722179c157113d0b8614188270fba3f5c87242d1888a497215fc263057e00945d540bb82ca02ea0ecd24d1d5e146434885a28237076408d42cd894a0fdc21e93092401069e0aa87aa80ff0ebc0de82730ada01fc0d3819b044610c48f842cb824e4f3215fc2cb02e245d2158c15f02b605540508c791cd50aae1318bea853f059c84e428d89fe504a125c24b1ad50a2e754884085031a8466742778a1a041a109c21319c507be22b84b702d607ba135c57f060904563f2811484974a946ab42339bf2398c66e422982f2279210fc23f04760a1a10dc15f1089084e7318dfe841b17fc62380cc8397072c1cd41f98fbe326a0face311cc634520f9c1bd019907be62a8df3213a501a0f3c2550bfe3fdc31d41e182c643320e9c71b1951065e0628196839711e40e541cd8e32043a0e5c5110c06038a0e3d2ab0a7d06ee11c87d8832712741a4417b812a4a6209fc3270465007600e8384827300743094103803a040a08dc01d0941044e00e84d6822300749694107803a43aa079c01d0df903b600e928c81cb007485340e3803a10e2015c01d0055038619082810465034e98483cc8027004c20f88b503a503462528532819f1c6410c40cd8bfe1bea058c15f03e5027e00e913118821d7a04cc01d089611b421c9105218a064a045c447102d021e10982e0810308c481f9224809302c42a4402987661ea2013c6dd0131008e21f93ee803b15f40408049003a0784a2a879b126e15f4024801d03c2039448686af06020204045871f0e5224bc28d83c7078a00343ca86a50dba07e42ae401d8afa01240458081078e0f143b2822928aa00340dd801d06ce24dc37c834525b2419c36286c7120a24c4495890d019a239c2eb81cb0bbd0076a2a876501021aec00e857d009209dc49b808b0866109c90d8540803b15f402480812316239c06788c700fa00740118087027e0444498808b0052009c29e889b125624340f780ed20ad0126045857d010210cc213809f00920cbc08e80d10a821b141a283670652038a068c3c7086a022c2be809f045210b421380810092047439980d1065e1d9406980e101c60d9c04092d9086a00a411b867924e9038e1e38435011615f404f8229085a109c0408049023a1ccc068832f078a1aec08986a5061a1bfc198836301c503869bd824a81a70f1c21a808b0afa027c114842d084e020408e87330eca00a400e80d304360d141b381110a05034e04f80cd823a034c0684049819a027c2be82290116020421a8427078e0f14216820d0376034439982870116020429e8765009210cc014801d25be05cc03480e106ea462c088811307c607bc1868139039635ca070c2870eca0124034808b0866020429e92df0afa0d9c37c90671e160b32066c20d0102022c21984270a821b142be809f068a486c1b3409f8116020421383c7078200741e281e10e621ca438f872d01ca08341a286a5019a)) (q (ReplayFast.packedGroup 6 0x2dc2878d5884f3012c0ed8049016e143c13c949508de36cc9008833106a20fc29786790a2e4d946d4427987ea0ff485a80b71b81012e0ed80490096191c05b8d588097076c0248647016e37046dd846707fa2e545cb846f00b6525433c8db326ca122427c92011b5210ac41987cf107e1ff414785a90cba012c1348279024202ac0c085530356052c0fe422787fa0fe47cf41db83b6089c02480b708f214bc33c850f26ca122c6ab8d5107ea0d948094227809202dc11342d18806134c29a422783b611e4024855d0a360cc420184d3154a0a9c16d8b3f07da406416885a9044e404c2c183fd04ba20ec03981210f66135427784f30d921b7c3768311140e178c92582150cda360a113c51b1ad62e4427f815100e6048426a84ef09e61b2437683111b8a492c3888bcb044d0cc62ac850f202620cc41f883b0ace20d41fe85830a3611e421f852f0cf210a42458517078e36b4388866d0a26186c1a190611b0e075419845598a1e15649008833107e20d423c8da70a5e19e428b455d8a7215742879013106620fc41a83fd08f2525429786790a2e368a2aec50f292a36c22acc3f507f242d46d34365906620d441f851683b70d940ed80690c8e35520edc365009202dc233867908de12249b2844f1aa2355c0ed901286cb012405b8049292a0d942ac867908de122c244936507ea113c6d2920108c6076e419883f03b515663238dae86cb012405b8647292a01242ac867908ce11bc245936507ea48041b28555106620fc5a885a91d0a35940ea8d868ab3119c2378db1202620cc33c883f26ca368c0edc1db051d15560c393aa8a8f222c6a84329847e14a2024c539008a0ca467c8cb308de340433c949519f6191c642848b07ea14a411f8b511eca16a402445459106144a194c0450a720ca468680a70c8e323c6e88d24865301a40228647065231f421f94951912129438d8c810796428c6418833107207547f287e12016035463f45438e822c5229dc27516a21f6c10386408a73100c0dc4535954a23dc6ec45319a3232fc67283cb19e912ee25d8db68a5f19e42f240b18e3209041c18f010f92108480580b08a5b45149a5452b875e4fe223ac7c3107e1f142158475243e1522294c71b19b1149e80680b08a2f10ac23185168a3310ac21d803510ae368c1e88463106620d441f851788ea487c147451582e24bca289c7110cda18620fdc66d03f5143e33c8b60854b19fc5b0416d889605b213bc44b08de09da12bc2570549140e13a86050336081c5a844eb9b4a0d246d644e3889a17fc58744e18cca086226ec25d168d135e76f88211d9d0e7e7d888211f2504fe122813e81173f84045437f84be0dfa10fc21f073d133e28a851726b64ac2261d19f2271099e2c5899684ab11b407641e784ce11342ff82551fee408c05191d5046a058c5459123249a079a1acc67f089a3d4c62d83590675130602f86f688a305d497f44339a0a33a410d90ad13a90fc686e8cae873713fc02f8cf281ab054406a4385808210ca0a0c23d073501be0a0806e8013119c0044341887e0e1218fc3f707e101fe18f807e8383070491c416b88a205aa173c51506810ab617382ac897f113496844bd8a2a4d02257c4bd095d03060b080c0897702dc68d44ad80be016c65a448f87761a042478850894f0dbc25180052515128e22285f10cce090489744a18cca179224fc68103b9126e22182f8893317fc62d82490205125e05b8cfa88af343468884571a11124e8568996891f1e9c70787a8890f11146578cdf19c6336c673815b09f20cdc265885e89033c643348f1c88eb1f444208c1888af115c4cb4473991636944c58dba88b710f48ef4457a15a0d22009c5f1006611a404985850cce085431080132515104e29d84130a69114e124820c86eb111c1ba439f873e338a21cc6810bc90e0e120936e83ef09745c040878b0610fc442883504b20f343858aba80c732343338c8e80c3162402085af08c217c421f866707e2018c60691df1102190c404838303ee018404342c3847a0b0a21ac35d27e50f4e1e985608867162c11e93d8837719a4389885b03761e42216c54520ee2b42213cad120ee2b3a20fc583077a17c421f9013107620cc2b387f704b213dc56a441988e6141c07144178d024492202c3fd076310fc1d843f3a4ea0cb486b43d387a6157a088c46d022109b6236855e80c70fc460684610cce16bc2f88643070610fc8ef805f00c609b21f8c583087e1b2a1f1c98b1df90e1e1f98b86859f0b3c35241dd877607720e5c677078e0eec21481ca854b0e1c15243dd830e47aa1e5c23d094a05741cd434f847a0d3a1e3c3bb09990eae12283211da50e961d7824516b50e1e1d583a48207169c91c91f681d3059c6b2402582e6410c25b812706c2014407481ab20b200941c3810283cf116c0f340e59ea64114072838b242d07c61278f53208a49540f8827f0716393206dd28101b50f163ea91568703161c010889286ef090c0de84250856363c81f930d1fae09a41c089c3098a06041bb43c393a6320a150c23d27d1077694f92a121ee0a840ee81ae85930424646411380a241140f882c902250f06a48861a84f709ec97143b788ae0ece33e872d03590ec610a823d05760e121d3d1851b510e8e0bc913480ff01fc455437584820dd21d0c0bd030e04d43fa8be8873f) (q (ReplayFast.packedGroup 6 0x134c23583ed0d320c0c5dd9347217a4caa006c403154a11ac1f6800d0d0204b2181d27107dd04ee204813a85b3225c27483b885ab12946c5886308250ae62f8804a846f10246f542098cd245aa0fdcaa5054e15e420c4049816e01220eecf1d1e123c544f580568277015426184ab227904b644e8bba816317c433389ea80930114096804880e70b8c67a4049827602c4039804903f604f66818b4716921134124867f16ca070462d92db19fe12643128cfd0d8649040408cf91c1e0e2c37f91dd2412048468283bb03ba04f40d841fb83f602c209dc0b1027607ee2189004827701cc09680490162113412983af0cfe2d9461a8625067a0dfc200876320fe0c34682412d8162035e2048310819715a41d040b180e6032c17180451a06102407a80b08197032c03980451a02102406b40cb808a17c4234863f019601cc06b8403081233e467f805f0cce46242d78c331082211c13487c5112a1ecc1ba8643051a0ebc122829d10a2083c80f8d05233217aa06bc0d70161032e02280ca8213198426140cb87ea01cc06580d705c603d468140d7889612142358a8928de035c2f8844700e603d467e8b491a0a33e408b83bf051a04b41048cc681eb23dca37844b229212cc86d86870a7e05e41c440d7889601cc680914909661a1ca37912d11ee280c8bb853f02f2452a065c3f5016301cca3780b11a2e33ec68d82e3088e112416f8d19267a344c2f881171a0e33b41df812d039a332a058d46f01ae02c40658d2502b6111403980930be234a467f83370892217c99e93a11a15032e1718d268163035c0ad946f006e032c06882e31a5e0cdc2b4866d10be02c47f28cf5244e073466940d185c634aa065c0d709f203440ad946f00e618fc0658d011a5a112412687490ad24cf41d08d0d19a216bc07a8ce305ca073414340f5a2721efc2cd89bd1602059445b82870e2a2bfa065c445006e056c04580d709f20344a378073091a032c682843319b215a41d08459198d032e24685f1088a00dc0ad808b06de032c0498449267a121c89c80550afe44f424e8457077e0b54096810f08b2335206bc0d102b6111408e946f00e600dc06580931a3e33f45ac8d2305c611246908d1d267a045c04580a1090e44e402a86610b2612e489e40d182b6111408e946f00e600dc2368a89091623dc24681b90892431c332808519fe341468191c90be2022c07a81fb08d20a3466c82391bde31c40e08cc7063a0c8417d91930e1e220c2bf899680e7029c1e4804905720114034811d01ae019c5b183f5046e51bc69281cb11ee1994686846b030a345c0688d1f28b6134c1538aa50332157c44e807281a3056c69684690e9213e42b480d10606219442f85c1112a213c2ad864881af029c1988109008a0ae433f831126ca035c0a58159027612742739353036620cc1d7883f142e33aa09dc0d702b2052c33f844d09124d945b2813b0662011416c9177106633b4182825f0c1d035e33f844d09124d945b2813b0662110401b80d7093a0b643e1883301360c1411c860e85b3029c084804505723f9441f8a171a120b6468340d78cfe4d942268b650276029c1988109008a0ae41e4804926a60c9c41982391fca20fc50b8d091a0e489c15a8cc91a2205240b3866b01ad04ee05383310212011415c84a502b64e8c9008239106620e441f900b142e19fc5b293650c4a04ec684433187ea0c4633f848a851730041fb828a858f130491d42b9808a04741e4804900d2349c695844d0cfe2d94802933d091634842188d0f07ea0ae468c93a302b613e411c92bb05990ae60348d2b0cfe122c1fa9005086211345b481c719ea05641808ce504b618dc1ad920c851b011467442778cf6437c21782b884eb00e404541f182be070a045c23f0b0a022c04d41d58706403414641c38a4e0e0a089c051022601b40f8401b827e33bc23786790fb61c0c16381d50a06006c296413f88de19e43ed8b510c0a09d4331888704ee04fc7eb90f50386433c25785b700364d2a09fc67908de1814281813f07fe513a171cb1b00910636204913d0d0e13d42778017031a1af4842919b05d20bb426c42dba5423afc09042d58ad21c4427c84670126012c1b192a6809314e433c804883970fe41fb8d248093060c0e580a7046e011416a804508de1224215843b09160fd40248127182a029c0e58237016e33a410392a508ea331c4368528846f2e6403341db844e34320e5c23704f2060c33c82e30e36012411b8173008a40b4237852f09160fd40e582db0622076c6ce431188762f2c01a851907a220ec41988350ace20fc28b8da71aee36b46d48d870e2219b411e83c085b732146478c81191a0f0c64482db19250b8e701804882e705cc25b82e2846f0124237867926ca12242158207824e305413a87db16a214ec10392a10e9e08dc0b08ad685b719b4a0d42d1814e009213cc47905a104fe3ed8275075604fc3af40c3941636ca025c5050a8901260c180490096030c3e9804b018611bc04291248187012405b804b0186143c0edc479292a14bc33c8d9b1b2e10a42459365078e368433687110e36140c5fa85a10a85030e02580490186191c05b8d4e8187012405b846f0096525433c9365091210ac227871b04ea2d4429d8d7517ea168442888bf210e140c6c280c305761d4c8788a98809701240ed804b04f2) (ReplayFast.packedGroup 6 0x129421e813301a90196816843d01da01942568cbf197632d48ef83f080cb42d41fa846d240220ec4198567107e01945b290dd082e03ec16980571a4a099c69440fb99b634341338d1080cb113c0a190b507ea11b45b2806481db113c0a190b507ea11b407680fb02e60196252845121ba105c0a082871d7a098403284ff02a20e620a0c4a50266057477281411d5903ee85a83f516c21994816845116ca437473a8e9d2836399a076c44f028642d41fa8b6101da0a94332902d01f64804419883f09ae04cc09cc451050d03ee74b8e831396437473240ed88d242d41fa843d077a024c2f880ed09fe212c41b901320122f4a076c44f028640b40768e51133e3952076c5f108d2113c0a190b507ea2d84332846d087a0ef40499201106620fc3fb84f701da291c262841701f315842af8199027103b6766858308a20d0c75940d383b611b405b843d077a0b8c2a5804901262d9400680ed002a36ac6e18dc708c60fe4809858310663f9441f87fd051e13142d693071ade13fc3fb85f501a6364470183af0216356a069c4ff0e32055c069834701f603e409a40ed85c600345b281db00b611b405b843d077a012423481e1044e36a46e091df10420a2c6bf88411ab24a947018d6d02f617bc6c7918306ee03b48ee41e188d20b8c00681db016e10f41de80490be204044cf83f903c2210441a817b2402092a080c5f108d2097401a843d077a01240498da720260ff42c1883b106604042b387f7047209644cb84ff0e3236b46b28d8702ca127a0f0c5f108d202dc12e81db006a11b421e80490126267c1fc87fd051e2e4c26285a9260e35ac27f82d70996355c4198f67024e380c80483d1079e015c2bf849d06ee090c0768f49059e44fa0edc045016e0b8c0248093192211a45b28c8f191a003464383f705a61c9c420400d88da100c269936511ee516c2af8199001902de16f80b6825b11a41e280aa816f02dc215844f009211346ce8045190a06a41718d9f170210a4212851b1b36076c6ca84d328b60c0c2af81990d3607cc09641db8cce17c421d8049012626cc16284ff0e8e358c0c789c2835301241718d9f07ea100c6cd8d951866262c13491831ae902de1718049012611b402280b71b3e321402d8b651b3a110c2f88a8907ea100c6cd8d950cce33cc16284f709fe1d1c2b2818f1ac502de022846d016e0b8c5b090b520320fd40a181730a3602140d481db09fe078473f8f8708a2437420b8f3d0b423c143a082bb0e32161410a8a9926c628820f0c443012607847b6845121ba3ccc77d80138e3208f400941e19366132c441845121ba105c79c805706d63e220edcec91d8a3b0486e898b1d4506a622180931a06331c67c839b19fd05ce13281e68287058c0d481e0816f012417180b7254a024c022902d190a358c27f8b651b3a4cf46cd84431366365205bd02d1b3d01ce2018aa4809301240228b6500e501260a181db008a01cc02480b702e632f20a1c1db008a01cc0b980b7008a01cc0ed82370896050c31f8049014e32cc03383f5197607ec1638cb483b7011402480a703b6087c68b8e8900a63ddc5858fb0843f011403982df00d2011424b81db816e076c10f81430be20884135844508d2011404980691c06331c67f828d09fe129a135c045009201a46594221808a0b7c039421f808a01cc0ed804900d24a9416f8cb283b7029c0228049197a014c680806716be0fd4022807308da050c31f81cb03b6134c181869b11ee07ca0a1c2e3028507ce20182a700ea11b41f684d328b6157c1ca875d1776424c8584143808a01cc2368049016e32fc0298d03200a01a4695413da4f60302068c243037a363c195822080e702dc03940cd874a0c9439582e7066a440c8f740c189f228e2039c26b00e6347c0688b251a1101ce068826b00e634342268b4d16960b24093813d0792029c2ff80c10cfe009462d8249182a18940e08143249a0334837816105b503065a68b4b208a1134093867f182a09bc37380c103e501ce164812704d604f4039863f012e029c2018b25004a51bc60a8d17091a34b43a083c30e921c542b48c53161a087c43f8d8e859309ac0688049197a2c9465a426b80d204f6068826b00a633e4201813d00e6029c093805319fa009460a946f086633ea135c0d1009209aa09ec0d1009204f4135ccb31dea32d209ec0d100a634045928cf881a30124068813d04d634040298cbc84d704f4135805319fa01cc05382c9004a33ea164c12700a617c422380932742220c60a8cff094633a2135c0730be2111c09e80d1077e11a40248093197232cc204821d196e13e440c888f049a51bc65d8665198216bc99a421d881203d209ec0d1027a029c6e8413d81a2046e0348d2481a3034406b80730c7e046c0938c15200a10c409e411b812e029c08d83310591046e068805f00e6029c2d58c0107ee21043e28835060a15fc33f8127088200ec0128c15200a47d411c825b2911034606b844d00be01cc0248cb30cfe0c4480283f5197610c42d58a17195e210412d883504d618da039c0b705c60c840688049014e348465f8b6716d2014c2268d03007619fc1888127004a12241fa8d27182a3464218807309f2057c1808ce500a2096c31b88550ad234bc1dd929f10a206c410e822302350c861718049197e014c0348d02825b100c1538017154a))))) (q (q (q (ReplayFast.packedGroup 6 0x13e40049019205a0b8c0678cbf1a1e34ac2288cf502ba1c641668d030812093481186650725033e0258009203240b406780dd00be040465e82870516094468041018b5e017c27c84670012024c22185f10cce33cc07b83f5111e190c3a4845128de043a06ec00908a233aa067c04b09f2119c0049019205a024c0678d0d196a199c38c815d02a233e42048396819f13e42338009205a024c02f80cf197a17c40288221029640cc65940cf80be119c00480930516057402891b31a0101462d784f9088617c43338719099603dc42f8841111e14dc43883ea8097002480c902d00ca0b8c6848cb91a42017c1458cfd009e0944204824d204640cc6be80a10246199411c814b275a033c68f4015808a005403282e30a36029c0f08d1d0096349200ac009205a019412c801521ba114402b804b1d1e02841e591b31ef9012e00490dd00ae110c80c902d05c6024c23384f900961c640288e990be205ec8d98e7a80a3002486e805705c64064025823d0e3213e41e5815d01ba01447c3840909c2093206ed1b31ed901462f882e30012406402590dd00ae0aec0ae823d0e3213e422180930996220c411861f06a6199418e912508623ff45e7404b89f2002486e805708a2110c81680931ebe3d1473884cb1066050c8d98f38802b002480c8065001240b47dd8e972366091c7c290d3044e15540b18ede801301141718049002a00240328dbc80130024221805101ba0054025811501921c444cf804900ca04040c98dbe822b01240328db88193055c8129012809701240328d98802b0144004844301ba0b8c02480930a96119c27c80151b3e366c2f8866713663654201946f1b421c443a4856904de012a054c7f71032230444781ba802b119c028805b0012110c06e825905c601241de8035015200545ce8dc32026160c1fe8833107220f441f850520161f042f785f50be6032413491830b42360410a8083021a04646e5868110a24d9411c82451b560d046c8836d098e132417f82bb057a045208cc5690cda0cdc50a8af502960d42064c04904b20b8c233800900a2370c80988331072402c41f87cf00b6146c0558181030e35bc0648dcb039a1c442b4866d066e1d04540814b160a0a4c0d740c9830213e434083bb26ca06bc6d5814b02c20db46ad855303f902a61de84f908ce014402d80090886012404985f109361fdc40c87d71066223c80980a9039e02ac6e28181030e51bc1dd81af1ad60fd40b0940c815301440248009077a110c233809309f217c43fb8833202620644358269015203046e2946f10a20fd4121901a80a3012406e8c85165a0b8c64881f7001232342c1823508da099c27b84ff18fe04640288883107e0b4c643840309a62a9499380c88233099c27b8049191a08d400480dd190a160c12c82e31922018c2f881f708861a040b481570232220c63e883f05a6321c177875103e505a627f8c7f190a32342c1851b0e321484292851d19062bb44df8af502d21b22133c049191a002406e8c850b060b8c64883bd0be211a4221809304421fe46438567080651bc02842358012012406e8c850b060ef41718c910be2110c64584f9057208846498c8703271a049b240519922265c649400981ba09640248c8f1b3a012412c80091b52100c23582e31b8e51bc6e480651b7612346e08af30e9215a41fe835715a1002601a843d00b6012412c82e31b8e0fe40328dbb1b8213e460085d50516088442088491afe35642f787ef106a1f5c0de824300a2049c11a9183079e0c74134849d0012468c6b640dd85be096402480dd1b76012412c80dd00a6064c6ac8c8f05c6371c20484490a360934a37933d0cca37246d48dc10e9220841628841082a21840e68307050d064e12c804901ba323c0298d5905c6371c224851b1ada02f49cb82df1b76227c3f8933d108637044108da881bb096417180490326324416f8dbd0812146c896824d28de11ac6e18dcb1b561c442b483fb159e41dc3a083af01ba462c44b8a05026226120c9c2df1dea064a132c26704de13ea0c9c04904ca17c422184090892024c0c98c8728de4e84649826790be220c4cb87430691064e27c85f1088610242248049012609ac13893a11366099c42f857f28de0f5c0c98dc484e3110c17180491b4e35dca3785851b5a1c443a48569057209be4b1907712b909ae2048449009244e402a857f07b21274133946f1b5a124c275426789f217c4221804901264e844d98883132e51bc6e242658886102422482590092024c5c68b8f19163bd46d2848d1b7211cc4d98d7b09fe04ec89c8d690d3a034212ec5ff04a64dca12cc51b0497029c17181e084430efc2348093087a4a1c169421f881251ba104c4d1097907860ed80bb96ca113433f81ad18b61b0c12485ff049a490404086e707161bfc39f80bb075e0d7c0d793250365076e5b282490bfe0704226867f035a316c3618a4d10a2127c1dd848f04e21b5c090824d24820e340d841cf8be20822066c1650199012e3fc804b112a21a40ddc6430b7e1e3a0ccc56710d206ea0a8c4f9087a0ef42f8815082f70ef494580d282af160c12c4151a4da073a0a1c58b1b15034634d80d1140503ee21e83f907a103b66b0813504d23f8a069c23d28ad02de21084f70d2e192a032c0b705c60114069901900c90356900883920161f844198fe5007e) (ReplayFast.packedGroup 6 0xc7c10e8c8480fb01140198749000619a42f8844b0a960b8c024805b0062012c06583f5080601f46cd8da7077a10fc04080bd093a139c93e80c5217206cc41d820b1b1a0a6c1498198817b000c2f880810e9219a4233804901264abc2a081d1257235ac27b8239030e02f417c812d21d21ed2062c003087e0ef423380930189032e022803300960614018805b0e92000c2f8844b08ce152c1718049012623dc03e8d9b1b4e0ef421f83f901021504216849d018b479c93e854d26d9020623380490296059c1ee8d6a80fb119c0018049012602c46ca843f0192107c38981791b0d012e001860b043900ce001860b0092324c0188185006608746d0403d8b5e0c7c3214033800610fc0248dad1b8a017c600858307ee4a3a016c049009600cc0258049005a00f2025d14d007b00240248d53007a002402480431aa500ce0198d4e807b32dc00490dd1cc2000c1718e8b20323a044c58e86805b1ef40168d4a8067012400182e31ab600246a9804518fa06146ab899f1aa100b600182e3001201246a980451ab631f46ab818513163542001c033000600b40e281e68067000c227802d00120b8c019908316c20b7c99e8665010a01947db8d171f26272c7d8403385c6000c8168009008a40640198fb71d123eac68b839f10821fbc12390d30296058c51b8ed480674534001c033009200246d9844b00064cf46d44003806601246e082e3001236cc0168045191e000c11c803d1b8e208442387b307f608542d781c51792272c2f486650cd61b7c6ef848f1b91000e01980491b8200246d982e31b8e00b40e288211a9a0854420810d0ff642e41b082871ab20aec0018bcb007b08746ce4033814e0b8c0f080330a1a113401681c506224014948811d255e059c21884e71d7e03140d983b518b609240e082fd05f500ce0538b65004a00b433f90fd11162d940e2804901ae07dc025900508ba10c40409311007a36946438d651b0e36542a381870a0200cc1de807c807b012406e8c8318fe31f4645803d0195037602480df01ba35ac6b189cb0cd60edc6b840dd809203746c28d8d139619ac1db810e81bf36646dc89cb076e19ac6df40dd806601240658d4f1aae272c1db866b1ab9032e0c383bf012602f40a7924f0fe21ebc0da84528103012498882e3038a029c6488dab1ade36446de8033077e061c28081ef1ab601f605e814f049203b2025c63505fa071a016c04b21ba01240168dc1009200b417180091b6606146d487bd1b3a371c234844b0b5e0b4c423889500fa323c20790831e7e43f46dd8dc90cca12343a491a70c9101f6024802d05c6371c0048db3030a36a43de8d9d07ee16bc2258b95172e01f46dd846d0a0e06f41218255220a038c84085ef03a2307c0408269045e0e348de92dd24ea0e3c3ca87970f71020602482e31b8e00246d9844b0942450203ec049005a0b8c6e380091b6606146d487bd1b3a0b4c42487d7108e2254234807d1b920eec8df8431234e2b740c08187035e059c6b6407d8b5e19ac3a482c523521922016c02d049501de350868f0b2217ea016c02d089a0124053867f21fa222c596802a805b0b8c024802d014e113403c8b9f009b19fc445802b84b617fc0de9267035a07042298723003200aa016c049005a013433f825b25ad00b603c82e302223d4c43f81bd049e17fc2268049014e19fc62d83b7035a07045928103041a1c8c00c822d005716441278a59037a00b4840935b0056082403b404f880607ea025c049009e012c5b28d7e80f70b8c032c507089e11b45448b6102ee33dc87f84db09ce1e741e9404f8092012c6bf8d7b00920114640805b05c636040048d79089a19fc8028311030a0934218805707ea35dc8c488490fae013c56e826918b606b412486c30101013e00480491af206040c38d5f02ce4abc27381aa8097012c004914d1e31012e17180a72552078200ac5f10cce0b12009c34b0abe144438080e2801300240228065205a406400a804b04b20374009804f00f63e647418f6f07fa15540b78ece80f7016c004902d104221043f7807b05163dfc09c800902ba28dc0b78ec680f739f486e845b1cc9013e004901900ca0b8c227851b009e094420483db049a40cc22a8d7d050e15fc3df8665029601ec03e83fb0b5e2b7c86e8fec80fb00248168f991d063b3c1bc80cb020101ee234805b01261c54386871702020efc1fd88210b5e21044238849159607b43d985f722aa179c367807b042a084410b807d03ae037c4c488a509be1eec3d88ac509221ed2080d46f1f49004e06e804b00124064032844f088617c43338013009e094420483db049a408c8198d7d0afe08e40a5861d110620fc410837904321c4438c8681021d004e2f884430126040400983bd0192404c38c883309f60282009c00921ba110c04981151ed63ccc77d84f900250456221898b11fa26ca080c45100110376004845104b2012c06e8009205a0b8c86e8101022a408c7c58e7f0b423c1410a8585057608f4a024115848e0022080c00905c646cc79e40dd801240b403282e307fa03740508e750aaa05bc75e40dd87fa10f401a82e30012437486083d110663f941e485a1205a01940678e9d1d26399c11e82f7001e091c17990d302c63962067d0dd02ba12940a0816321a626b44db84e70366260414a807d131d012e00481730096)) (q (ReplayFast.packedGroup 6 0xc5d8404b80062dba024c131036206ac1d6817e80530114014402d8cfe103c5fb8873044a011c12d802104ae023491140298006328476b8d17005a341c5a78b53025e07d467d83f700c201a401440438cc204ea016c003230a3282014cc8921ba08ca00ec44d16a900262389124800700248a680028027004c0714003801200a4024801d000606146d24003803a00b400480290006182c02483e1008a322c6dc899f08e636643de8d7a803b002422590830086012400182e3046e07dc236802d151246fc1fa801d190a366c0d4898b002a30cc1608d750e8e09a48de809904aa172c0c7817907e50076004844b15120fd484180430092000c171804f262200b400e9189010e210200ec009089611b48df85e50cca2a241fa804900060b8c11b81f70a0e4314305801d288a0e8c957870b1b1a0a84079805707e61cf48a586c722e20a442e5401d8012141c00e40438092000c17180090896013c11b81f70a0e11b4862802d190e369c6ca843f01921c2ca22801d89520072016c00900520b8c024802d1b7a112c021804f1b55010e024800305c600a46de82371b3e112c8418c911b86404c419883f00b611b4283846307f20f9c2628ddf237e03e2016c009030a0024014800305c600b47cd8fbd011e05f486e902d1f0202847918e9307ee0ec40218d20805b01ec004401d896a0072004c02905c60024024802d1b6a3eb422790dd205a103478d82df15124cf47458d1907ea02ac7d9402d80120124016804b1b460024024807c80970024024805f1af2012c6448003131636c203ec0291b5e0b8c006405f801201240258c89048636c40048049005236bc5c58b890006017c12a813b1b2e267c99e8da280bf002402480291b5e11b400185f108d2024c21d842b089240fc6cb8269077a267c8098da3107620cc03984d3112a1fdc2d480b68097002402480291b5e000c2f8840f210643f420382df091a10ec6d886651b46365c02f85af07ee00048ef81e504722f9c6bc402d88a2011486e8029000600240168d131e2a40647d4898b1f2100b681690dd089e000c2f880091d4e0b7c5448b61267a0fd4332804b06e200b47ba80571e9a08f49f2402d8012020c0168f088097000c0048ced19ba346c1c28cfa805b000c004899f07c500a6014802d0096152c0048049014e014c0128d96809700b4014854b05c6002402480a7009600946da404b80fa00a40938003087e00b402580790a96002402480a7004a380c6b38db11b12058406492a10e2612ea03ec0030be210fc1de802d009600a42a580090092029ca148833202600946d8404b805a00a4233800305c600240248053009636d46448d971e7e36c46db91810cce1d240198da2809700a42a582d0805b40b4014c029229a00a4227802d00060b8c00490dd009601f499e946f07ea102404080ab1e363c244cf8efc81574374228803100060b8c00480831ef20ec47a84083800600244c586671e820b0c7b44081a8de10241fa868121ba000c00480571eea3adc228843f032e3d3411e8345041e091c94f407d801200a486e854b005a012c03e80570006182c2288fb51e9a1d04389823d2366091c2d08eb714d901f686e800305c6182c004807d1e3612042f8901903b901f600182e3001208542c280811f721144336807d1ea102060018585042a262c3339019000600247ca84511e8201f6389834e809700a40218029089e4374025846700060b8c0048d191a3640643a486691a2a341c01991b319f5012e025807d0d02000c17180091e7e4cf424584091a322d3c5a98d0707ea018467d407d80123cfc66e404b80123cfc68a403d847a0aba014c00305c6002402480291b6a0114644803d1b4636c4058899f1b6e087c6cb403d808a000c1718009009200a46da8403007a19a4025403d80120124644846b007a100c00182e31b6a17c423380810b520bb4010807d22ae09a4896848d1b62365c118823922a501f6201800900920b8c03e8db48103100c00182e3001201246da85f108ce190c03ec749009751bc6db403d8006182c0048049111e20d489680c31b2d00ce2f8803c805300b4001804900663cfc340888b00960eeca37824d21be00a41fa843100fa2c9c5958c8d190e3214619806104d2460c640407d87ea000c2f88467014e06a41de843f00fa061ca1491eb1066053c8098ed880fb000c21f83bd0be2112c233804900fa35ac0409421255d01f600180490126107c4cf80e880970b8c0248dc300923cfc00182e319221a044458dab08960feca37824d1b3e404c03e8833107a36043e78fe50f82020c950814b02ce28dc6b74033889600b4233854b00060b8c02480450066372c648805b0062370c336804b1b3e10fc2c183fd202620ec419883d0ace1f3c7f2883f0f8206146d58a470a92131403e8d81017a020c85c8d910e2618642f792c52306038c134938308fe02ac0c085530699020e17180490062016c08684e701064abc1078d6f030e28dc56e814f04d202e46c840bd8b52131402d854b00060b8c30580a711ee02f4086813105b2020c276820f0b9a2b4c56690310aa21a6c3ad8ae6817b13bc27984b5062a42140d9829f036101f60019013107a1f041fe803100b60b8c02482150762020ca308d90806700b402280330e92000c33485f108ce182c024807d191a061464385af0c86) (ReplayFast.packedGroup 6 0x4c40348019205a40842288169014e0f2c10b400789f2001c06e8087008a110c01680810172006404889b2800f13e4a37868107ea001c05d8019012211140338f3f00a2034c20480ef81d226cc09640bba05a00b42288225050e065c09980d2800f0eec340946f000e00640b181b31d7e06da003d46f07ea1a0403380bb1e7e014400380d3849a08ca028c3f5081208aa003c5f1012213e406981d103ce057c120800700a1034e2228091005e26cc1b7814e817751bc1dd8681028a0594528407588de11c4236807301da057403a801928de0fd405d80670812040a05dc47108da01cc076846f03b502ae2f887110cd2111404886f31e02220c28f84ca80e715a4236846f08e20574039801900eb05cc01680f880e711b42b48471008a0454237815d0eca146c017807309fe07dc03a80f90cd247240e680a080eb1d9405d407388e211ac091846f02ba1d9428d8073017603e2039c4450122011408a89b3023101365d18b8f170e2e4c0588b2c8097363464182871b22361c4cf8d84808f029c2658092807f00a468c402d82de010403991b300961c6427f860b21ba00fc01681c104ce0c8a01fc041008a46cc0258719205a17c411e803f02ee013419f403f808a01048d9804b079604b401f80468097011422881d121ba098480c804a80e701cc86e845103f608441e591b3041901ce816821e809b40b480c80c507f207b2023d01901d101062288045008e0104026823d00e600a40c281e7000202f2039c047009a08f40209475229a063a026c047008a07e40f981850097053c4c58142808f46cc86e80450376070404681851352024a020d1b3008a04b403e818501d200fe4c580b6805b40b40da4019835a01140d58047007e00b40d8804103de00640b3899f05be05ea023c04103de00b40d8801902ce10240bd899f035900fe02281ab008207bca3781ad07f600fa020c0411dea05ea020c04708060104a37803e8083100c01681b10032059c0d686670be201040398407054e16a40d580751166454c8fb820f072100fe0b0802d036200640b3803f045a06a438887490ad2109a023cef5008a06ac137817a805b1c6c0204019805a06c4237844d0082012c0cc80470ce206f41278f53020e0cec2d884cf20fa00640f44047808e05ec01681b10ce211bc226803f045a01040258199009a093c7a981071dc203cc2d884cf063a41f41af87350afe078c2c8935b04120acc24a86a301de0952026c5f90ce212fc0ef8632808f03c4020402d835a0104078817b089a00b40d583fd008e07bc2358403066606a4335867f035218fc241843502c1011e02080f102f600b40d58035007e08b44108841106a03ec2bf8c5a805b01040258199005900fe020804b033200fc016803f0082112c0cc804c807f0104a4a81b10f7a05ec1de81ad02ce17c421f8667030a07bc23085af07ee267c0008033035608e43a38047081e273449f8acb007e20fc3fb83e509ee153c262826d02c100fe020949503621ef40bd81ad02ce06140f7899f03560fdc3338583087e20cc43e83d1079a455401f849d0dbe4ccc12a4041808205ec20484490326059c06980aa8327010406b817a8157155c0d84041832607bc0558041036207d40b3844d008a06ac0d6805d1396116c335822d076606a20fac0410362034e0c981ef015601140d5898b035901060558041032607bc23794950cf208b421e818302ce162c02281ab01f620ec4198567107e2d4428185a903ea0a3c38c841b01a5064e77a817b030a08b421e8045035602ac0d683fd042a16248ce883b0ace1ecc0c981b1164a059c3338997019217b40d4870b07761b7c34087a88327064c226867125b5064e02281ab01563bd40bd8185045a10f40d6846b02ce19e45a885a9118619b40c981a884df0ff40d6413582b6049c0bb40db88fa09cc1569185112602d401080da81ab0fdc06a40118022107409a400380060e720fcc00303f1084e001821283a7000c0e9426b80060b72115c0030455099e001899c84b3000c5db425780062ee212ac0031a6109460018bae8497000c6534247800632a2121c0031c6508d60018e288467000c70e422d800634f2112c0031bb508860018dd6843f000c6e64219800638aa10bc0031c2108460018de2841b000c6f24209800634ca0fec003192d07ee0018de083ef000c6f441f5800634da0f9c0031c1107be0018d3a83db000c6ea41e78006327a0f2c0031c4507760018ba883af000c65041d18006326a0e3c003166107060018df48377000c64c41b58006373a0d8c0031a8906b60018d408357000c63d41a98006351a0ccc00316e1065e0018dec831f000c7184187800638da0bdc0031a7105de0018dd282d3000c6ee41678006350a0b0c0031a7d05760018e3c82af000c7254151800638d20a7c0031c0d050e0018e0c8283000c702413980063882098c0031c3d04b60018c9c8247000c7124119800638e208ac0031945040e0018e188203000c71740f9800638ea076c0031c7d03a60018e1481bf000c71340dd800638b2065c0031c8d03160018c948187000c72140bd8006329205cc0031c8902de0018e1a8157000c69a40a78006380204cc0031bfd024e0018df6811b000c6fc408780063922041c0031c8102060018caa80fb000c70b407b800637ea02fc003165d016e0018bbc809f))) (q (q (ReplayFast.packedGroup 6 0x60c028837305564d6c59681c716da2ce4055814d00d62cd2028c03f089a42542178183086e0cbc04481790172002c01481bb19022cf459d8ce7198602ac0a68caf04a609fc07091f12126503a01fc0b9089a0034005803f0376339c66e8471030615a41ae8ce50e9233940dd805716aa102c66d80ff00a100fe0c180550e6a02e40069077007e02e433f9419075e1bbc186403f8172020401f8055089a02fc3148b54817f02e4694808116da2dac0148c9300aa1c9413180d7003a113400681eb0bfe4d7408990451ea618dc0598eaf228a33540d38cc125ce0d7c1aa84a502162bbc4dc40558cfe098c05c844d097e00fc5aa800d0102015405e82470ad219ac10540b9889a002c33d872f018e06ec1318c65091101de03b8228801702e406380b90cf61134005825d03a102e676b8081017202fc00681150c7e02f400581d1089a071433f825f0292316c24c920903ce4634271812903b102fe76b8183048d02e622680b913ce425205cc00b1dae0742044c745267e0742005c44d0016228c0058ed7017a113405c823b065e035c00e80d3007e1cb413b8205017e022417a40d38b1208ec0cf808987ee0ccc0f3400b9dae02f405c823b01024014217846f08d611b412381e7022a0b9401f80d7003a11042c491df07ee002c17a82a90296022406240b980523b5c00c40b388e2038a055c73908e22724226800d184205e41ae8087156d00a63ef86470051021e272831a80e70114096401383ce132c123400d88da44b4009852f001a2d942918045001200a400c4013801a2d942918449089e00640228009849601a4004400d96ca11b40098523001a006485a850f010d0036236912d0a462d94032802f0026003428d854b016e0504158823306de1c64098867900e6083445080ab027101ce5b285230466004c00381d4808f024442f8867008e1f3427e406f8172055c4d980dc801b148c228801916ca11b42a5912d00ca01bc006827901d101be009852308da44b41d7837d16ca114400c8065041a13fc05b8233088a02444d981310cf24fe2032c0691616020a009c06f0026112c21c403b807600bc004401388da01bc283844b020e0194059844b08da141c0838013218a44140888523023a31540228229046e134c039824b0466277411a407380e601a40bb8117028101962918064816711b42258507020e044429180cb046e02cc032c065003102ce29180a980d204c2037c52300de1124226844f0032090c04ac06900f901be291846d16ca090c29781510bca121401683f5003233c4896807c80ab020408a8749048d01262c285891f1900c602490191b7e00c48c68f8300d23f0c22692da809303b423882ad1f3a43746df803101a63f140598d23012a3f0c7df85b900d2199c2d783fb1f06102456d4031806243746df403180623ebc33f8fc300d21ef47c140318cca034c7e280a91d2a02cc691803101da11c4156867f1f863efc8e48069021e3e0c2248055009211dc2018ac0809302cc6918049012203b462f8f9d136613fc0378edc81a703b433c82830c0a209c82890b68167398c07640a9a05a36fc04a8fc300a601a47c140959dae03b2024c43d088611147c18fc323fe36fa014c029005a091a014c1730495007609680a9003a0026096802901520022014c0b3198e340406980a9012a33f40148d03025a2d245a38c85088e03c407e828501d632cc84b8181009103c601483291a05034e05480291a0604b417080b38052340c0968471221902a601486791a0502560148d03252e04b2014c12d00522d1c23d40518b5e2c02014c12d08e200a48028d008053014467e812d0c7e11c45aa833917f60d7468283f519fe01d40148745198e025428080a9088e321442990ca815304b423880a9016609a40e7888f030a03dc67c40a9825a0164038820080eb1d2433285f108ca146c27c84430ad21c444b08963161a02a47368afa80a31134680843b19fa112c01484f9089e3214048846500a233e4265885f01ee21ac03a8d050866030419b83af0c4501d62268d01087633f4225802909f2113c642809108ca17c40288cf901ee223c420812d08e20ab431f868128de0fd467f85b90b5e199c1f2887115f901468c2812c804f12cc01383d6807b04ac5294015a1c20bea003c007200a01d420b946f0d020eec00c83f5091202442228067085210ac22482331e7e100c096805101d200f409889b3002a13e43a3810303fe1e9a01ec3bb019e00bc00384cd0006081c28182150b0a08fc0bb814126de3f7401e40cf829604d40d94075800e401428d80750cf206e424483f5089e112400c807300ce08cc3888051015719b438d82670b422c54295874080eb001c80280750032113c242808787ea437489682670b42021c119802d0261021e80c8087008a437421e80ab0196092c04185d5013102ae022845121ba40b428d802d0a62085c0678168810f08d4016821880eb001c80280730ad201d48968045001a01a4033824b07fa020a006c103001a03a203ac007200a01cc0039005225a011403a8dd113ba046a03ac445012208cc098812d016e19a42f8802f13660fec1b785af228202ac27f814104d208e40c5820c80e7021c89680690271001e28d847108de078422e8425085e01cc236847108de11ac0038074817701140f34007800e055c065946f0812) (ReplayFast.packedGroup 6 0x401433f8311031e09341fa882100fa210422085d5106a0234182825b0c1d006e00e844d023a006c8b784090966009c24588f70d0e0a041dc401b803a000400680050062006c62d810301d219fc22687bf04920ad40a492090271006e00e8001000a003433f900508624e2c24583f5006211340178029108220840ee814f004a09ac0ac802b003500a622087c5106a0c149a9857f093a47d49609176803b00740098015000208740188b0b005208ca018c0df05e202da014c447012200340028001161603a408180ef004a2084058850102ee210409c820d0f8a05b41ba8140803b004c00a8001001a0014080824303ca01a40c7807d01621024a378186802b11ac0c28243225a0252009c01d002a00040098019005e0014014803306de01a4006804f04a201ec0508043020500a600e8005002a17c4305800100260064017823f00621d94388866923923c0401481550a3600340e681f68063004c00c8015003a00142228001005e00cc1b7827502aa00a400680308067007400681188063047402780ed03ee09140664029801a028200ec001000a004c00c801500d213e42a58445005e024400e8007016e07c4077814108064d9470183af28de12340bb80cf027201d40df887f1b1e070200ec44501221024a37844909f2152c2f88007267a01bc388874904c9005600a851b03c1006e074809307fa0c0200ac0010026001400d80990032020c58582330892095c12c851b0276102402980150d3a1a6c89c8225046a16cc0ad85af07f626bc084860901a205fa00dc013003211140028001038a003407c84f901062c2c119840900a608940ad8015046a20846a68841021a51bc43080070a6612740c640158032020c5858ef50465004e009903302e6001401682330002004c21e802d02e6027480c8099046a17540414013800a00b40b9800102ea0a1c8168163044a065c8d9823302660fe480c8234800b004c0028019002a054400d8175042d006e0b980cb205a43740b480a7079646cc0984015800a006400d80050032004c0a881730196113c052902b2066029c0b483cb0261004e00080050032004c00a81688037114410b4015811e04c40b980cb21ba05f40538217080a030a009c005001740b400c40058002003400280cb0cfe002c1268130801700040068005019607840618001001a0014065867f164a1b9c1fe844d00b6009484a8169042e0564180802b014d0016054815d1dea030c02981690812111c305802f04320fec896946f01ea10c40ab81510e2215a427c815b21ce2b3c4d580470e820d7c6c7400180160004692800d0016000412580051a2e004c2048c208027002c000824b000a345c68f801d0e8a334428082730002002c12580051a2e1d146688013164634ac68684710052323c43c80b5003e005c02c8181282e30044488cbc8027002c0008005030a345a002c00b000200140068d1e800b002c000824b08e2152c0028d2b0cf209f44fe87dd016a343402c845f163600740e5801310820fa42d491690cb610ac451809e8027002c0008029191e092c0028d2b13fa343458d801d0396117c1df87dd00da007c238827d016a19e427c8445055a02445b18b5f106a20648d2920126a617bc1098cbd093a0c3c00a400580160004002812f049500262388893004209cc05a80b303364f52002c0010016001468683bf08ca13e40148c8f088a092c2388091003a224c02c845b1802084c42092b3034900160058001230a092a000c005230a00140048001000a00a40ce8c908003001400680290002322c004c069025e0072000c0010892303c0024001803a01a426e801d08ca17c40028471001600a45958b2d164e323464380630b5e0fdc18f80010066191403082390e9209a46408c930d0215d2002c005000e004c0eb40058052006401880050026075c38c81d1048a0024340800d003602f412386670052006402f81c714c608fc02a4013807e014400e4005801202f40068115005200640338005084213dc27c850119de075c0fe824702da05ac33381d1018a090401b9472800b00a400c81c7000a004c0eb815f034e056c0e881890189004e03380090d0202f40148019088e02440068115027e091c2f884650cce2c144ab87310ff207442b382410c3d001603380090d0202f40148019088e0244006811500be071c00281d7027e091c2f884650cce09d458289bf12ae06ec29e83df0ff100160148019088e024400681150a6e217c009800500724ff40e981ba802700a400c84470a6e217c03380090d02024400681c303a2006c8c6801280cf0024014801900160074a3e8066801300a400c80310102003408a800903ae15a438884f90052006402f81c700a6031401b815b028e070c11f81d100ab010c0dd400980120146005821c801300a400c800b001100fe0148069003100c6034801c8017060c76b800b03b60202005ced70062002c0dd81c70eca00fc235844d0cfe00ac1ac403f9dae00c400581bb0eca03941ac4031801a00fc02a8cb902e2002c66f8b5716b2045423880511a2602e4226818306ba00c40148c8b16aa2fec15f82cb282a18a40d3808680ab00fc006800b19be2d5c5ac80d7022a014468981831a420074226840b1a12347414580d500b24bf46664051889a01da01fc32f0052113405c803f0112425421b85090a16)) (q (ReplayFast.packedGroup 6 0x398c000802f0062055404d87c920161f1c41b87c3107e007c3408013055a013c006811d07fa0bd41848327039212742bf80271042002c62e8f21000a3a42005c00308e2401400591851d05002e0018471225a40140038e03024e0a1c989821b00fe002a018c003003e1a040098471200a003400380251cc6000476d8edf1dce0ff46298289050e380c72b401f8006004c0038471200a44b4015803d004a398c0009365003e2f947728ecf1dbe175403f8eaa803f000c23890df200a001c012801f015e03640aa8e031d11007e0018e630002004c238900526ca089c86f8007225a00ac01e802f01360c9c0e487c30f8e127441f883700321294013801f1f3e3a0c8ce8e0311563c3a013c0030afe11c4802803d055a013c08e8c731f8e430474e8005800a47c200fc0031cc6000402e8471200a4d9411382ad009e0474600938918c613148f8802704e644ea009c003000e11c4802912d005600f47318001005e00947c580851d8e437c9b28f771ede004c00f402b800610ec220808516a9008e001827328b1007e3e18155013500760018e630002001c017900680330e7c7db40178006001c0488e63000202146178c3906ce111c4d94013800620fc003809701220094731800110423e14762837b007d001e001802501b6000c23883810072004c003800d1b75004e00187df0025005600180251cc600047728eab1d9e272c76f40138006001c00a8013074d0056001800708e200541c08dc6802b000c0038471002a0e046e040158006001c731800107f620844208835002a10ec2158449089a367401a83d1034a2f2a00ac037000611c400a80070702372200ac0031cc600043a4866b00120b12003c00308e244b400182730006013c00e86810c1600f408e800d08e20ab4731800110f21acc05a801f002e01b40c08051000e00ac14b8fdf0062013401191f1020a010400c823d009614540d9814b02f2010c01d87110ad200540198dc2800f000c23880b50d661a04027803d023a00341568e63076a068c8f88007009900ae001829d04721f7c011c00300a21acc027801d0d02182c01e8e63000206cc0a58053089642e4025802b0006398c000804f003a1a0401e800d006210fc1de86650e26012402385f10046011444140538006398c000804f003a1a04359803d001a00c421f8471016a0604332804300761c44024881d002a430a01dc04f003a1a0401e800d007636c2028c00308e202d4359800d009e00f400e8681023a0ab473181a1000e0484026c04d173d013e001847104f500760018b55000600f408e8471055a398c000844f003a47c41c38b83173e267c5c9401d889e01440018071076a0bac174803d023a003423882ad1cc6000400e884d009e02b418c82a280a3080c001404f8ec20c34015c02b1b8901266cc8dbd019236e2023c003087e0ef473180011b86404c4198009008b000c0128e63000201140238d65016235ba023cdfd285236aa022cdb91ad637f46d34043800619e434080251cc600046b88dcb1b8a36dc75a8dac808335ec6c080571b0602c46bb403d833a000a01dc0031cc6000401d803d00d236d44cf8da2807b00f47b4403f9eea01a46d840319b3636640188da0807b3dcc0588f78805700ac6d0402d853200b201dcf7b00d236da01cc7df000500de19c80028067000c2218e63000201a42c180c905aa356a018c0311b2900262f78008806302c46cf402d800611c415682930616445c43c402b9b5a267c6e54029985e01a45c94027862e0c6427840258e96000a00ec2fb07521bb48fd401b9f8220847cc40199b7a11cc6dc401588ca10f409e90e680273b5c001400b87aa002c0248f2e801752442c28f06800f000c22789fb1056028a002c2230079000e002800b0006001c04180130306030a009c0150c7e00b2003c003000a014c03480b6800700540168183000e00140298013046604e43368019003616140014019800a40b400c801500a6057c701814080370014029902d003219e400d81c50005006e00a800500a6001c01882330a3616840e08b15138e08fc3a0836914d1004e002902d00322c2c00091810065001e0028053000e004c01482328027001c00a801b0106060c33d90fd0025006e00d8ebb0306228c207844f00022c2c00c4007800a182c8168f3f00320004032860b000a40b400c80531e7e00ec00a801d1c06001c27c81f1028100560028015001a009200ac18f0056001481680790032009c002805300fa374400a81e4800b00340024031807e08ca002c031003600140208103007200dc3238018806f05dc0ad84f9006e060c119846f0cf2001c28181c3028101060208019008a000401380648083191c00d403f8e2204e2002c005007314e400d40058062001403e822103ca00e40228001004e090c6e88019089e0fdc86e89f1011a0ec40f94039800a063a018cb1b003700c400c8005003600b60228012803705cc0a880410485001600d8b1b0036458c0478004803700e400d802c800b001400c4039830600b60168039229a006201cc185006601a404140339ba22c2c05d402d807252540988233005a00cc00c403980e601e40134033800a01e40394031808a0012015c045000100a6022802782e600640c18004803b0034081401b82e6006433f90fd000b0074592801d0002004c002801b03ca) (q (ReplayFast.packedGroup 5 0x46141898665002a06040008227006211041de80910a0204dc3f887f3106e210c21193530032119425284108017000c0038009088201a41de8005047211c4802803d001a09cc8c288ab004601fc0d288510cca318c62e8c4518e617bc00f40098006002c0048471200a00f4896800d004a008c03f8c2b17ba140400b400b80060014003800b047e111c238803d225a003404880251cc6000402b8f051dfe3a8c8c2850113663bea005c003001211c48969005010a008a004c003000a08e423882ad225a40140038e6304e622ac18987ad010900160018471225a013c0038097004a00140348009001606440078011056e039c0a980fd20860d845ee829b00590046001800f000e009400480af029600140348471055a44b4027811d1cd63024019400f8006001c0128009015e052c002806908e20ab4896804f023a380c5e081948017000c004814b000e00140348471225a025c012911b035e0ebc073400980060024003800500d2111c238803d055a44b4027811d1cc600040178097004a026c3e1800f1f0e3b1401484650be247c40058010801f000c0038005088e398c000802f01361f0c7f287cb0ffe00240348471007a0ab4896804f023a00940098c391d9247c44268181249e003c00e807f1e09004e0018007000a111c7318001005e026c3e1883f0f96159c004806908e20ab4896804f023a009423285f1102e2084333808b0afe0d9c78091f1109a06040088ec11d46100c0c2870f28de047c76140119fca00449c240098006001c0028069088e11c401e82ad225a013c006811d1cc600040178c2b1efa3e048f88121076a06cc0a5808b00fe3bfa002c00308e2401401e912d001a398c0008007005e00ac002803101361f0c41f80091f763eac0c2801a8013000c0038471200a44b40158e63000200bc018809b0f8e20dc009803d055a013c08e8025001231cc7e38ee523e20ff42809353060a213424e81811172009a018c00308e20ab4802804f023a001c012814b015e00c4143815317ca395c019c12523e100c60018007004a02bc0a58471055a4014027811d1c062f340ca401f8006398c0008821108211940038091004a0b143a488190a023b9a004c003000a004c1de800708e24014896802b1cc60004017802501361f0c41f800907fa0bd4410801f28523b540c284d6803f000c23890050bde46140d28f0e8013000c0038471200a44b401580251f623b7c225800928510016001801f0d02001c2389005225a00ac01e82ad009e003408e8e63000200bc018815501361f0c42780051f8e318c7dd8fc923e21194060800b83022132002c003000e11c4802912d0056) (ReplayFast.packedGroup 2 0x1800b000e00240348005047211c4802803d055a00340128e6304e6461444980b500420164117942f065a0ebc2588f1f217200047dd8fc11f323c8422d8faa8003000c2388273016a0094002823911260084117942f065a398c00582ad075e12c478f90b91c0608c42f7831d000e00240349005007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33458 : (runProg 6 (evenMask 217) (s33458,get4 s33458 0) p33458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h80 h85 h88 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u104 (R u80 Z2479 80) 104) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z970 91),Z5370,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1848,Z6393,Z1848,Z1848⟩,⟨(R u101 Z2738 101),Z7093,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z161,Z3799,Z161,Z161⟩,⟨(R u85 Z1188 85),(R Z5570 u112 112),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 Z2049 104),Z6717,(R u104 Z2049 104),(R u104 Z2049 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7259,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u91 Z548 91),Z4360,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),(R Z5846 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),Z6845,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3142 121),(R Z7527 u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z724,Z4915,Z724,Z724⟩,⟨(R u27 Z1566 27),Z6062,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2544,Z6957,Z2544,Z2544⟩,⟨Z3278,Z7761,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1021 88),Z5406,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u37 Z1885 37),Z6531,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2778,Z7136,Z2778,Z2778⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3841,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z5710 u112 112),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2126,Z6742,Z2126,Z2126⟩,⟨(R u121 Z2942 121),Z7292,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4488 u112 112),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u85 Z1475 85),Z5870,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2335,Z6876,Z2335,Z2335⟩,⟨Z3188,Z7558,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z804 80),Z5115,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6098,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2590 u116 116),Z7000,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3312,(R Z7792 u116 116),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,Z5440,Z1115,Z1115⟩,⟨(R u37 Z1912 37),(R Z6588 u116 116),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2824,(R Z7167 u116 116),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z437 65),Z3887,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,Z5751,Z1330,Z1330⟩,⟨Z2162,Z6763,Z2162,Z2162⟩,⟨(R u121 Z2976 121),Z7353,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4584,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1511,Z5986,Z1511,Z1511⟩,⟨(R Z2377 u112 112),(R Z6897 u116 116),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3208,Z7699,Z3208,Z3208⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5175 u112 112),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6196,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2650,(R Z7031 u116 116),Z2650,Z2650⟩,⟨Z3359,Z7846,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3743,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1137 88),(R Z5489 u112 112),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u37 Z1970 37),(R Z6690 u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2857,Z7209,Z2857,Z2857⟩⟩,⟨⟨Z498,Z4188,Z498,Z498⟩,⟨(R u27 Z1377 27),Z5782,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2257 108),(R Z6802 u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3073 u44 44),(R Z7393 u116 116),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u80 Z698 80),(R Z4669 u112 112),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1539,Z6019,Z1539,Z1539⟩,⟨(R Z2430 u112 112),Z6921,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3262,(R Z7729 u116 116),Z3262,Z3262⟩⟩,⟨⟨Z924,(R Z5294 u112 112),Z924,Z924⟩,⟨Z1765,(R Z6278 u116 116),Z1765,Z1765⟩,⟨Z2667,Z7054,Z2667,Z2667⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),Z5377,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6496,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7122,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z189 u72 72),Z3816,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1228 88),Z5587,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u112 112),Z6725,(R (R u104 (R Z2061 u72 72) 104) u112 112),(R (R u104 (R Z2061 u72 72) 104) u112 112)⟩,⟨(R u57 Z2929 57),Z7280,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4404,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),(R Z5850 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2307 101),Z6851,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3155,Z7533,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z751 80),Z5016,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1586 91),Z6078,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2557,Z6986,Z2557,Z2557⟩,⟨Z3282,(R Z7765 u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1032 88),Z5410,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1891 101),Z6550,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,Z7142,Z2790,Z2790⟩⟩,⟨⟨(R u8 Z308 8),Z3860,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5716,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2144 108),Z6746,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2947 57),(R Z7316 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4516,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1483,Z5954,Z1483,Z1483⟩,⟨Z2342,(R Z6880 u116 116),Z2342,Z2342⟩,⟨Z3196,(R Z7562 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5142,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u88 Z1641 88),Z6136,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2594,Z7006,Z2594,Z2594⟩,⟨(R Z3316 u112 112),(R Z7833 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u85 Z1125 85) 88),Z5448,(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z6594,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2831,Z7171,Z2831,Z2831⟩⟩,⟨⟨Z455,(R Z4096 u112 112),Z455,Z455⟩,⟨Z1347,(R Z5768 u112 112),Z1347,Z1347⟩,⟨Z2188,Z6770,Z2188,Z2188⟩,⟨(R u121 Z2980 121),Z7360,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4612,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1515,Z5992,Z1515,Z1515⟩,⟨(R Z2381 u112 112),Z6901,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3219,Z7704,Z3219,Z3219⟩⟩,⟨⟨Z896,Z5180,Z896,Z896⟩,⟨Z1712,(R Z6220 u116 116),Z1712,Z1712⟩,⟨Z2654,Z7035,Z2654,Z2654⟩,⟨Z3376,(R Z7850 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3750,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z5495,Z1148,Z1148⟩,⟨(R u37 Z1974 37),(R Z6696 u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2861,Z7214,Z2861,Z2861⟩⟩,⟨⟨Z507,(R Z4288 u112 112),Z507,Z507⟩,⟨(R u91 Z1381 91),Z5788,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2265 108),Z6829,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3077 u44 44),Z7397,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z703,Z4684,Z703,Z703⟩,⟨Z1546,Z6024,Z1546,Z1546⟩,⟨Z2438,Z6927,Z2438,Z2438⟩,⟨Z3266,Z7735,Z3266,Z3266⟩⟩,⟨⟨Z930,Z5324,Z930,Z930⟩,⟨Z1788,Z6286,Z1788,Z1788⟩,⟨Z2671,Z7063,Z2671,Z2671⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z999,Z5381,Z999,Z999⟩,⟨(R u37 Z1873 37),Z6516,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2760,Z7126,Z2760,Z2760⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3821,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u88 Z1234 88),(R Z5632 u112 112),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u57 Z2080 57),Z6729,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2933 121),Z7284,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z586 u16 16),Z4440,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1424 91),Z5854,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),Z6855,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3172,Z7537,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z755 80),Z5083,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1596 91),(R Z6086 u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,Z6990,Z2574,Z2574⟩,⟨Z3288,Z7782,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5417,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z6558,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R Z7159 u116 116),Z2797,Z2797⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3864,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5735 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2150,Z6753,Z2150,Z2150⟩,⟨(R u57 Z2951 57),Z7343,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4532,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1501,Z5960,Z1501,Z1501⟩,⟨Z2350,Z6884,Z2350,Z2350⟩,⟨Z3200,Z7566,Z3200,Z3200⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z5154,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u88 Z1647 88),Z6152,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2639,(R Z7023 u116 116),Z2639,Z2639⟩,⟨Z3323,(R Z7837 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1129 85),Z5460,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1936 101),Z6665,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2839,Z7179,Z2839,Z2839⟩⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,⟨Z1354,(R Z5773 u112 112),Z1354,Z1354⟩,⟨(R u108 Z2200 108),Z6776,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7369,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z678,Z4644,Z678,Z678⟩,⟨Z1523,Z6006,Z1523,Z1523⟩,⟨Z2388,Z6908,Z2388,Z2388⟩,⟨Z3240,Z7721,Z3240,Z3240⟩⟩,⟨⟨Z905,Z5184,Z905,Z905⟩,⟨Z1735,Z6226,Z1735,Z1735⟩,⟨Z2658,Z7042,Z2658,Z2658⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3757,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u85 Z1176 85) 88),Z5500,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6702,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u104 Z2888 104),(R Z7244 u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z511,Z4304,Z511,Z511⟩,⟨(R u91 Z1385 91),(R Z5819 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6835 u116 116),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u57 Z3106 57),Z7517,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z709 80),Z4700,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1550,Z6032,Z1550,Z1550⟩,⟨(R u57 Z2490 57),Z6931,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3270,Z7740,Z3270,Z3270⟩⟩,⟨⟨Z934,Z5341,Z934,Z934⟩,⟨Z1814,Z6364,Z1814,Z1814⟩,⟨(R u37 Z2703 37),Z7067,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u24 24),(R Z5401 u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1879 37),Z6525,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2774,Z7132,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z261 8),Z3830,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u88 Z1242 88),Z5641,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u121 Z2109 121),Z6734,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2938 121),(R Z7288 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4460,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1429 91),Z5861,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2325,Z6872,Z2325,Z2325⟩,⟨Z3178,Z7554,Z3178,Z3178⟩⟩,⟨⟨(R u80 Z760 80),Z5089,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6093,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2586,Z6996,Z2586,Z2586⟩,⟨Z3295,Z7788,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5433,Z1095,Z1095⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6564,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2803,(R Z7163 u116 116),Z2803,Z2803⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3875,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1307,Z5741,Z1307,Z1307⟩,⟨(R u108 Z2157 108),Z6759,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2956 57),(R Z7349 u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z643,Z4548,Z643,Z643⟩,⟨Z1505,Z5968,Z1505,Z1505⟩,⟨Z2354,Z6891,Z2354,Z2354⟩,⟨Z3204,(R Z7693 u116 116),Z3204,Z3204⟩⟩,⟨⟨(R u1 Z840 1),Z5162,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u80 Z1651 80),Z6160,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2645 u116 116),(R Z7027 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3339,Z7842,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨(R u88 Z1133 88),Z5470,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u101 Z1940 101),(R Z6674 u116 116),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2853,Z7186,Z2853,Z2853⟩⟩,⟨⟨Z485,(R Z4164 u112 112),Z485,Z485⟩,⟨(R u27 Z1363 27),Z5778,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2222,Z6796,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7388 u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z688,(R Z4660 u112 112),Z688,Z688⟩,⟨Z1532,Z6012,Z1532,Z1532⟩,⟨Z2401,Z6914,Z2401,Z2401⟩,⟨Z3257,Z7725,Z3257,Z3257⟩⟩,⟨⟨Z913,Z5190,Z913,Z913⟩,⟨Z1760,Z6252,Z1760,Z1760⟩,⟨Z2663,(R Z7049 u116 116),Z2663,Z2663⟩,Z3395⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u88 Z1181 88),Z5507,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z1998 101),Z6712,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7251,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u27 Z528 27),Z4328,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1391 91),(R Z5841 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),Z6839,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3132 121),Z7521,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4720,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1558 27),Z6040,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),Z6953,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3274,Z7757,Z3274,Z3274⟩⟩,⟨⟨(R u27 Z945 27),Z5357,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1822,(R Z6386 u116 116),Z1822,Z1822⟩,⟨(R u101 Z2729 101),Z7089,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3508,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z971 91),Z5372,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6394,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u101 Z2740 101),Z7094,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z165,Z3810,Z165,Z165⟩,⟨(R u85 Z1190 85),Z5572,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R u104 Z2058 104) u112 112),Z6720,(R (R u104 Z2058 104) u112 112),(R (R u104 Z2058 104) u112 112)⟩,⟨(R u57 Z2915 57),Z7262,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4364,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),(R Z5847 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2294 37),Z6846,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3143 121),Z7528,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z735,Z4946,Z735,Z735⟩,⟨(R u27 Z1571 27),Z6064,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2553,Z6958,Z2553,Z2553⟩,⟨Z3279,Z7762,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3598,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1026 88),Z5407,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1888 37),Z6534,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2779,Z7139,Z2779,Z2779⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3854,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5711,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z2134,Z6743,Z2134,Z2134⟩,⟨(R u121 Z2943 121),Z7310,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4504,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1476,Z5871,Z1476,Z1476⟩,⟨Z2336,Z6877,Z2336,Z2336⟩,⟨Z3192,Z7559,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z806 80),Z5116,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1632 u16 16) u24 24),Z6100,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R Z2591 u116 116),Z7003,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨(R Z3313 u112 112),(R Z7793 u116 116),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u85 Z1122 85) 88),Z5441,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨(R u37 Z1913 37),Z6590,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2827,(R Z7168 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z441 65),Z3891,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1331,Z5760,Z1331,Z1331⟩,⟨Z2168,Z6765,Z2168,Z2168⟩,⟨(R u121 Z2977 121),Z7356,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4588,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1512,Z5987,Z1512,Z1512⟩,⟨(R Z2378 u112 112),Z6898,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3209,Z7700,Z3209,Z3209⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5176 u112 112),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6198,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2651,(R Z7032 u116 116),Z2651,Z2651⟩,⟨Z3372,Z7847,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,(R Z5490 u112 112),Z1139,Z1139⟩,⟨(R u37 Z1971 37),(R Z6692 u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2858,(R Z7211 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z501,(R Z4228 u112 112),Z501,Z501⟩,⟨(R u91 Z1378 91),Z5783,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2259 108),Z6803,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3074,(R Z7394 u116 116),Z3074,Z3074⟩⟩,⟨⟨(R u80 Z699 80),(R Z4671 u112 112),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1543,Z6020,Z1543,Z1543⟩,⟨(R Z2431 u112 112),Z6922,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3263,Z7730,Z3263,Z3263⟩⟩,⟨⟨Z925,(R Z5320 u112 112),Z925,Z925⟩,⟨Z1773,(R Z6280 u116 116),Z1773,Z1773⟩,⟨Z2668,Z7057,Z2668,Z2668⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z982 91),Z5378,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 Z1857 104),Z6498,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2753,Z7123,Z2753,Z2753⟩⟩,⟨⟨(R Z190 u72 72),Z3817,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1229 88),Z5602,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u112 112),Z6726,(R (R u104 (R Z2062 u72 72) 104) u112 112),(R (R u104 (R Z2062 u72 72) 104) u112 112)⟩,⟨(R u121 Z2930 121),Z7281,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z560,Z4416,Z560,Z560⟩,⟨(R u91 Z1421 91),(R Z5851 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),(R Z6852 u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,Z7534,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z752 80),Z5019,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1590 91),Z6080,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,Z6987,Z2560,Z2560⟩,⟨Z3283,Z7766,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1039 u116 116),Z5411,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1892 101),Z6552,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2792,Z7143,Z2792,Z2792⟩⟩,⟨⟨Z326,Z3861,Z326,Z326⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5732 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2145 108),Z6747,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2948 57),Z7317,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4520,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u85 Z1493 85),Z5955,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2343,Z6881,Z2343,Z2343⟩,⟨Z3197,(R Z7563 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),(R Z5150 u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R u88 Z1643 88),Z6146,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2595,Z7007,Z2595,Z2595⟩,⟨Z3317,Z7834,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1126 85),Z5452,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6598,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2832,Z7172,Z2832,Z2832⟩⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,⟨Z1350,(R Z5769 u112 112),Z1350,Z1350⟩,⟨(R Z2193 u44 44),Z6773,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2981 121),Z7365,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z671,Z4616,Z671,Z671⟩,⟨Z1516,Z5994,Z1516,Z1516⟩,⟨Z2382,Z6903,Z2382,Z2382⟩,⟨Z3233,Z7718,Z3233,Z3233⟩⟩,⟨⟨Z898,Z5181,Z898,Z898⟩,⟨Z1726,Z6222,Z1726,Z1726⟩,⟨Z2655,Z7036,Z2655,Z2655⟩,⟨Z3378,(R Z7851 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3752,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z5496,Z1167,Z1167⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6698 u116 116),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2864,Z7238,Z2864,Z2864⟩⟩,⟨⟨Z508,Z4292,Z508,Z508⟩,⟨(R u91 Z1382 91),(R Z5796 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2269 108),Z6830,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3094 108),Z7512,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z704,Z4688,Z704,Z704⟩,⟨Z1547,Z6026,Z1547,Z1547⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6928 u116 116),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3267,Z7736,Z3267,Z3267⟩⟩,⟨⟨Z931,Z5326,Z931,Z931⟩,⟨Z1791,Z6288,Z1791,Z1791⟩,⟨Z2672,(R Z7064 u116 116),Z2672,Z2672⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1004,Z5384,Z1004,Z1004⟩,⟨(R u37 Z1875 37),(R Z6518 u116 116),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2762,Z7127,Z2762,Z2762⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3823,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u88 Z1236 88),(R Z5637 u112 112),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u121 Z2093 121),Z6730,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),Z7285,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4444 u112 112),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),Z5857,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),Z6869,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3173,Z7538,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z757 80),Z5084,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1597 91),(R Z6088 u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2577,Z6991,Z2577,Z2577⟩,⟨Z3291,Z7784,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5425,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z6560,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2800,Z7160,Z2800,Z2800⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3866,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5736 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2154 108),Z6754,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2952 57),Z7344,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z639,Z4536,Z639,Z639⟩,⟨Z1502,Z5962,Z1502,Z1502⟩,⟨Z2351,Z6885,Z2351,Z2351⟩,⟨Z3201,Z7688,Z3201,Z3201⟩⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z5155,(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R u80 Z1648 80),(R Z6154 u116 116),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2641 u116 116),Z7024,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3326,(R Z7838 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1130 85),Z5462,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1937 101),Z6668,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2840,Z7182,Z2840,Z2840⟩⟩,⟨⟨Z480,Z4140,Z480,Z480⟩,⟨Z1355,Z5774,Z1355,Z1355⟩,⟨(R u108 Z2201 108),Z6777,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7384 u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z679,(R Z4652 u112 112),Z679,Z679⟩,⟨Z1525,Z6007,Z1525,Z1525⟩,⟨Z2389,Z6911,Z2389,Z2389⟩,⟨Z3245,Z7722,Z3245,Z3245⟩⟩,⟨⟨Z906,Z5187,Z906,Z906⟩,⟨Z1736,Z6228,Z1736,Z1736⟩,⟨Z2660,Z7043,Z2660,Z2660⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u85 Z1177 85) 88),Z5502,(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,⟨(R u101 Z1995 101),Z6704,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u88 Z2889 88),Z7245,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z512,Z4308,Z512,Z512⟩,⟨(R u91 Z1387 91),(R Z5838 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z6836,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u57 Z3111 57),(R Z7518 u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 Z710 80),Z4704,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1551,Z6034,Z1551,Z1551⟩,⟨(R u121 Z2516 121),Z6948,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,Z7754,Z3271,Z3271⟩⟩,⟨⟨Z935,Z5346,Z935,Z935⟩,⟨Z1817,Z6366,Z1817,Z1817⟩,⟨(R u37 Z2706 37),Z7084,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1013,Z5403,Z1013,Z1013⟩,⟨(R u37 Z1880 37),Z6526,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2775,(R Z7133 u116 116),Z2775,Z2775⟩⟩,⟨⟨Z272,Z3833,Z272,Z272⟩,⟨(R u88 Z1245 88),Z5642,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2112,Z6737,Z2112,Z2112⟩,⟨(R u121 Z2939 121),(R Z7289 u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4464,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1430 91),Z5862,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2329,Z6873,Z2329,Z2329⟩,⟨Z3181,Z7555,Z3181,Z3181⟩⟩,⟨⟨Z766,Z5090,Z766,Z766⟩,⟨(R Z1628 u24 24),Z6094,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2587,(R Z6997 u116 116),Z2587,Z2587⟩,⟨Z3301,Z7789,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R Z5436 u112 112),Z1112,Z1112⟩,⟨Z1905,Z6566,Z1905,Z1905⟩,⟨Z2804,Z7164,Z2804,Z2804⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨Z1324,Z5742,Z1324,Z1324⟩,⟨(R u108 Z2158 108),(R Z6760 u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2973 121),Z7350,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z644,Z4552,Z644,Z644⟩,⟨Z1506,Z5974,Z1506,Z1506⟩,⟨Z2355,Z6892,Z2355,Z2355⟩,⟨Z3205,Z7694,Z3205,Z3205⟩⟩,⟨⟨(R Z852 u21 21),(R Z5172 u112 112),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z6162,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2646,Z7028,Z2646,Z2646⟩,⟨Z3341,(R Z7843 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1134 88),Z5471,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z1941 101),(R Z6676 u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2854,Z7187,Z2854,Z2854⟩⟩,⟨⟨Z491,Z4176,Z491,Z491⟩,⟨(R u27 Z1365 27),Z5779,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2251 108),Z6797,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7389,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z689,(R Z4664 u112 112),Z689,Z689⟩,⟨Z1533,(R Z6014 u116 116),Z1533,Z1533⟩,⟨Z2406,Z6915,Z2406,Z2406⟩,⟨Z3258,Z7726,Z3258,Z3258⟩⟩,⟨⟨Z918,Z5191,Z918,Z918⟩,⟨Z1761,Z6254,Z1761,Z1761⟩,⟨Z2664,Z7050,Z2664,Z2664⟩,Z3412⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3780,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R u88 Z1182 88),Z5529,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u101 Z1999 101),Z6713,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u104 Z2899 104),(R Z7253 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4344 u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),(R Z5842 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2281 37),Z6842,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3136 121),Z7522,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z716,Z4724,Z716,Z716⟩,⟨(R u27 Z1560 27),Z6046,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),Z6954,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3275,Z7758,Z3275,Z3275⟩⟩,⟨⟨(R u27 Z954 27),Z5361,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1828,(R Z6388 u116 116),Z1828,Z1828⟩,⟨(R u101 Z2732 101),Z7090,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3510,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z973 91),(R Z5375 u112 112),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1851 104),Z6398,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7118,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z183,Z3811,Z183,Z183⟩,⟨Z1193,Z5574,Z1193,Z1193⟩,⟨(R (R u104 (R Z2059 u72 72) 104) u112 112),Z6721,(R (R u104 (R Z2059 u72 72) 104) u112 112),(R (R u104 (R Z2059 u72 72) 104) u112 112)⟩,⟨(R u57 Z2918 57),Z7263,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4380,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),(R Z5848 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2296 37),Z6847,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3144 121),Z7529,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z738,(R Z5014 u112 112),Z738,Z738⟩,⟨(R u91 Z1580 91),Z6066,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2554,Z6982,Z2554,Z2554⟩,⟨Z3280,(R Z7763 u116 116),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1027 88),Z5408,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1889 101),Z6536,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2780,Z7140,Z2780,Z2780⟩⟩,⟨⟨(R Z298 u69 69),Z3858,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5712,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2135,(R Z6744 u116 116),Z2135,Z2135⟩,⟨(R u121 Z2945 121),Z7311,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4508,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u85 Z1481 85),Z5946,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2339,(R Z6878 u116 116),Z2339,Z2339⟩,⟨Z3193,Z7560,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z809 80),Z5117,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u88 Z1634 88),Z6128,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2592,Z7004,Z2592,Z2592⟩,⟨(R Z3314 u112 112),Z7795,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u85 Z1123 85) 88),Z5442,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨(R u37 Z1914 37),Z6592,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2829,(R Z7169 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1344,Z5763,Z1344,Z1344⟩,⟨Z2170,Z6768,Z2170,Z2170⟩,⟨(R u121 Z2978 121),(R Z7358 u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4596 u112 112),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1513,Z5988,Z1513,Z1513⟩,⟨(R Z2379 u112 112),Z6899,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3210,(R Z7701 u116 116),Z3210,Z3210⟩⟩,⟨⟨Z883,(R Z5177 u112 112),Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6216,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2652,(R Z7033 u116 116),Z2652,Z2652⟩,⟨Z3373,Z7848,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R Z5491 u112 112),Z1140,Z1140⟩,⟨(R u37 Z1972 37),(R Z6693 u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2859,Z7212,Z2859,Z2859⟩⟩,⟨⟨Z505,Z4244,Z505,Z505⟩,⟨(R u91 Z1379 91),Z5785,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2263 108),Z6804,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3075 u44 44),Z7395,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4672 u112 112),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1544,Z6021,Z1544,Z1544⟩,⟨(R Z2432 u112 112),Z6923,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3264,Z7731,Z3264,Z3264⟩⟩,⟨⟨Z927,Z5321,Z927,Z927⟩,⟨Z1786,Z6284,Z1786,Z1786⟩,⟨Z2669,Z7058,Z2669,Z2669⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z985,Z5379,Z985,Z985⟩,⟨(R u108 Z1859 108),Z6510,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2757,(R Z7124 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R Z192 u72 72),Z3818,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1231 88),Z5611,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u112 112),(R Z6727 u116 116),(R (R u104 (R Z2063 u72 72) 104) u112 112),(R (R u104 (R Z2063 u72 72) 104) u112 112)⟩,⟨(R u121 Z2931 121),Z7282,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z565,Z4428,Z565,Z565⟩,⟨(R u91 Z1422 91),(R Z5852 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),Z6853,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3168,(R Z7535 u116 116),Z3168,Z3168⟩⟩,⟨⟨(R u80 Z753 80),Z5020,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1591 91),Z6082,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2565,(R Z6988 u116 116),Z2565,Z2565⟩,⟨Z3284,Z7767,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R u85 Z1070 85),Z5412,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1894 101),(R Z6554 u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,Z7144,Z2794,Z2794⟩⟩,⟨⟨Z343,Z3862,Z343,Z343⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5733 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2147 108),Z6748,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2949 57),Z7318,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4524,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1496,Z5956,Z1496,Z1496⟩,⟨Z2345,Z6882,Z2345,Z2345⟩,⟨Z3198,Z7564,Z3198,Z3198⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z5151,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u80 Z1644 80),Z6148,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2597,Z7008,Z2597,Z2597⟩,⟨Z3319,Z7835,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1127 85),Z5454,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z6658 u116 116),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2834,Z7177,Z2834,Z2834⟩⟩,⟨⟨Z471,Z4108,Z471,Z471⟩,⟨Z1351,(R Z5771 u112 112),Z1351,Z1351⟩,⟨(R u108 Z2197 108),Z6774,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2982 121),(R Z7366 u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z676,(R Z4624 u112 112),Z676,Z676⟩,⟨Z1517,Z5996,Z1517,Z1517⟩,⟨Z2383,Z6906,Z2383,Z2383⟩,⟨Z3234,(R Z7719 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z901,Z5182,Z901,Z901⟩,⟨Z1733,Z6224,Z1733,Z1733⟩,⟨Z2656,Z7037,Z2656,Z2656⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3754,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1169 u21 21) u24 24),Z5497,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6700 u116 116),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2870,Z7242,Z2870,Z2870⟩⟩,⟨⟨Z509,Z4296,Z509,Z509⟩,⟨(R u91 Z1383 91),(R Z5798 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 Z2270 108) u112 112),Z6833,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u108 Z3097 108),Z7513,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z707,Z4692,Z707,Z707⟩,⟨Z1548,Z6028,Z1548,Z1548⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z6929,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3268,(R Z7737 u116 116),Z3268,Z3268⟩⟩,⟨⟨Z932,Z5334,Z932,Z932⟩,⟨Z1812,Z6358,Z1812,Z1812⟩,⟨Z2673,Z7065,Z2673,Z2673⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,(R Z5397 u112 112),Z1005,Z1005⟩,⟨(R u37 Z1876 37),(R Z6520 u116 116),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2766,Z7128,Z2766,Z2766⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3824,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u88 Z1238 88),Z5639,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u121 Z2096 121),Z6731,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2935 121),Z7286,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4448,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),Z5858,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),(R Z6870 u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3174,Z7552,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z758 80),Z5085,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1598 91),Z6090,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2584,Z6992,Z2584,Z2584⟩,⟨Z3292,Z7786,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5431,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z6561,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2801,Z7161,Z2801,Z2801⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3868,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5737 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2155 108),Z6755,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2954 57),Z7347,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z640,Z4540,Z640,Z640⟩,⟨Z1503,Z5964,Z1503,Z1503⟩,⟨Z2352,Z6887,Z2352,Z2352⟩,⟨Z3202,Z7691,Z3202,Z3202⟩⟩,⟨⟨Z830,Z5156,Z830,Z830⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6156 u116 116),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R Z2642 u116 116),Z7025,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3327,(R Z7839 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1131 85),(R Z5466 u112 112),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1938 101),Z6670,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2841,(R Z7184 u116 116),Z2841,Z2841⟩⟩,⟨⟨Z481,Z4148,Z481,Z481⟩,⟨Z1356,Z5775,Z1356,Z1356⟩,⟨(R u108 Z2203 108),Z6778,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7385,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z680,(R Z4656 u112 112),Z680,Z680⟩,⟨Z1530,Z6008,Z1530,Z1530⟩,⟨Z2392,Z6912,Z2392,Z2392⟩,⟨Z3246,(R Z7723 u116 116),Z3246,Z3246⟩⟩,⟨⟨Z908,Z5188,Z908,Z908⟩,⟨Z1737,Z6232,Z1737,Z1737⟩,⟨Z2661,Z7044,Z2661,Z2661⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u85 Z1178 85) 88),Z5503,(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,⟨(R u101 Z1996 101),Z6706,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u104 Z2893 104),Z7246,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u27 Z518 27),Z4312,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),(R Z5839 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u108 Z2275 108) u112 112),Z6837,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u57 Z3112 57),Z7519,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z711 80),Z4712,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1552,Z6036,Z1552,Z1552⟩,⟨(R u121 Z2519 121),Z6949,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3272,(R Z7755 u116 116),Z3272,Z3272⟩⟩,⟨⟨Z936,Z5350,Z936,Z936⟩,⟨Z1818,Z6378,Z1818,Z1818⟩,⟨(R u37 Z2708 37),Z7085,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1016 88),Z5404,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1882 37),Z6528,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2776,Z7134,Z2776,Z2776⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3835,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5651,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2117,Z6738,Z2117,Z2117⟩,⟨(R u121 Z2940 121),Z7290,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4468,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1447,Z5863,Z1447,Z1447⟩,⟨Z2332,(R Z6874 u116 116),Z2332,Z2332⟩,⟨Z3186,Z7556,Z3186,Z3186⟩⟩,⟨⟨Z768,Z5091,Z768,Z768⟩,⟨(R Z1629 u16 16),Z6095,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2588 u116 116),Z6998,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3305,Z7790,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,Z5437,Z1113,Z1113⟩,⟨(R u37 Z1910 37),Z6578,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2805,Z7165,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1325,Z5747,Z1325,Z1325⟩,⟨Z2160,Z6761,Z2160,Z2160⟩,⟨(R u121 Z2974 121),Z7351,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z647,(R Z4564 u112 112),Z647,Z647⟩,⟨Z1507,Z5976,Z1507,Z1507⟩,⟨Z2374,Z6895,Z2374,Z2374⟩,⟨Z3206,Z7695,Z3206,Z3206⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5173 u112 112),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6164,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2648,Z7029,Z2648,Z2648⟩,⟨Z3351,(R Z7844 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1135 88),Z5472,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1958,Z6680,Z1958,Z1958⟩,⟨Z2855,Z7204,Z2855,Z2855⟩⟩,⟨⟨Z495,Z4180,Z495,Z495⟩,⟨(R u27 Z1372 27),Z5780,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2252 108),Z6800,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7391,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z690,(R Z4667 u112 112),Z690,Z690⟩,⟨Z1535,(R Z6016 u116 116),Z1535,Z1535⟩,⟨Z2427,Z6916,Z2427,Z2427⟩,⟨Z3259,(R Z7727 u116 116),Z3259,Z3259⟩⟩,⟨⟨Z920,Z5192,Z920,Z920⟩,⟨Z1762,Z6256,Z1762,Z1762⟩,⟨Z2665,Z7051,Z2665,Z2665⟩,Z3413⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3793,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u88 Z1184 88),Z5536,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u101 Z2000 101),Z6714,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u88 Z2900 88),Z7254,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u91 Z541 91),Z4348,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),(R Z5843 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2284 37),Z6843,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3137 121),Z7525,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z717,Z4728,Z717,Z717⟩,⟨(R u27 Z1564 27),Z6058,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,(R Z6955 u116 116),Z2537,Z2537⟩,⟨Z3276,(R Z7759 u116 116),Z3276,Z3276⟩⟩,⟨⟨(R u91 Z964 91),(R Z5366 u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1834,Z6390,Z1834,Z1834⟩,⟨(R u101 Z2734 101),(R Z7091 u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3512,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z977 91),Z5376,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1853 108),Z6494,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7119,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z188 u72 72),Z3813,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1194,Z5576,Z1194,Z1194⟩,⟨(R u104 (R Z2060 u72 72) 104),Z6722,(R u104 (R Z2060 u72 72) 104),(R u104 (R Z2060 u72 72) 104)⟩,⟨(R u57 Z2926 57),(R Z7279 u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4396 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R Z5849 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z6850,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3150 121),Z7530,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z739,Z5015,Z739,Z739⟩,⟨(R u91 Z1585 91),Z6068,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2555,Z6983,Z2555,Z2555⟩,⟨Z3281,(R Z7764 u116 116),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,Z5409,Z1029,Z1029⟩,⟨(R u101 Z1890 101),Z6546,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2784,(R Z7141 u116 116),Z2784,Z2784⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1254,Z5715,Z1254,Z1254⟩,⟨(R Z2138 u44 44),Z6745,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2946,Z7314,Z2946,Z2946⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4512,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u85 Z1482 85),Z5953,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2341,(R Z6879 u116 116),Z2341,Z2341⟩,⟨Z3194,(R Z7561 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u80 Z815 80),Z5127,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6130,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R Z2593 u116 116),(R Z7005 u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨(R Z3315 u112 112),Z7796,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u85 Z1124 85) 88),Z5443,(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,⟨(R u37 Z1915 37),Z6593,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2830,Z7170,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,Z5767,Z1345,Z1345⟩,⟨Z2181,Z6769,Z2181,Z2181⟩,⟨(R u121 Z2979 121),Z7359,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4608,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1514,Z5990,Z1514,Z1514⟩,⟨Z2380,Z6900,Z2380,Z2380⟩,⟨Z3211,Z7702,Z3211,Z3211⟩⟩,⟨⟨Z894,Z5179,Z894,Z894⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6218 u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2653,Z7034,Z2653,Z2653⟩,⟨Z3375,(R Z7849 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,Z5494,Z1141,Z1141⟩,⟨(R u37 Z1973 37),(R Z6694 u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2860,Z7213,Z2860,Z2860⟩⟩,⟨⟨Z506,Z4272,Z506,Z506⟩,⟨(R u91 Z1380 91),Z5787,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2264 108),Z6805,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3076 u44 44),Z7396,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u80 Z701 80),Z4680,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1545,Z6022,Z1545,Z1545⟩,⟨(R Z2433 u112 112),Z6926,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3265,Z7732,Z3265,Z3265⟩⟩,⟨⟨Z929,Z5322,Z929,Z929⟩,⟨Z1787,Z6285,Z1787,Z1787⟩,⟨Z2670,Z7062,Z2670,Z2670⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,Z5380,Z989,Z989⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6514,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2758,Z7125,Z2758,Z2758⟩⟩,⟨⟨(R Z193 u72 72),Z3820,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1232 88),Z5616,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u57 Z2067 57),Z6728,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),(R Z7283 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z579,Z4436,Z579,Z579⟩,⟨(R u91 Z1423 91),Z5853,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),Z6854,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3169,Z7536,Z3169,Z3169⟩⟩,⟨⟨(R u80 Z754 80),Z5082,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1592 91),Z6084,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2573,Z6989,Z2573,Z2573⟩,⟨Z3285,Z7768,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5415,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1895 101),(R Z6556 u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2796,Z7158,Z2796,Z2796⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3863,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5734 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2148,Z6750,Z2148,Z2148⟩,⟨(R u57 Z2950 57),Z7319,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4528 u112 112),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1500,Z5958,Z1500,Z1500⟩,⟨Z2348,Z6883,Z2348,Z2348⟩,⟨Z3199,Z7565,Z3199,Z3199⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z5152,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6150,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2600,Z7022,Z2600,Z2600⟩,⟨Z3321,Z7836,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1128 85),Z5458,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z6660 u116 116),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2837,Z7178,Z2837,Z2837⟩⟩,⟨⟨Z475,Z4112,Z475,Z475⟩,⟨Z1353,(R Z5772 u112 112),Z1353,Z1353⟩,⟨(R u108 Z2198 108),(R Z6775 u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7367,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z677,Z4640,Z677,Z677⟩,⟨Z1518,Z6005,Z1518,Z1518⟩,⟨Z2385,Z6907,Z2385,Z2385⟩,⟨Z3239,Z7720,Z3239,Z3239⟩⟩,⟨⟨Z904,Z5183,Z904,Z904⟩,⟨Z1734,Z6225,Z1734,Z1734⟩,⟨Z2657,Z7039,Z2657,Z2657⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u85 Z1175 85) 88),Z5498,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6701,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2881 u24 24),Z7243,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z510,Z4300,Z510,Z510⟩,⟨(R u91 Z1384 91),Z5802,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6834,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R Z3100 u116 116),Z7516,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 Z708 80),Z4696,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1549,Z6030,Z1549,Z1549⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z6930,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3269,Z7738,Z3269,Z3269⟩⟩,⟨⟨Z933,Z5340,Z933,Z933⟩,⟨Z1813,Z6362,Z1813,Z1813⟩,⟨Z2700,Z7066,Z2700,Z2700⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,(R Z5398 u112 112),Z1009,Z1009⟩,⟨(R u37 Z1878 37),Z6522,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2771,Z7131,Z2771,Z2771⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u88 Z1240 88),Z5640,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u121 Z2102 121),Z6732,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2936 121),(R Z7287 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4456,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1428 91),Z5860,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2322 101),Z6871,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3177,(R Z7553 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u80 Z759 80),Z5087,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1606,Z6092,Z1606,Z1606⟩,⟨Z2585,Z6995,Z2585,Z2585⟩,⟨Z3294,(R Z7787 u116 116),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5432,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z6562,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2802,Z7162,Z2802,Z2802⟩⟩,⟨⟨(R u8 Z354 8),Z3874,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5739,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2156 108),Z6758,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2955 57),Z7348,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z642,Z4544,Z642,Z642⟩,⟨Z1504,Z5966,Z1504,Z1504⟩,⟨Z2353,Z6890,Z2353,Z2353⟩,⟨Z3203,Z7692,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z833 1),Z5159,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u88 Z1650 88),Z6158,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2644 u116 116),Z7026,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3337,Z7840,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨(R u88 Z1132 88),Z5467,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1939 101),Z6672,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2850,Z7185,Z2850,Z2850⟩⟩,⟨⟨Z484,Z4160,Z484,Z484⟩,⟨Z1357,Z5776,Z1357,Z1357⟩,⟨Z2209,Z6795,Z2209,Z2209⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7387,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z681,(R Z4659 u112 112),Z681,Z681⟩,⟨Z1531,Z6010,Z1531,Z1531⟩,⟨Z2394,(R Z6913 u116 116),Z2394,Z2394⟩,⟨Z3247,Z7724,Z3247,Z3247⟩⟩,⟨⟨Z909,Z5189,Z909,Z909⟩,⟨Z1759,Z6250,Z1759,Z1759⟩,⟨Z2662,Z7047,Z2662,Z2662⟩,Z3390⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R u88 Z1180 88),Z5505,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u101 Z1997 101),Z6710,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u88 Z2894 88),Z7247,(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨(R u27 Z522 27),Z4320,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),(R Z5840 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,Z6838,Z2276,Z2276⟩,⟨(R u57 Z3118 57),Z7520,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z712 80),Z4716,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1554 27),Z6038,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2523 121),Z6950,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3273,Z7756,Z3273,Z3273⟩⟩,⟨⟨(R u27 Z941 27),Z5352,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1821,Z6380,Z1821,Z1821⟩,⟨(R u37 Z2712 37),Z7086,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z5405,Z1018,Z1018⟩,⟨(R u37 Z1883 37),Z6529,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2777,Z7135,Z2777,Z2777⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3839,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z5671,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨Z2122,Z6739,Z2122,Z2122⟩,⟨(R u121 Z2941 121),Z7291,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4472,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1469 u21 21),Z5865,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2333,Z6875,Z2333,Z2333⟩,⟨Z3187,(R Z7557 u116 116),Z3187,Z3187⟩⟩,⟨⟨Z776,Z5101,Z776,Z776⟩,⟨(R (R Z1630 u16 16) u24 24),Z6096,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R Z2589 u116 116),Z6999,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3308,(R Z7791 u116 116),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5438,Z1114,Z1114⟩,⟨(R u37 Z1911 37),(R Z6586 u116 116),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2806,Z7166,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z5749,Z1329,Z1329⟩,⟨Z2161,Z6762,Z2161,Z2161⟩,⟨(R u121 Z2975 121),Z7352,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z660,Z4569,Z660,Z660⟩,⟨Z1508,Z5985,Z1508,Z1508⟩,⟨(R Z2376 u112 112),Z6896,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3207,Z7696,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z866 65),(R Z5174 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6194,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2649,Z7030,Z2649,Z2649⟩,⟨Z3352,(R Z7845 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1136 88),(R Z5488 u112 112),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1969 37),Z6688,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2856,Z7205,Z2856,Z2856⟩⟩,⟨⟨Z497,Z4184,Z497,Z497⟩,⟨(R u27 Z1374 27),Z5781,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2253 108),Z6801,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3052,(R Z7392 u116 116),Z3052,Z3052⟩⟩,⟨⟨Z691,(R Z4668 u112 112),Z691,Z691⟩,⟨Z1536,Z6018,Z1536,Z1536⟩,⟨(R Z2429 u112 112),Z6918,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3260,(R Z7728 u116 116),Z3260,Z3260⟩⟩,⟨⟨Z922,Z5276,Z922,Z922⟩,⟨Z1763,Z6260,Z1763,Z1763⟩,⟨Z2666,Z7052,Z2666,Z2666⟩,Z3415⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3795,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u85 Z1186 85),Z5550,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 Z2043 104),Z6715,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7255,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u91 Z544 91),Z4356,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),(R Z5845 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2285 37),(R Z6844 u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3138 121),Z7526,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z722,Z4732,Z722,Z722⟩,⟨(R u27 Z1565 27),Z6060,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,Z6956,Z2541,Z2541⟩,⟨Z3277,Z7760,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z967 91),Z5367,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1845 104),Z6392,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7092,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33458 ok33458)
