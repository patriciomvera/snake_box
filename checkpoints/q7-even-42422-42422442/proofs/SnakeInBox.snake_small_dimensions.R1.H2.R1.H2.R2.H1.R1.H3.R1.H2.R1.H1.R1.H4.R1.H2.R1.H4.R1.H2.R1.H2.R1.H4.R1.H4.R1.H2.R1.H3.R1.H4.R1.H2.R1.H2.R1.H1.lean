import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s40876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905641205973) (lf 122608297689100) (lf 57349)) (node (lf 1351717) (lf 3195235) (lf 9002839868166017318962) (lf 1351717)) (node (lf 17114341567) (lf 7379454313390888255504) (lf 17114341567) (lf 17114341567)) (node (lf 14564368537) (lf 136350717116456) (lf 14564368537) (lf 14564368537))) (node (node (lf 84122371432583) (lf 17249034429) (lf 1071931485487235080) (lf 84122371432583)) (node (lf 1044936279962452104) (lf 1008895936393117712) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6912860231) (lf 8265069165716397735952) (lf 6912860231) (lf 6912860231)) (node (lf 1925315) (lf 8265069181109560524844) (lf 1925315) (lf 1925315))) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 1062952873400696844) (lf 7600770206283894702214)) (node (lf 62126769446929) (lf 918841537910636588) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323589) (lf 9371765728147973521432) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899561) (lf 136355548954736) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3825410069) (lf 3408183) (lf 6936741474914936373286) (lf 3825410069)) (node (lf 864792845495894168) (lf 1080971125838446656) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 132506252353681) (lf 102265185058846) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735759) (lf 9150503900445091135552) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 1335431) (lf 17114783927) (lf 129756532932656) (lf 1335431)) (node (lf 10847144912192706764834) (lf 3162479) (lf 9445669815625443835960) (lf 10847144912192706764834)) (node (lf 35738356228145) (lf 9150359758868735950864) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827019) (lf 7600959370658021179432) (lf 1827019) (lf 1827019))) (node (node (lf 7379382255801213173892) (lf 115457138711704186634747998) (lf 8707718961494147710984) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 819744752580083736) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259970569) (lf 7379409281792660979736) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 113261912113206) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398541) (lf 3244301) (lf 8560136005003482988558) (lf 44533509398541)) (node (lf 1089971177395601554) (lf 12885450816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858300559) (lf 9150449835259330035736) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255266859) (lf 7822347328837284118582) (lf 8255266859) (lf 8255266859))) (node (node (lf 1269787) (lf 3408193) (lf 828755793683021866) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1117004870861127756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 102762974726248130400632852) (lf 9371765731446508404766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 7600977402648716738632) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4630683653) (lf 136905775554793) (lf 846751500762972168) (lf 4630683653)) (node (lf 31339370061863) (lf 3424633) (lf 8781695117560772362300) (lf 31339370061863)) (node (lf 106115624304824) (lf 7600878292670588829712) (lf 106115624304824) (lf 106115624304824)) (node (lf 778271) (lf 105564659515436) (lf 778271) (lf 778271))) (node (node (lf 42332338626565) (lf 70927023743073) (lf 90163174998028) (lf 42332338626565)) (node (lf 59927477723149) (lf 878296495940796446) (lf 59927477723149) (lf 59927477723149)) (node (lf 128106595131529) (lf 9150341748868272947224) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 112163071557696) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 3473695) (lf 9445480653445977653284) (lf 12013723795)) (node (lf 105015777091735) (lf 16107724912) (lf 105015777091735) (lf 105015777091735)) (node (lf 44535523123217) (lf 8265096191712208519192) (lf 44535523123217) (lf 44535523123217)) (node (lf 13429734148749317144652) (lf 9150449853951027707962) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12617728148) (lf 3391821) (lf 8707718980185845383210) (lf 12617728148)) (node (lf 1423172670715281452) (lf 1144050655733727352) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 581655) (lf 9150449838557864919070) (lf 581655) (lf 581655)) (node (lf 111225898279995991730552880) (lf 9150593979034708475980) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 10134560903) (lf 9445854497302006923448) (lf 9445471630853560107016) (lf 10134560903)) (node (lf 89464347826477860678565896) (lf 878285499884830736) (lf 8707800059272789360708) (lf 89464347826477860678565896)) (node (lf 97926681115943859833552900) (lf 8265006115321614434320) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 7600896322462261133356) (lf 876647) (lf 876647))) (node (node (lf 87420906365067) (lf 17249018097) (lf 103358119936012) (lf 87420906365067)) (node (lf 16040386703) (lf 1144021518340046878) (lf 16040386703) (lf 16040386703)) (node (lf 15772278987) (lf 109961363914776) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642281) (lf 123158993305676) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3691192343) (lf 3457321) (lf 6936777502612443775012) (lf 3691192343)) (node (lf 35737953443865) (lf 864793393975787578) (lf 35737953443865) (lf 35737953443865)) (node (lf 114912858316945) (lf 8264898036627138740254) (lf 114912858316945) (lf 114912858316945)) (node (lf 15906480301) (lf 8855392020763685584954) (lf 15906480301) (lf 15906480301))) (node (node (lf 4362330129) (lf 3473751) (lf 1071960072789655600) (lf 4362330129)) (node (lf 69823350956091) (lf 6198817656675055681552) (lf 69823350956091) (lf 69823350956091)) (node (lf 2023575) (lf 8855446048566051340318) (lf 2023575) (lf 2023575)) (node (lf 1990771) (lf 9150666047623862812768) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 155655) (lf 8523817079) (lf 1153044109683851278) (lf 155655)) (node (lf 88255274378863047984037892) (lf 3178857) (lf 7010609525898806263864) (lf 88255274378863047984037892)) (node (lf 140200551866551) (lf 8264898028930557345808) (lf 140200551866551) (lf 140200551866551)) (node (lf 16711885001) (lf 7084387486198430908456) (lf 16711885001) (lf 16711885001))) (node (node (lf 110511187370119) (lf 17248985325) (lf 7010591485112017682440) (lf 110511187370119)) (node (lf 10994736881380184383522) (lf 1116982327450206224) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15503794375) (lf 8855446040869469945872) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 9150539918246993887276) (lf 1597603) (lf 1597603))) (node (node (lf 26939175854093) (lf 3318163) (lf 1062953972912341004) (lf 26939175854093)) (node (lf 11216124835161333661712) (lf 1080958479508570156) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 129756131049668) (lf 7600896311467144855576) (lf 129756131049668) (lf 129756131049668)) (node (lf 132506789159081) (lf 7600896327959819272246) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 101715094462613) (lf 3178809) (lf 1153012772662280230) (lf 101715094462613)) (node (lf 9150449853405433495704) (lf 927851487487967304) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 8855446076609906966672) (lf 113260301500446) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718443) (lf 9150512907644345892928) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1597579) (lf 70926621139049) (lf 1153024867290472508) (lf 1597579)) (node (lf 11342766215) (lf 3375473) (lf 7674701321951836094524) (lf 11342766215)) (node (lf 35738222010417) (lf 105562780467216) (lf 35738222010417) (lf 35738222010417)) (node (lf 2056403) (lf 8265060171711282511912) (lf 2056403) (lf 2056403))) (node (node (lf 7379454317793767399556) (lf 115457101795695841518534718) (lf 9445615746041636225032) (lf 7379454317793767399556)) (node (lf 33538124898317) (lf 878307490654584856) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485877768) (lf 8264852997332330070040) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 136351656640566) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059465) (lf 3162383) (lf 8781587005880947834894) (lf 114908697059465)) (node (lf 34638441930803) (lf 13422362691) (lf 34638441930803) (lf 34638441930803)) (node (lf 8781650092566125297862) (lf 7822320290746845429784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846266603) (lf 9371900852629469298742) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269899) (lf 3547567) (lf 1062942977795948586) (lf 1269899)) (node (lf 103916399648939) (lf 1008922877850550356) (lf 103916399648939) (lf 103916399648939)) (node (lf 134704470204565) (lf 7600896314765679738910) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 9150512912042392404040) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 13221568645) (lf 141303956283625) (lf 639585917098639368) (lf 13221568645)) (node (lf 57728185999399) (lf 3539321) (lf 9445795918614033694780) (lf 57728185999399)) (node (lf 140750441906360) (lf 9371765723749927010320) (lf 140750441906360) (lf 140750441906360)) (node (lf 1826975) (lf 123156845821996) (lf 1826975) (lf 1826975))) (node (node (lf 9887797105876965343236) (lf 70926621089857) (lf 1044925280483049484) (lf 9887797105876965343236)) (node (lf 130304812884133) (lf 864780749256523806) (lf 130304812884133) (lf 130304812884133)) (node (lf 7969930299079227113608) (lf 6862963498122637312024) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 131954281152576) (lf 15638257831) (lf 15638257831))) (node (node (lf 46730922074117) (lf 3293473) (lf 7010528450110397169700) (lf 46730922074117)) (node (lf 7010591510958326464662) (lf 17046986878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53331750395977) (lf 8855446045267516456984) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148748914294828) (lf 8265042167208377647162) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 4228112399) (lf 3359055) (lf 846777889042399280) (lf 4228112399)) (node (lf 106115557187757) (lf 6346364587667236257808) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827033) (lf 9150485867354883948574) (lf 1827033) (lf 1827033)) (node (lf 132507192107217) (lf 9372062994310682837068) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 11208351879) (lf 8523833403) (lf 7674593206973476683784) (lf 11208351879)) (node (lf 101716168335497) (lf 774698303698001936) (lf 9445777915210640457808) (lf 101716168335497)) (node (lf 125908377215173) (lf 7527172381168909221904) (lf 125908377215173) (lf 125908377215173)) (node (lf 876611) (lf 7527172396562072010796) (lf 876611) (lf 876611))) (node (node (lf 9731956871) (lf 17248952513) (lf 129749620228108) (lf 9731956871)) (node (lf 130853293572238) (lf 1008913530189774888) (lf 130853293572238) (lf 130853293572238)) (node (lf 1679437) (lf 123155503644696) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820840) (lf 116562057658446) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10268893331) (lf 3260715) (lf 8707691955289546227748) (lf 10268893331)) (node (lf 11511056563710617518104) (lf 954870335869190202) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 132506252353743) (lf 94568603549726) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574823) (lf 9371954898024021098554) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6509764625) (lf 3391835) (lf 1044939574134423600) (lf 6509764625)) (node (lf 34638576148511) (lf 6862900443329807499280) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973385289) (lf 9372026940224896368670) (lf 5973385289) (lf 5973385289)) (node (lf 16577880243) (lf 1004407179635572744) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523800631) (lf 1004406082002976804) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 3342697) (lf 8707709980683172020280) (lf 774711505958748292)) (node (lf 12819292319) (lf 94567664025616) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 7379562412976084877352) (lf 778333) (lf 778333))) (node (node (lf 110510650499205) (lf 140754267570412) (lf 8707691939896383438856) (lf 110510650499205)) (node (lf 15772000427) (lf 878288798956634136) (lf 15772000427) (lf 15772000427)) (node (lf 8486430125394151096454) (lf 9372026932528314974224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 9371954890327439704108) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898505) (lf 3547567) (lf 1153051255569743884) (lf 44531361898505)) (node (lf 63225878470707) (lf 1144008874291871788) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028331806735) (lf 9150422813661565763608) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855486620552901755048) (lf 7600923349557583544374) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 119309428007061) (lf 3178813) (lf 9445561719338782097446) (lf 119309428007061)) (node (lf 34638710399019) (lf 1117002671837872200) (lf 34638710399019) (lf 34638710399019)) (node (lf 1745107) (lf 136350046027806) (lf 1745107) (lf 1745107)) (node (lf 17114718415) (lf 9150539929242110165056) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1089541) (lf 66528306077753) (lf 1044951124778221630) (lf 1089541)) (node (lf 12282290311) (lf 3482023) (lf 9445588753031174275132) (lf 12282290311)) (node (lf 8657575997) (lf 116557896908816) (lf 8657575997) (lf 8657575997)) (node (lf 2056347) (lf 8855446054063609479208) (lf 2056347) (lf 2056347))) (node (node (lf 2885804043) (lf 9445881521099733975230) (lf 9002947931467330224136) (lf 2885804043)) (node (lf 26941055082509) (lf 954870333587488792) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 92369177608216) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 112162668904506) (lf 16443547845) (lf 16443547845))) (node (node (lf 13959831694) (lf 3277077) (lf 9445777878926756741134) (lf 13959831694)) (node (lf 30239992635415) (lf 13826023502) (lf 30239992635415) (lf 30239992635415)) (node (lf 8781650092016033906830) (lf 9371846792941266337816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 9372026953419035902006) (lf 16040943819) (lf 16040943819))) (node (node (lf 12550660251) (lf 3342661) (lf 8707691958588081111082) (lf 12550660251)) (node (lf 138001528610987) (lf 1080987066810892384) (lf 138001528610987) (lf 138001528610987)) (node (lf 9002984002601856041108) (lf 9150422816960100646942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926084186161) (lf 9371900862525073948744) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 882795696851320965) (lf 136905641107641) (lf 7674512142180183867400) (lf 882795696851320965)) (node (lf 57727649128485) (lf 3359103) (lf 8560172060188781084734) (lf 57727649128485)) (node (lf 1614019) (lf 7822257235954015617040) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909264) (lf 6863008545114027376684) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9887797121270329483268) (lf 17249067249) (lf 846767993437601804) (lf 9887797121270329483268)) (node (lf 12819194023) (lf 918841536971112478) (lf 12819194023) (lf 12819194023)) (node (lf 8560262142083443753096) (lf 7822194189957278826520) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 113263120072776) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295408787) (lf 3260709) (lf 828752495148138532) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 864791194952532022) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53331750395921) (lf 9372026936926361485336) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177957) (lf 8265060181606887161914) (lf 16175177957) (lf 16175177957))) (node (node (lf 999886538786652302) (lf 3490127) (lf 1062950674377408560) (lf 999886538786652302)) (node (lf 1548475) (lf 7084234350616960499728) (lf 1548475) (lf 1548475)) (node (lf 1728711) (lf 9150503881753393463326) (lf 1728711) (lf 1728711)) (node (lf 132507057856721) (lf 9150593980134220103758) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 7305658333200028598407) (lf 2056379) (lf 6936741458422261956616) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 9663963152) (lf 128105521160357) (lf 128105521160357)) (node (lf 7822338331541218279556) (lf 8855337954478412857360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 9150485875051465343020) (lf 1990885) (lf 1990885))) (node (node (lf 13892722831) (lf 141303956119745) (lf 846777889042399244) (lf 13892722831)) (node (lf 26941055115281) (lf 11543273516) (lf 26941055115281) (lf 26941055115281)) (node (lf 59928551661581) (lf 6863008534118911098904) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 139651802185806) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10671546515) (lf 3211569) (lf 7674692301558441803812) (lf 10671546515)) (node (lf 136902151184567) (lf 1116999922454822970) (lf 136902151184567) (lf 136902151184567)) (node (lf 132505178579145) (lf 7527046288075924013086) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503521126143666995278) (lf 8265042170506912530496) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 303139) (lf 3375457) (lf 1153029265336860720) (lf 303139)) (node (lf 11732696719620923932726) (lf 7600770206279531741200) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 8120967257) (lf 102265856147496) (lf 8120967257) (lf 8120967257)) (node (lf 66528306159701) (lf 1004417075240370184) (lf 66528306159701) (lf 66528306159701))))) (node (node (node (node (lf 1335429) (lf 16712130743) (lf 116011093688368) (lf 1335429)) (node (lf 1026915284114751620) (lf 3195245) (lf 8707718987882426777656) (lf 1026915284114751620)) (node (lf 9371810785588751548574) (lf 7527046280379342618640) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 680011) (lf 8855301938875533361192) (lf 680011) (lf 680011))) (node (node (lf 110511187435657) (lf 140753864851644) (lf 8560136001704948105224) (lf 110511187435657)) (node (lf 1417261) (lf 774702703288090648) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 86871619387416) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 102266795671606) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175837705) (lf 3293449) (lf 936826793187737614) (lf 26939175837705)) (node (lf 11289920815357025861650) (lf 12483584058) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 100948774286038799349235726) (lf 7600923333064909127704) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925227) (lf 9371846809433940754486) (lf 1925227) (lf 1925227))) (node (node (lf 972878684850667668) (lf 3309885) (lf 8560136018197622521894) (lf 972878684850667668)) (node (lf 34638576115755) (lf 954875284275494988) (lf 34638576115755) (lf 34638576115755)) (node (lf 1744981) (lf 7527091324072197799966) (lf 1744981) (lf 1744981)) (node (lf 70926084202605) (lf 9371954901322555981888) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 1409392645) (lf 113643749955258445950812216) (lf 1153049056546455635) (lf 1409392645)) (node (lf 26940786663461) (lf 3309941) (lf 9445615774628938547260) (lf 26940786663461)) (node (lf 96718788228421268288241712) (lf 139647641436176) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6241820749) (lf 9372026945722454507560) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476885643) (lf 2105473) (lf 78068546912268) (lf 11476885643)) (node (lf 59926672416781) (lf 1116999920173121560) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013061) (lf 7600815246673852039192) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944167) (lf 131953878499386) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422724115) (lf 3490073) (lf 747687701318516772) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 15033172035) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843434573) (lf 9371864807339775852568) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 7600923351756606799930) (lf 1941613) (lf 1941613))) (node (node (lf 12617728148) (lf 3424585) (lf 8560136020396645777450) (lf 12617728148)) (node (lf 9224227824150619963546) (lf 1144037463741677664) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 974937) (lf 7600923336363444011038) (lf 974937) (lf 974937)) (node (lf 62129454063665) (lf 9372062992111659581512) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2617368583) (lf 9445854497302812360920) (lf 6789140484234552836104) (lf 2617368583)) (node (lf 31339370061833) (lf 3473791) (lf 9003056047545201262654) (lf 31339370061833)) (node (lf 46734412161093) (lf 9371783738148436525072) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564909264) (lf 8264961094718503436332) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 43432789811215) (lf 141304358969537) (lf 855777391849848844) (lf 43432789811215)) (node (lf 16040583339) (lf 1080971123556745246) (lf 16040583339) (lf 16040583339)) (node (lf 5167996939) (lf 9371720692151699734552) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642343) (lf 136352864600136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14295408773) (lf 3211559) (lf 1044925280483147812) (lf 14295408773)) (node (lf 35737953558553) (lf 1008906383028650038) (lf 35737953558553) (lf 35737953558553)) (node (lf 62127843385361) (lf 7084306415907579953182) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057627309) (lf 7822347331036307374138) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 8191210140077751713934) (lf 3539285) (lf 882808885621522480) (lf 8191210140077751713934)) (node (lf 1548461) (lf 8264825971336519286800) (lf 1548461) (lf 1548461)) (node (lf 2023647) (lf 8265096195010743402526) (lf 2023647) (lf 2023647)) (node (lf 1085498367919587536) (lf 9150593983432754987092) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 40134926016521) (lf 16846315707) (lf 855758700152225800) (lf 40134926016521)) (node (lf 1044936279962468516) (lf 878304191582781456) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1630279) (lf 8855355968876922372112) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 8265060173910305767468) (lf 1990887) (lf 1990887))) (node (node (lf 10671480967) (lf 3187075) (lf 855787287454646284) (lf 10671480967)) (node (lf 62125695672337) (lf 837764092583575587) (lf 62125695672337) (lf 62125695672337)) (node (lf 100344827939109294114897932) (lf 7822239225953552613400) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915945) (lf 139652204838996) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12282159239) (lf 3162419) (lf 9445579732637779984420) (lf 12282159239)) (node (lf 106115288604825) (lf 954868685058244672) (lf 106115288604825) (lf 106115288604825)) (node (lf 132505178579089) (lf 8855211861385427648542) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735787) (lf 7600977398250670227520) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1351843) (lf 3490145) (lf 1153049056546455600) (lf 1351843)) (node (lf 12953575607) (lf 9371657637358869921808) (lf 12953575607) (lf 12953575607)) (node (lf 8120901657) (lf 113260972589096) (lf 8120901657) (lf 8120901657)) (node (lf 16712114419) (lf 14965669900) (lf 16712114419) (lf 16712114419)))))) (node (node (node (node (node (lf 90117) (lf 16443547861) (lf 127557509644300) (lf 90117)) (node (lf 55528088969221) (lf 3228003) (lf 8560136024794692288562) (lf 55528088969221)) (node (lf 140200686117023) (lf 7527028265980833103888) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101272265) (lf 139649252048936) (lf 15101272265) (lf 15101272265))) (node (node (lf 92918464454791) (lf 16846332141) (lf 1152996279987863560) (lf 92918464454791)) (node (lf 1400875) (lf 1008913528579162128) (lf 1400875) (lf 1400875)) (node (lf 5302181895) (lf 8855391997673941401616) (lf 5302181895) (lf 5302181895)) (node (lf 1925283) (lf 8855364991469339918380) (lf 1925283) (lf 1925283))) (node (node (lf 1187857) (lf 3260675) (lf 1071960072789655564) (lf 1187857)) (node (lf 11215908654132547092496) (lf 927836092177694764) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1062963875027697860) (lf 7084387477402337886232) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 128108474212521) (lf 139654083887216) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 31337759285257) (lf 3424567) (lf 828753594659766310) (lf 31337759285257)) (node (lf 1116998273120780456) (lf 1116999922857476160) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8855446076609906966728) (lf 105563719991326) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114734831) (lf 9371864829330008408128) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1597575) (lf 16577781943) (lf 936849883133509688) (lf 1597575)) (node (lf 10847144904496058220550) (lf 3211631) (lf 9445777902016500924472) (lf 10847144904496058220550)) (node (lf 4362592313) (lf 9371720687753653223440) (lf 4362592313) (lf 4362592313)) (node (lf 2056415) (lf 7822320299542938452008) (lf 2056415) (lf 2056415))) (node (node (lf 7379454313395251101828) (lf 115457138711704186634616894) (lf 7674728314962298044424) (lf 7379454313395251101828)) (node (lf 33538124898341) (lf 878301993096364056) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 7526983234382605828120) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 116560447045686) (lf 15906709733) (lf 15906709733))) (node (node (lf 3288473609) (lf 3260685) (lf 9445579720543152078862) (lf 3288473609)) (node (lf 1089973376418857106) (lf 13087801408) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405666967695) (lf 9371810764144247308312) (lf 131405666967695) (lf 131405666967695)) (node (lf 7181262891) (lf 9150512902146787754038) (lf 7181262891) (lf 7181262891))) (node (node (lf 3959676955) (lf 3440961) (lf 846770192460939306) (lf 3959676955)) (node (lf 94905178124557991190806554) (lf 1144026468625399884) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 102762974708232082422267924) (lf 7084387480700872769566) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913457) (lf 8855355999663247949896) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 4630814725) (lf 136905775554745) (lf 855758700151930888) (lf 4630814725)) (node (lf 26940786663433) (lf 3449251) (lf 9003056046445689634876) (lf 26940786663433)) (node (lf 1153027620231151800) (lf 7822239221555506102288) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843423) (lf 109962706092076) (lf 1843423) (lf 1843423))) (node (node (lf 42334217707533) (lf 70927023743041) (lf 828752495148040204) (lf 42334217707533)) (node (lf 103915460059301) (lf 10940039198) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668971721) (lf 9371702677753190219800) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 113262583201856) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013756563) (lf 3490079) (lf 765702099828031524) (lf 12013756563)) (node (lf 135802505339063) (lf 16644333688) (lf 135802505339063) (lf 135802505339063)) (node (lf 62128917192783) (lf 8855392002071987912728) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148749317144620) (lf 9371810782835944980538) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1540244) (lf 3457357) (lf 9445588743135569625130) (lf 1540244)) (node (lf 1423172670715281452) (lf 1144050657881211000) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 974871) (lf 9371810767442782191646) (lf 974871) (lf 974871)) (node (lf 111225898279994892218925104) (lf 9371954907919625748556) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 11208302727) (lf 9445854496202495295672) (lf 747672308155727880) (lf 11208302727)) (node (lf 101716168335525) (lf 734173610343907344) (lf 9445669822222513602628) (lf 101716168335525)) (node (lf 117111747322053) (lf 8855301925681393827856) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 8264979109117012951084) (lf 942183) (lf 942183))) (node (node (lf 9731956875) (lf 17249018081) (lf 104457765781516) (lf 9731956875)) (node (lf 16040583311) (lf 900827139132686376) (lf 16040583311) (lf 16040583311)) (node (lf 13893197963) (lf 112160387203096) (lf 13893197963) (lf 13893197963)) (node (lf 62129453998121) (lf 131955086458956) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080563219) (lf 3162411) (lf 6936804524210208047140) (lf 2080563219)) (node (lf 66524816023593) (lf 878307492936286266) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709085573321) (lf 8855193846986918133790) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855504637150434525356) (lf 9150539925943575281722) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6509813777) (lf 3490135) (lf 1098981670956531760) (lf 6509813777)) (node (lf 35738356211743) (lf 6346391609265000529936) (lf 35738356211743) (lf 35738356211743)) (node (lf 9076798002143725928598) (lf 9150593953745941037086) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7852679219) (lf 9372026976508780085344) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 548871) (lf 8121147447) (lf 116009482977316) (lf 548871)) (node (lf 10773348921001831055364) (lf 3211625) (lf 7231970454783723536440) (lf 10773348921001831055364)) (node (lf 12819325087) (lf 8855193839290336739344) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 7379535391378320605224) (lf 14564270233) (lf 14564270233))) (node (node (lf 110512261111943) (lf 17248985277) (lf 7231952413996934955016) (lf 110512261111943)) (node (lf 10994736873683535806474) (lf 1116999919636250640) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13490512007) (lf 9150593946049359642640) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 9371900847131911159852) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898509) (lf 3350935) (lf 1153025966801928204) (lf 44531361898509)) (node (lf 11216124835161333628944) (lf 1080971124496269356) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 129756332400836) (lf 7822257240352062128152) (lf 129756332400836) (lf 129756332400836)) (node (lf 136904835670185) (lf 8264979114614571089974) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 101715094462601) (lf 3359035) (lf 6936804525309719674918) (lf 101715094462601)) (node (lf 1116998273120665752) (lf 954873085252239432) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 8855446076609906933904) (lf 116558836432926) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203773452495) (lf 9371873836529263165504) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1335443) (lf 66528440295481) (lf 1153037515701092412) (lf 1335443)) (node (lf 15503532199) (lf 3408241) (lf 8560145037491505184828) (lf 15503532199)) (node (lf 4362575929) (lf 109960827043856) (lf 4362575929) (lf 4362575929)) (node (lf 1728667) (lf 8855355982071061905448) (lf 1728667) (lf 1728667))) (node (node (lf 1138699) (lf 141304358953199) (lf 8560226073697495678984) (lf 1138699)) (node (lf 59927477723179) (lf 900827138058944536) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485861384) (lf 8855148807692109463576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 139650191573046) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731948680) (lf 3293455) (lf 9445669792535699652622) (lf 9731948680)) (node (lf 31339772796967) (lf 13423370312) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191291231262545068174) (lf 8265042148516679974936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726091) (lf 9150593966940080570422) (lf 15906726091) (lf 15906726091))) (node (node (lf 1532059) (lf 3178821) (lf 1071950177184907306) (lf 1532059)) (node (lf 103916399583387) (lf 1080980471888609364) (lf 103916399583387) (lf 103916399583387)) (node (lf 1098997070630109380) (lf 7822257243650597011486) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 70926084186217) (lf 8265096218100487585864) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 11074183301) (lf 141303956283577) (lf 6936615357632695353352) (lf 11074183301)) (node (lf 57727112241161) (lf 3187075) (lf 9003083068043453907004) (lf 57727112241161)) (node (lf 1597507) (lf 7084387473004291375120) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 131952938975276) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 70926620958785) (lf 1062939679260966924) (lf 81000834017446539126980612)) (node (lf 103365704237220) (lf 878307491057238046) (lf 103365704237220) (lf 103365704237220)) (node (lf 8560226109437932765320) (lf 7379472332187444281368) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 136352327729216) (lf 16577847527) (lf 16577847527))) (node (node (lf 1243006692703223812) (lf 3178789) (lf 7674611236765148987428) (lf 1243006692703223812)) (node (lf 9076653869361651925158) (lf 17046683715) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62127843418185) (lf 9150593950447406153752) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177963) (lf 8855337977568157040698) (lf 16175177963) (lf 16175177963))) (node (node (lf 86441664369572064459407374) (lf 3408207) (lf 855785088431358000) (lf 86441664369572064459407374)) (node (lf 12953559227) (lf 83572547584016) (lf 12953559227) (lf 12953559227)) (node (lf 1777863) (lf 9371846796239801221150) (lf 1777863) (lf 1777863)) (node (lf 132507192074449) (lf 9150539936938691559502) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13355835527) (lf 2089211) (lf 8560036922513145774088) (lf 13355835527)) (node (lf 128105521160359) (lf 774708755769425936) (lf 9445804936808404729936) (lf 128105521160359)) (node (lf 117111478853765) (lf 7600959357463881646096) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 7600959372857044434988) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431687) (lf 17248821441) (lf 134148203610124) (lf 113809185431687)) (node (lf 130854635782286) (lf 1080971124227833896) (lf 130854635782286) (lf 130854635782286)) (node (lf 42336231399437) (lf 131951596797976) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 123159127523406) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671562903) (lf 3309867) (lf 9445561718239270469668) (lf 10671562903)) (node (lf 11511308769138242404392) (lf 1008908582051905594) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 123709085573265) (lf 6715389548831227346974) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826572574799) (lf 9372026955618059157562) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6510092313) (lf 3490139) (lf 1062953972912341040) (lf 6510092313)) (node (lf 69823216705591) (lf 7084261372214724771856) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901717) (lf 9372062969021915398174) (lf 8120901717) (lf 8120901717)) (node (lf 16846315699) (lf 936823494854443016) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1106053) (lf 16712130803) (lf 1062965521542905892) (lf 1106053)) (node (lf 1026915284316102818) (lf 3391851) (lf 8781496956978144444472) (lf 1026915284316102818)) (node (lf 17114325175) (lf 6715389541134645952528) (lf 17114325175) (lf 17114325175)) (node (lf 761939) (lf 7527136365566029725736) (lf 761939) (lf 761939))) (node (node (lf 110511187370117) (lf 140754267570364) (lf 9445561702846107680776) (lf 110511187370117)) (node (lf 12550758539) (lf 878294296514854936) (lf 12550758539) (lf 12550758539)) (node (lf 1646665) (lf 9372062961325334003728) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 9150666019036560490540) (lf 7047258181) (lf 7047258181))) (node (node (lf 3288473615) (lf 3178761) (lf 6936714440123032567822) (lf 3288473615)) (node (lf 11289668611578869858322) (lf 1144021519279570988) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 43435743043599) (lf 9371783742546483036184) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150634525732254580904) (lf 9371810780636921724982) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 119309428007049) (lf 3195197) (lf 7010609516003201613862) (lf 119309428007049)) (node (lf 33539064487979) (lf 1144024269602144328) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728707) (lf 139648580960286) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 9371900858127027437632) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 872488965) (lf 70926621024313) (lf 1044957721847988286) (lf 872488965)) (node (lf 15503646887) (lf 3506545) (lf 7674728343549600366652) (lf 15503646887)) (node (lf 4362543153) (lf 123154966773776) (lf 4362543153) (lf 4362543153)) (node (lf 1126021966727823514) (lf 9150593959243499175976) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 10403045515) (lf 9445881521099197104318) (lf 9445669789237164769288) (lf 10403045515)) (node (lf 59926672416805) (lf 1008895936929988632) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 6862945483724127797272) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 113262180548666) (lf 16443547813) (lf 16443547813))) (node (node (lf 114358941237384) (lf 3293461) (lf 8707691946493453205524) (lf 114358941237384)) (node (lf 65424633258023) (lf 14228414548) (lf 65424633258023) (lf 65424633258023)) (node (lf 1712209) (lf 8265060162915189489688) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 9372062982216054931510) (lf 16040943787) (lf 16040943787))) (node (node (lf 12550627475) (lf 3211591) (lf 9445561721537805353002) (lf 12550627475)) (node (lf 102816351084699) (lf 1080987068958376032) (lf 102816351084699) (lf 102816351084699)) (node (lf 1098995421161226388) (lf 9371783745845017919518) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129722499121) (lf 8855446071655795523656) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1105927) (lf 141303956185305) (lf 8707529810309797806088) (lf 1105927)) (node (lf 31338833158153) (lf 3383707) (lf 8707746012778725933118) (lf 31338833158153)) (node (lf 1630403) (lf 8264979093723850162192) (lf 1630403) (lf 1630403)) (node (lf 123709958062288) (lf 7379517379178834346028) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1171471) (lf 17249067233) (lf 93461709930508) (lf 1171471)) (node (lf 11476983951) (lf 954870333990141982) (lf 11476983951) (lf 11476983951)) (node (lf 1663051) (lf 8264916047727113371672) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 116561655005256) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268876933) (lf 3309861) (lf 846766893926055972) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 900827140072210486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62127843418129) (lf 9372062965723380514840) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823949) (lf 8855355991966666555450) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 999903581552459926) (lf 3375445) (lf 1098979471933243440) (lf 999903581552459926)) (node (lf 12953559213) (lf 7379382255796850196496) (lf 12953559213) (lf 12953559213)) (node (lf 2023635) (lf 9371864810638310735902) (lf 2023635) (lf 2023635)) (node (lf 141303419314385) (lf 9372026966613175435342) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1122313) (lf 17114816755) (lf 7674611221371986198536) (lf 1122313)) (node (lf 128104447385737) (lf 10939924496) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 9150485859658302554128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 9371846803936382615596) (lf 1876163) (lf 1876163))) (node (node (lf 10671480971) (lf 141303419248833) (lf 855785088431357964) (lf 10671480971)) (node (lf 62125695672361) (lf 13087637548) (lf 62125695672361) (lf 62125695672361)) (node (lf 100344827939109294114947140) (lf 7379517368183718068248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 123159530176596) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12282159251) (lf 3244337) (lf 8560136017098110894116) (lf 12282159251)) (node (lf 101717107875993) (lf 1144021520219095098) (lf 101717107875993) (lf 101717107875993)) (node (lf 114912724066449) (lf 7600833264370896437278) (lf 114912724066449) (lf 114912724066449)) (node (lf 13503584177088541573198) (lf 8855337980866691924032) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 319523) (lf 3408225) (lf 1044949469739221040) (lf 319523)) (node (lf 12953575611) (lf 8264852992934283558928) (lf 12953575611) (lf 12953575611)) (node (lf 6510288921) (lf 105564391079976) (lf 6510288921) (lf 6510288921)) (node (lf 66528306045013) (lf 1062965519663857672) (lf 66528306045013) (lf 66528306045013))))) (node (node (node (node (lf 1597573) (lf 17114783987) (lf 122608163455024) (lf 1597573)) (node (lf 1368103) (lf 3244397) (lf 9445615772429915291704) (lf 1368103)) (node (lf 1581121) (lf 7600833256674315042832) (lf 1581121) (lf 1581121)) (node (lf 1007699) (lf 9150449844055423057960) (lf 1007699) (lf 1007699))) (node (node (lf 110512261177481) (lf 2089087) (lf 8781496930589865377800) (lf 110512261177481)) (node (lf 26941055131685) (lf 878296495538143256) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 6715326495137909162008) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 105565330604086) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361882121) (lf 3326217) (lf 1044913185855242254) (lf 44531361882121)) (node (lf 133603213598867) (lf 13087752250) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929465358) (lf 7822284261949826400280) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976939) (lf 8265060179407863906358) (lf 7449976939) (lf 7449976939))) (node (node (lf 7969822186296669536392) (lf 3211583) (lf 8781496947082539794470) (lf 7969822186296669536392)) (node (lf 34638576050203) (lf 1008918477656555596) (lf 34638576050203) (lf 34638576050203)) (node (lf 64327135043605) (lf 7822239229252087496734) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 9150666030031676768320) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2483134469) (lf 113643491687329514818043960) (lf 639585914816921608) (lf 2483134469)) (node (lf 31338833174565) (lf 3252619) (lf 8560226102284798001212) (lf 31338833174565)) (node (lf 106115691421881) (lf 6863008529720864587792) (lf 106115691421881) (lf 106115691421881)) (node (lf 794719) (lf 9372062974519473537064) (lf 794719) (lf 794719))) (node (node (lf 13624500363) (lf 70927023808625) (lf 846754799297871884) (lf 13624500363)) (node (lf 33538124849165) (lf 1144021517937393688) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035269) (lf 7822176175558769311768) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 136351925076026) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 3522841) (lf 6789149506826970382372) (lf 10134659219)) (node (lf 105015777091763) (lf 15033983072) (lf 105015777091763) (lf 105015777091763)) (node (lf 44535523155985) (lf 8265069170114444247064) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722712141) (lf 7822284280641524072506) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1261716) (lf 3457353) (lf 8707709972986590625834) (lf 1261716)) (node (lf 9224218816401005428890) (lf 1117024662070427760) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 680007) (lf 7822284265248361283614) (lf 680007) (lf 680007)) (node (lf 70926083956785) (lf 8855365009061525962828) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 4764852231) (lf 9445854497302812360888) (lf 6936714436824497684488) (lf 4764852231)) (node (lf 57728186064937) (lf 3506559) (lf 9003074061943710777406) (lf 57728186064937)) (node (lf 55531042054213) (lf 7379562399781945344016) (lf 55531042054213) (lf 55531042054213)) (node (lf 843877) (lf 9150404810258172526636) (lf 843877) (lf 843877))) (node (node (lf 9961376916589078724614) (lf 141304358904033) (lf 1062942977795899404) (lf 9961376916589078724614)) (node (lf 16040419471) (lf 1116982328389730334) (lf 16040419471) (lf 16040419471)) (node (lf 13893214411) (lf 100065759117336) (lf 13893214411) (lf 13893214411)) (node (lf 66527500754985) (lf 139651399532616) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 954846693886673028) (lf 3227943) (lf 1062939679261065252) (lf 954846693886673028)) (node (lf 66524816023607) (lf 1008913531129298998) (lf 66524816023607) (lf 66524816023607)) (node (lf 62128917192721) (lf 7379454321087469649950) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676941) (lf 8265069188806141919290) (lf 15906676941) (lf 15906676941))) (node (node (lf 2080579601) (lf 3359063) (lf 936852081955274800) (lf 2080579601)) (node (lf 1564735) (lf 8855121781696298680336) (lf 1564735) (lf 1564735)) (node (lf 1826967) (lf 8855392005370522796062) (lf 1826967) (lf 1826967)) (node (lf 1153054011731837136) (lf 9150666041026793046100) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 40134926082057) (lf 16846250171) (lf 936823494652854280) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 878307490117713936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302198343) (lf 9150503874056812068880) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 8855355984270085161004) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955783) (lf 3195139) (lf 882808885621522444) (lf 113810124955783)) (node (lf 35737416572945) (lf 837764099630121004) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912724082885) (lf 8264961083723387158552) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608430249) (lf 131956428636256) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 6715326495144419672198) (lf 3195187) (lf 8707718976887310499876) (lf 6715326495144419672198)) (node (lf 136902151184553) (lf 954870336271843392) (lf 136902151184553) (lf 136902151184553)) (node (lf 132506252353737) (lf 9150359766565317345310) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 7822338327135587500096) (lf 16175194347) (lf 16175194347))) (node (node (lf 1368227) (lf 3514795) (lf 1153051255569743920) (lf 1368227)) (node (lf 106115691372703) (lf 92368640737296) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101272277) (lf 116559507521576) (lf 15101272277) (lf 15101272277)) (node (lf 16443662549) (lf 116011093688332) (lf 16443662549) (lf 16443662549)))))) (node (node (node (node (node (lf 155653) (lf 1117027414004498644) (lf 129756532932620) (lf 155653)) (node (lf 10773096719422698307588) (lf 3309923) (lf 9445579740334361378866) (lf 10773096719422698307588)) (node (lf 12819325111) (lf 7600815242275805528080) (lf 12819325111) (lf 12819325111)) (node (lf 16711950553) (lf 7822239234749645635624) (lf 16711950553) (lf 16711950553))) (node (node (lf 110510650499207) (lf 16846332093) (lf 7674647250169005228040) (lf 110510650499207)) (node (lf 58827831861259) (lf 1080953530431176720) (lf 58827831861259) (lf 58827831861259)) (node (lf 98531217785703672605851654) (lf 9150539902853831098384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 9150512896649229615148) (lf 1990851) (lf 1990851))) (node (node (lf 9346855575561) (lf 3285391) (lf 1098981670956531724) (lf 9346855575561)) (node (lf 11216124835161333661736) (lf 1008900885470511148) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 114362968260804) (lf 7379535382582227583000) (lf 114362968260804) (lf 114362968260804)) (node (lf 136905372803273) (lf 139654620758136) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3825410057) (lf 3506487) (lf 846767993437683750) (lf 3825410057)) (node (lf 1116998273120780440) (lf 1144021520621748288) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8265082710607389065360) (lf 109961766567966) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194319) (lf 7822347334334842257472) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1204363) (lf 9372063017957968363702) (lf 1062965522885083192) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 3285391) (lf 9003074058645175894072) (lf 88859811120682653817520134)) (node (lf 4362592305) (lf 100065222246416) (lf 4362592305) (lf 4362592305)) (node (lf 1826971) (lf 8265042157312772997160) (lf 1826971) (lf 1826971))) (node (node (lf 7379454317793297612932) (lf 115457138711704186097745982) (lf 8560172030501967134728) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 878304192119652376) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877828) (lf 7600770210677578252312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 123157516910646) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435957257) (lf 3293453) (lf 8707718964792682594318) (lf 5435957257)) (node (lf 8929061901273685835922) (lf 13422362659) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532717199) (lf 7527172385566955733016) (lf 131405532717199) (lf 131405532717199)) (node (lf 109412288176133265261412394) (lf 8855392018564662329398) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1302683) (lf 3473729) (lf 855777391849898026) (lf 1302683)) (node (lf 105016045559987) (lf 1008919579315667022) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311307415701) (lf 7379535385880762466334) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084202577) (lf 9150503904843137646664) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 10000343173) (lf 141303956300009) (lf 936823494652559368) (lf 10000343173)) (node (lf 57727649128487) (lf 3473785) (lf 9445777904215524180028) (lf 57727649128487)) (node (lf 140750441922748) (lf 8264961079325340647440) (lf 140750441922748) (lf 140750441922748)) (node (lf 1827023) (lf 112161729380396) (lf 1827023) (lf 1827023))) (node (node (lf 42334217674757) (lf 70927023611969) (lf 846766893925957644) (lf 42334217674757)) (node (lf 130303739125925) (lf 13087522846) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 94568200896536) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 116561118134336) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3522847) (lf 6789167521225479897124) (lf 1220629)) (node (lf 101717107859607) (lf 16644595832) (lf 101717107859607) (lf 101717107859607)) (node (lf 53331750412305) (lf 9150539907251877609496) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016382146554406048989228) (lf 7527172404258653405242) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1302559) (lf 3490125) (lf 9445795908718429044778) (lf 1302559)) (node (lf 173726931304492) (lf 5829855753602429288464) (lf 173726931304492) (lf 173726931304492)) (node (lf 103367511432038938879508502) (lf 7822320294045380313118) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192107241) (lf 9150666036628746534988) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13355786375) (lf 2056315) (lf 6789149491433807593480) (lf 13355786375)) (node (lf 92919941079177) (lf 878288798419763216) (lf 9445777908613570691140) (lf 92919941079177)) (node (lf 125907840344261) (lf 9150449830861283524624) (lf 125907840344261) (lf 125907840344261)) (node (lf 843843) (lf 8855274919476792344620) (lf 843843) (lf 843843))) (node (node (lf 113809185431691) (lf 17249018049) (lf 114354578391052) (lf 113809185431691)) (node (lf 104465014505614) (lf 918841537642201128) (lf 104465014505614) (lf 104465014505614)) (node (lf 15772246155) (lf 113259898847256) (lf 15772246155) (lf 15772246155)) (node (lf 66527500509225) (lf 136353133035596) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2080563207) (lf 3195179) (lf 7674674287159932289060) (lf 2080563207)) (node (lf 66524816023577) (lf 900827140340645946) (lf 66524816023577) (lf 66524816023577)) (node (lf 132505178595529) (lf 9150341752166807830558) (lf 132505178595529) (lf 132505178595529)) (node (lf 1957999) (lf 8855446063959214129210) (lf 1957999) (lf 1957999))) (node (node (lf 6510092319) (lf 3539287) (lf 1153024867290284080) (lf 6510092319)) (node (lf 69823350956087) (lf 86871082516496) (lf 69823350956087) (lf 69823350956087)) (node (lf 1777753) (lf 9371954882630858309662) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 9372063005305799114848) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 155659) (lf 8523800691) (lf 122606552743972) (lf 155659)) (node (lf 10773348923200854310916) (lf 3228009) (lf 7674692312553558081592) (lf 10773348923200854310916)) (node (lf 17114325179) (lf 9150341744470226436112) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 8264979106917989695528) (lf 16711884953) (lf 16711884953))) (node (node (lf 84122371432581) (lf 17248919741) (lf 7674674271766769500168) (lf 84122371432581)) (node (lf 12550774955) (lf 1144021517400522768) (lf 12550774955) (lf 12550774955)) (node (lf 15503843527) (lf 9371954874934276915216) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 8855446056262632734764) (lf 1876069) (lf 1876069))) (node (node (lf 1140973577) (lf 3482023) (lf 1062957271447273484) (lf 1140973577)) (node (lf 91882494649641645356941328) (lf 1116987276527599660) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1695823) (lf 8264979098121896673304) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063176) (lf 9150422830154240180278) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 101715094446217) (lf 3391803) (lf 7674674288259443916838) (lf 101715094446217)) (node (lf 1531963) (lf 1008916280780783688) (lf 1531963) (lf 1531963)) (node (lf 8855446076609772716176) (lf 123155906297886) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718439) (lf 8265096213702441074752) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1597587) (lf 70926621122665) (lf 1153024867290570812) (lf 1597587)) (node (lf 127005875314855) (lf 3441009) (lf 8707718990081450033212) (lf 127005875314855)) (node (lf 4362575921) (lf 112159850332176) (lf 4362575921) (lf 4362575921)) (node (lf 2056395) (lf 8855392010868080934952) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 141304358887615) (lf 8707800026287440527368) (lf 1006739467)) (node (lf 59926403964941) (lf 918841536568459288) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614661) (lf 9150296712871999160344) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 105565599039546) (lf 15906676933) (lf 15906676933))) (node (node (lf 114358941237384) (lf 3178773) (lf 8781695092272004923406) (lf 114358941237384)) (node (lf 34638441930791) (lf 13691543628) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781650092566125297806) (lf 8855337958876459368472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726059) (lf 9371954895824997842998) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671579283) (lf 3227973) (lf 1153014971685535786) (lf 10671579283)) (node (lf 105015911276715) (lf 1117009268907638868) (lf 105015911276715) (lf 105015911276715)) (node (lf 972894631594852500) (lf 8264979101420431556638) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 62129722695761) (lf 8855392028460266979400) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13221666949) (lf 136905641238745) (lf 7674485120582419595272) (lf 13221666949)) (node (lf 31339370061861) (lf 3219847) (lf 9445804925813288452156) (lf 31339370061861)) (node (lf 565315) (lf 7379535378184181071888) (lf 565315) (lf 565315)) (node (lf 106390194929471084095537232) (lf 136350985551916) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9887797121270329483274) (lf 70926084087873) (lf 1098968476816801804) (lf 9887797121270329483274)) (node (lf 129754989961386) (lf 900809546275553310) (lf 129754989961386) (lf 129754989961386)) (node (lf 8560262138234951729288) (lf 7527046284777389129752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 139650862661696) (lf 16040911047) (lf 16040911047))) (node (node (lf 1243039678052057092) (lf 3195173) (lf 8707628904894762926116) (lf 1243039678052057092)) (node (lf 9076653869361651925142) (lf 17047249022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 44535388905489) (lf 9371954879332323426328) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726093) (lf 9150485882748046737466) (lf 15906726093) (lf 15906726093))) (node (node (lf 105014032031887) (lf 3440975) (lf 936849882931986480) (lf 105014032031887)) (node (lf 12953559227) (lf 6715299469142098378768) (lf 12953559227) (lf 12953559227)) (node (lf 2023641) (lf 8265060166213724373022) (lf 2023641) (lf 2023641)) (node (lf 141303419363537) (lf 9371900865823608832078) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 11208417415) (lf 2056435) (lf 9445480638052814864392) (lf 11208417415)) (node (lf 128104447402121) (lf 774698305241579536) (lf 9445795942803289505896) (lf 128104447402121)) (node (lf 117111747289221) (lf 7822320286348798918672) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 8265042159511796252716) (lf 1892581) (lf 1892581))) (node (node (lf 10671497359) (lf 141303956250849) (lf 140746078683148) (lf 10671497359)) (node (lf 130854635749518) (lf 1144006675268616232) (lf 130854635749518) (lf 130854635749518)) (node (lf 44535388872717) (lf 136349643374616) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487591464) (lf 131955220676686) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10268893319) (lf 3326251) (lf 7010609514903689986084) (lf 10268893319)) (node (lf 106115288719529) (lf 1008913531397734458) (lf 106115288719529) (lf 106115288719529)) (node (lf 132505178595473) (lf 6862963501421172195358) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826438324303) (lf 9372062984415078187066) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6510092305) (lf 3539291) (lf 1098982770468175920) (lf 6510092305)) (node (lf 69823216705567) (lf 7379409277394614468624) (lf 69823216705567) (lf 69823216705567)) (node (lf 5973385241) (lf 94569274638376) (lf 5973385241) (lf 5973385241)) (node (lf 9224480056519836713138) (lf 950373879711924232) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1138821) (lf 17114800375) (lf 1004406082137194534) (lf 1138821)) (node (lf 8412490009117514285188) (lf 3457387) (lf 9002857885863061717048) (lf 8412490009117514285188)) (node (lf 140200551833759) (lf 6862963493724590800912) (lf 140200551833759) (lf 140200551833759)) (node (lf 761931) (lf 7600923341861002149928) (lf 761931) (lf 761931))) (node (node (lf 110512261111941) (lf 140754267504828) (lf 7231970428395444469768) (lf 110512261111941)) (node (lf 15771984011) (lf 774702701744513048) (lf 15771984011) (lf 15771984011)) (node (lf 44535120453701) (lf 6198817661073102192664) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 9372026947921477763116) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398543) (lf 3211529) (lf 6936723447322287325198) (lf 44533509398543)) (node (lf 11289920815357227327522) (lf 12215148598) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 61028197523471) (lf 7379562404179991855128) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052579047833768) (lf 7822320307239519846454) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 828746454143238280) (lf 3244349) (lf 7231970444888118886438) (lf 828746454143238280)) (node (lf 33539064487963) (lf 927853686511222860) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990867) (lf 6863008537417445982238) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 8855446067257749012544) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2483101701) (lf 113643749955258445950943320) (lf 1044951125180874820) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 3228021) (lf 8560172059089269456956) (lf 8486322021408760414342)) (node (lf 70922862534705) (lf 131951059927056) (lf 70922862534705) (lf 70922862534705)) (node (lf 6510321749) (lf 9371954888128416448552) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476787339) (lf 9445881518900173848766) (lf 9445777875628221857800) (lf 11476787339)) (node (lf 33538393350157) (lf 1008913529116033048) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455614601) (lf 7379454317788934766616) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 116560715481146) (lf 15369543845) (lf 15369543845))) (node (node (lf 13959831688) (lf 3375385) (lf 9445579723841686962196) (lf 13959831688)) (node (lf 93696104730989123407855638) (lf 14228676692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 44535523156041) (lf 8855355973274968883224) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 7379562422871689527354) (lf 15772246187) (lf 15772246187))) (node (node (lf 12550627467) (lf 3375433) (lf 7231970447087142141994) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 1117015863829921888) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778329) (lf 7379562407478526738462) (lf 778329) (lf 778329)) (node (lf 70926084153425) (lf 9150593976835685220424) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1006706695) (lf 141303956185273) (lf 6125057697579801018376) (lf 1006706695)) (node (lf 57728185999397) (lf 3408255) (lf 9445615775728450175038) (lf 57728185999397)) (node (lf 1663171) (lf 8855274904083629555728) (lf 1663171) (lf 1663171)) (node (lf 140752589668568) (lf 7527091331768779194412) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 17043571204103) (lf 17249067201) (lf 828755793682972684) (lf 17043571204103)) (node (lf 16040419495) (lf 1008895937332641822) (lf 16040419495) (lf 16040419495)) (node (lf 5302231115) (lf 8855211858086892765208) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 123158724870216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295441557) (lf 3326245) (lf 855774093315014692) (lf 14295441557)) (node (lf 1515577) (lf 918841538581725238) (lf 1515577) (lf 1515577)) (node (lf 62128917192777) (lf 92369580261406) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 9150503897146556252218) (lf 16175177933) (lf 16175177933))) (node (node (lf 999903581552459918) (lf 3391829) (lf 1153022668266995760) (lf 999903581552459918)) (node (lf 12953559213) (lf 7526956208386795044880) (lf 12953559213) (lf 12953559213)) (node (lf 1728663) (lf 8265069173412979130398) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014928) (lf 9372062995410194464846) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 22541666230281) (lf 17114816747) (lf 828737101985349640) (lf 22541666230281)) (node (lf 128105521160329) (lf 13087408144) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 9371846788543219826704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 7600977387255553949740) (lf 1876131) (lf 1876131))) (node (node (lf 113810124955787) (lf 9482770504547611443392) (lf 1062950674377408524) (lf 113810124955787)) (node (lf 35737416605713) (lf 819749701120606252) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344237589254090412032012) (lf 7527091320773662916632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404841) (lf 131955623329876) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671546503) (lf 3309873) (lf 8707709969688055742500) (lf 10671546503)) (node (lf 136901614297257) (lf 900827140743299136) (lf 136901614297257) (lf 136901614297257)) (node (lf 132506252353741) (lf 7822194193255813709854) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503584177088541540430) (lf 9150485886046581620800) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 352291) (lf 3440993) (lf 1071971067906097200) (lf 352291)) (node (lf 106115691405471) (lf 8855148803294062952464) (lf 106115691405471) (lf 106115691405471)) (node (lf 8120901705) (lf 109962437656616) (lf 8120901705) (lf 8120901705)) (node (lf 1675403390463279188) (lf 122606552645644) (lf 1675403390463279188) (lf 1675403390463279188))))) (node (node (node (node (lf 1138823) (lf 16577880247) (lf 116011227922480) (lf 1138823)) (node (lf 56628540137479) (lf 3309933) (lf 8560226100085774745656) (lf 56628540137479)) (node (lf 35738356260913) (lf 8264916043329066860560) (lf 35738356260913) (lf 35738356260913)) (node (lf 1007691) (lf 9371810772940340330536) (lf 1007691) (lf 1007691))) (node (node (lf 110512261243017) (lf 70927023792239) (lf 9445579717244617195528) (lf 110512261243017)) (node (lf 33538393350187) (lf 10939990040) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729796874309) (lf 6862900447727854010392) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 109963377180726) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288473613) (lf 3178765) (lf 7231970431693979353102) (lf 3288473613)) (node (lf 837769598262853778) (lf 12885426211) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100949364644900102929432590) (lf 8265006119719660945432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 9150503894947532996662) (lf 7315742763) (lf 7315742763))) (node (node (lf 972878684850667656) (lf 3350935) (lf 9445579733737291612198) (lf 972878684850667656)) (node (lf 32439015923739) (lf 1008918479804039244) (lf 32439015923739) (lf 32439015923739)) (node (lf 102762974726248130400632900) (lf 8264961087021922041886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 9372026958916594040896) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4630618117) (lf 113643749955258445145505848) (lf 74770012012552) (lf 4630618117)) (node (lf 22542605918217) (lf 3375481) (lf 8781587031169715273788) (lf 22542605918217)) (node (lf 141300197744825) (lf 7379517363785671557136) (lf 141300197744825) (lf 141300197744825)) (node (lf 778319) (lf 100067101294636) (lf 778319) (lf 778319))) (node (node (lf 909820593553129611) (lf 70927023808609) (lf 936826793187459084) (lf 909820593553129611)) (node (lf 59927477723173) (lf 878294296917508126) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455598217) (lf 8264898033328603856920) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 139650460008506) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403094675) (lf 3359007) (lf 6936723459416915230756) (lf 10403094675)) (node (lf 101717107957927) (lf 16107462768) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750412361) (lf 8855364980474223640600) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722662989) (lf 8265006138411358617658) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12617728148) (lf 3490121) (lf 8781496949281563050026) (lf 12617728148)) (node (lf 1548349) (lf 1144046257687216240) (lf 1548349) (lf 1548349)) (node (lf 974931) (lf 8265006123018195828766) (lf 974931) (lf 974931)) (node (lf 111225898279995991999184976) (lf 9150512914241415659596) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 4765048839) (lf 9445854497302812229816) (lf 7674584199774221926408) (lf 4765048839)) (node (lf 57727649128457) (lf 3539327) (lf 9445795919713545322558) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 7527136352371890192400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 9371765739143089799212) (lf 876645) (lf 876645))) (node (node (lf 9961593089371192508422) (lf 141304358904001) (lf 1153014971685486604) (lf 9961593089371192508422)) (node (lf 12819161231) (lf 1116999920575774750) (lf 12819161231) (lf 12819161231)) (node (lf 15772262603) (lf 102264782405656) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642341) (lf 113263388508236) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1237015) (lf 3309863) (lf 1098968476816900132) (lf 1237015)) (node (lf 66524279136297) (lf 1116999922186387510) (lf 66524279136297) (lf 66524279136297)) (node (lf 114912858317001) (lf 7527028273677414498334) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906676909) (lf 9150512904345811009594) (lf 15906676909) (lf 15906676909))) (node (node (lf 4362330137) (lf 3408215) (lf 1044938474622779440) (lf 4362330137)) (node (lf 35738356244535) (lf 9150269686876188377104) (lf 35738356244535) (lf 35738356244535)) (node (lf 2023623) (lf 9150539910550412492830) (lf 2023623) (lf 2023623)) (node (lf 1153054011731804368) (lf 9372026969911710318676) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 79790579942186610048679940) (lf 17249034485) (lf 1044909887320358920) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 900827137522073616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6912811079) (lf 9371864802941729341456) (lf 6912811079) (lf 6912811079)) (node (lf 1892515) (lf 9150503889449974857772) (lf 1892515) (lf 1892515))) (node (node (lf 13892706439) (lf 3219847) (lf 936852081955274764) (lf 13892706439)) (node (lf 62126769446953) (lf 837764093187670060) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306155323595) (lf 8855256894083166552088) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803301) (lf 136354475212896) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1253401) (lf 3227955) (lf 9002866882067200196644) (lf 1253401)) (node (lf 136902151184537) (lf 1008913531800387648) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709085524113) (lf 9371720695450234617886) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735783) (lf 8265060184905422045248) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1400995) (lf 3539297) (lf 7674674294856513683506) (lf 1400995)) (node (lf 140200686117047) (lf 6862945479326081286160) (lf 140200686117047) (lf 140200686117047)) (node (lf 14564368585) (lf 123156577386536) (lf 14564368585) (lf 14564368585)) (node (lf 16712114405) (lf 122608163454988) (lf 16712114405) (lf 16712114405)))))) (node (node (node (node (node (lf 90119) (lf 2023543) (lf 1004417075643023374) (lf 90119)) (node (lf 10773348923201055662114) (lf 3342691) (lf 8707718984583891894322) (lf 10773348923201055662114)) (node (lf 105015911309471) (lf 7822176171160722800656) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272217) (lf 8264961092519480180776) (lf 15101272217) (lf 15101272217))) (node (node (lf 92919001325703) (lf 16846266557) (lf 6936804508817045258248) (lf 92919001325703)) (node (lf 10994520700901422022666) (lf 1080971122617221136) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893181639) (lf 9371900831738748370960) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 8855392013067104190508) (lf 1990819) (lf 1990819))) (node (node (lf 1140973581) (lf 3293443) (lf 1153024867290284044) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 1008913530458210348) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 129756332400842) (lf 7527109335172172431384) (lf 129756332400842) (lf 129756332400842)) (node (lf 136905372803241) (lf 7084387493895012302902) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 84628054252196339615170568) (lf 3522871) (lf 1044926379994775590) (lf 84628054252196339615170568)) (node (lf 1116994424628641944) (lf 918844288233209928) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8855378520966094717072) (lf 112160789856286) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203773485263) (lf 8855365002464456196160) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1335435) (lf 2039929) (lf 1004407183125233724) (lf 1335435)) (node (lf 12282306727) (lf 3342703) (lf 7231979464182001549372) (lf 12282306727)) (node (lf 70922862583857) (lf 102264245534736) (lf 70922862583857) (lf 70922862583857)) (node (lf 1728715) (lf 9371846801737359360040) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793767399558) (lf 115457138711701987074490430) (lf 8781532959386884407304) (lf 7379454317793767399558)) (node (lf 59926403964965) (lf 864780748853870616) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135164195684672269221896) (lf 7822131139562495524888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 131953610063926) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398537) (lf 3326221) (lf 8560226076996030562318) (lf 44533509398537)) (node (lf 1499191) (lf 13423108168) (lf 1499191) (lf 1499191)) (node (lf 131405532684431) (lf 7600959361861928157208) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960235) (lf 9150539923744552026166) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269907) (lf 3522881) (lf 936842186350526506) (lf 1269907)) (node (lf 105016045559979) (lf 1008922875703066708) (lf 105016045559979) (lf 105016045559979)) (node (lf 134704738771093) (lf 7527109338470707314718) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084202545) (lf 8855365006862502707272) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 11074084997) (lf 136905775456441) (lf 1152996279987568648) (lf 11074084997)) (node (lf 31338833174537) (lf 3506553) (lf 8781713131959281877052) (lf 31338833174537)) (node (lf 140750441922744) (lf 9150404794865009737744) (lf 140750441922744) (lf 140750441922744)) (node (lf 2089183) (lf 116559775957036) (lf 2089183) (lf 2089183))) (node (node (lf 9887652990688889487364) (lf 70926621089889) (lf 855774093314916364) (lf 9887652990688889487364)) (node (lf 130304812884139) (lf 878304192522305566) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443769540) (lf 6715389545532692463640) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 123158187999296) (lf 15638257863) (lf 15638257863))) (node (node (lf 46730922074131) (lf 3244321) (lf 6936741473815424745508) (lf 46730922074131)) (node (lf 135802102669479) (lf 17046683683) (lf 135802102669479) (lf 135802102669479)) (node (lf 62127843434513) (lf 9371900836136794882072) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429720636300764741676) (lf 7822320309438543102010) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2080563215) (lf 3539277) (lf 846774590507466800) (lf 2080563215)) (node (lf 173727132655660) (lf 6198790635077291409424) (lf 173727132655660) (lf 173727132655660)) (node (lf 1777875) (lf 8855337962174994251806) (lf 1777875) (lf 1777875)) (node (lf 141303419363565) (lf 9372026965513663807564) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 10134610055) (lf 8523833451) (lf 6936723444023752441864) (lf 10134610055)) (node (lf 128104447402149) (lf 878294295977984016) (lf 8781695128555888640080) (lf 128104447402149)) (node (lf 112713432342661) (lf 9371810759746200797200) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 9150422824656682041388) (lf 942187) (lf 942187))) (node (node (lf 87420906365063) (lf 17248952545) (lf 127550328537100) (lf 87420906365063)) (node (lf 130854635782310) (lf 1008898686447255592) (lf 130854635782310) (lf 130854635782310)) (node (lf 8634004080183119200394) (lf 116558433779736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487820872) (lf 139651667968076) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3691241495) (lf 3244331) (lf 8560118002699601379364) (lf 3691241495)) (node (lf 66524279021593) (lf 918841538850160698) (lf 66524279021593) (lf 66524279021593)) (node (lf 114912858284177) (lf 9371702681051725103134) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826572574827) (lf 9150593969139103825978) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 4362280977) (lf 3359067) (lf 936853181466918960) (lf 4362280977)) (node (lf 69823350956063) (lf 6715326490739862650896) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288981) (lf 9150666011339979096094) (lf 6510288981) (lf 6510288981)) (node (lf 16443662515) (lf 9372063014101892137072) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 548875) (lf 8523800679) (lf 950362886474530852) (lf 548875)) (node (lf 95119098552453) (lf 3309929) (lf 8560136028093227171896) (lf 95119098552453)) (node (lf 140200551866527) (lf 9371702673355143708688) (lf 140200551866527) (lf 140200551866527)) (node (lf 9150593986187708924056) (lf 9371783751342576058408) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 92918464454789) (lf 16443613373) (lf 8560117987306438590472) (lf 92918464454789)) (node (lf 11611234443) (lf 734173610880778264) (lf 11611234443) (lf 11611234443)) (node (lf 13893165191) (lf 9150666003643397701648) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 9150593961442522431532) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175854089) (lf 3514795) (lf 1153029265336860684) (lf 26939175854089)) (node (lf 1466419) (lf 1116999921515298860) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 8855274908481676066840) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063144) (lf 9371783759039157452854) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 119307280490633) (lf 3522875) (lf 8560118003799113007142) (lf 119307280490633)) (node (lf 34638710399027) (lf 1080973874818842696) (lf 34638710399027) (lf 34638710399027)) (node (lf 696403) (lf 131951999451166) (lf 696403) (lf 696403)) (node (lf 16040911055) (lf 8855392024062220468288) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 7158066364012550996100) (lf 70926621122617) (lf 1153044112770859068) (lf 7158066364012550996100)) (node (lf 127004935774343) (lf 3457393) (lf 9002866895261339729980) (lf 127004935774343)) (node (lf 70922862567473) (lf 113259361976336) (lf 70922862567473) (lf 70922862567473)) (node (lf 1663131) (lf 9371900844932887904296) (lf 1663131) (lf 1663131))) (node (node (lf 2885787659) (lf 9445881521099734106334) (lf 8781587002582412951560) (lf 2885787659)) (node (lf 33538393350181) (lf 927848735823216664) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147973) (lf 9371657641756916432920) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 109963645616186) (lf 15906676901) (lf 15906676901))) (node (node (lf 114358941237384) (lf 3227925) (lf 9003056021156922195982) (lf 114358941237384)) (node (lf 34638307680295) (lf 13825761358) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781650092566125265038) (lf 9150485864056349065240) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846282987) (lf 9150666024534118629430) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671579275) (lf 3293509) (lf 6936804527508742930474) (lf 10671579275)) (node (lf 105015911211163) (lf 1144030866671910996) (lf 105015911211163) (lf 105015911211163)) (node (lf 1098997070630109332) (lf 8855274911780210950174) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129722695729) (lf 9150539933640156676168) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13221798021) (lf 136905641238713) (lf 8559928836122088685576) (lf 13221798021)) (node (lf 26940786647049) (lf 3416479) (lf 9445831947411052724284) (lf 26940786647049)) (node (lf 581699) (lf 7527109330774125920272) (lf 581699) (lf 581699)) (node (lf 141302345441489) (lf 139649520484396) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9887797121270128132100) (lf 17249067257) (lf 1153011673150554124) (lf 9887797121270128132100)) (node (lf 129754989961380) (lf 900827138461597726) (lf 129754989961380) (lf 129754989961380)) (node (lf 8560262142083443769480) (lf 7600833261072361553944) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 112163608428616) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876947) (lf 3227941) (lf 9445498667844487168036) (lf 10268876947)) (node (lf 9076626847213796245654) (lf 878304194132918326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62128917192781) (lf 9150666008041444212760) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726061) (lf 7600977394952135344186) (lf 15906726061) (lf 15906726061))) (node (node (lf 105014031999119) (lf 3457359) (lf 1044936275599491120) (lf 105014031999119)) (node (lf 12685107373) (lf 6862873421732043227152) (lf 12685107373) (lf 12685107373)) (node (lf 1777815) (lf 8855355976573503766558) (lf 1777815) (lf 1777815)) (node (lf 141303419347177) (lf 8855446074954330406990) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 13356032135) (lf 2056427) (lf 765686706665242632) (lf 13356032135)) (node (lf 101716168319113) (lf 878296495001272336) (lf 9445804950002544263272) (lf 101716168319113)) (node (lf 8412670172896167502018) (lf 8265042144118633463824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 8855337969871575646252) (lf 1925349) (lf 1925349))) (node (node (lf 113810124972175) (lf 141303956250817) (lf 846774590507466764) (lf 113810124972175)) (node (lf 35737416605737) (lf 11544059948) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928820162573) (lf 139648178307096) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205353373736) (lf 136353267253326) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12282175639) (lf 3178801) (lf 7231970443788607258660) (lf 12282175639)) (node (lf 106115288719513) (lf 1080971125435793466) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709085556937) (lf 7379472335485979164702) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584177088541573222) (lf 7527172407557188288576) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1297089473536000016) (lf 3318163) (lf 1153025966801928240) (lf 1297089473536000016)) (node (lf 69823216672799) (lf 7526983229984559317008) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510288969) (lf 9150359772062875484200) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 936823495659749384) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204357) (lf 16712130791) (lf 1004407181648838694) (lf 1204357)) (node (lf 1026913085091496068) (lf 3178861) (lf 9445579743632896262200) (lf 1026913085091496068)) (node (lf 17114325151) (lf 7379472327789397770256) (lf 17114325151) (lf 17114325151)) (node (lf 1007709) (lf 8265006128515753967656) (lf 1007709) (lf 1007709))) (node (node (lf 92919001391241) (lf 137455329968316) (lf 7674692286165279014920) (lf 92919001391241)) (node (lf 8633913990596238000266) (lf 774708756306296856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259987013) (lf 6346391613663047041048) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 9372062976718496792620) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140957193) (lf 3227913) (lf 846754799298150414) (lf 1140957193)) (node (lf 11289920813158002606098) (lf 13087719478) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100949364644900102929465414) (lf 7527136356769936703512) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052578913616040) (lf 9150485880549023481910) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 972861642219094152) (lf 3277117) (lf 7674692302657953431590) (lf 972861642219094152)) (node (lf 67624059232307) (lf 954875282128011340) (lf 67624059232307) (lf 67624059232307)) (node (lf 1728659) (lf 7084369466302363254814) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 9150593972437638709312) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4630585349) (lf 113643749955258445950943288) (lf 1153029265336983620) (lf 4630585349)) (node (lf 1384489) (lf 3277173) (lf 8781532987974186729532) (lf 1384489)) (node (lf 8657575985) (lf 136349106503696) (lf 8657575985) (lf 8657575985)) (node (lf 6510321741) (lf 9150666016837537234984) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624270987) (lf 9408965512754617893054) (lf 8781713103371979554824) (lf 13624270987)) (node (lf 59927477755949) (lf 1080971123154092056) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147913) (lf 7527028270378879615000) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 123157785346106) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3424537) (lf 8707718968091217477652) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 15033720928) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750412365) (lf 9150503878454858579992) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 7527136375461634375738) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12684845205) (lf 3408201) (lf 7674692304856976687146) (lf 12684845205)) (node (lf 9224227824150620029098) (lf 1117015865977405536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 729159) (lf 7527136360068471586846) (lf 729159) (lf 729159)) (node (lf 70926084153393) (lf 9372026963314640552008) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 2617319431) (lf 136904835801273) (lf 738665108900970504) (lf 2617319431)) (node (lf 57727112224777) (lf 3441023) (lf 8560226103384309628990) (lf 57727112224777)) (node (lf 1613893) (lf 9150422809263519252496) (lf 1613893) (lf 1613893)) (node (lf 140752589668560) (lf 7600878308063751618604) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 43431850270727) (lf 141304358969585) (lf 846770192460890124) (lf 43431850270727)) (node (lf 12819193999) (lf 1008913529518686238) (lf 12819193999) (lf 12819193999)) (node (lf 7181279307) (lf 9150359763266782461976) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 131954818023496) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235077) (lf 3162407) (lf 936838887815643172) (lf 117108257235077)) (node (lf 35737953558569) (lf 954870335600754742) (lf 35737953558569) (lf 35737953558569)) (node (lf 53331750363153) (lf 6862945487022662680606) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177901) (lf 9371864826031473524794) (lf 16175177901) (lf 16175177901))) (node (node (lf 999903581552427150) (lf 3473749) (lf 855787287454646320) (lf 999903581552427150)) (node (lf 1581245) (lf 7600743184681767469072) (lf 1581245) (lf 1581245)) (node (lf 1827015) (lf 9150512888952648220702) (lf 1827015) (lf 1827015)) (node (lf 1153054011731837160) (lf 8855446078252865290324) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 40133852274697) (lf 17114816699) (lf 846751500763267080) (lf 40133852274697)) (node (lf 828755251310133384) (lf 878301992559493136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412670172895966150788) (lf 8265060158517142978576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 7822338316140471222316) (lf 1925351) (lf 1925351))) (node (node (lf 13892706443) (lf 3162371) (lf 1153022668266995724) (lf 13892706443)) (node (lf 62126769446957) (lf 878301994438541356) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114947084) (lf 7600878297068635340824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 136353669906516) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12282224791) (lf 3326257) (lf 9002857874867945439268) (lf 12282224791)) (node (lf 136901614297241) (lf 918841539252813888) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709085556881) (lf 8264916051025648255006) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503584176538450182222) (lf 9371846814931498893376) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 417827) (lf 3473761) (lf 1153035862406725680) (lf 417827)) (node (lf 140200686117051) (lf 9150296708473952649232) (lf 140200686117051) (lf 140200686117051)) (node (lf 5973286937) (lf 112161460944936) (lf 5973286937) (lf 5973286937)) (node (lf 1675405039932047444) (lf 14160363532) (lf 1675405039932047444) (lf 1675405039932047444))))) (node (node (node (node (lf 1204359) (lf 17114783975) (lf 127557509644336) (lf 1204359)) (node (lf 10846928731713944436742) (lf 3342701) (lf 9002947957855609290808) (lf 10846928731713944436742)) (node (lf 4362592317) (lf 8855211853688846254096) (lf 4362592317) (lf 4362592317)) (node (lf 104576584825608356753915930) (lf 7527172394363048755240) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 6198790635083801870468) (lf 70927023726655) (lf 7674701293364533772296) (lf 6198790635083801870468)) (node (lf 26941055131661) (lf 13087473688) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 7084261376612771282968) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 112162400469046) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435957261) (lf 3195149) (lf 7674692289463813898254) (lf 5435957261)) (node (lf 1089973376620322978) (lf 12886237248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858300615) (lf 8855301930079440338968) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960491) (lf 9371864823832450269238) (lf 7449960491) (lf 7449960491))) (node (node (lf 972878684850651272) (lf 3375425) (lf 8707718977986822127654) (lf 972878684850651272)) (node (lf 94905178124558541550665754) (lf 1080976073842098252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 102762089264516544363790356) (lf 9150404802561591132190) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084202601) (lf 9372062987713613070400) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 2483200005) (lf 113643749955257345633878072) (lf 828737101985054728) (lf 2483200005)) (node (lf 57727112241189) (lf 3408249) (lf 9445669817824467091516) (lf 57727112241189)) (node (lf 141300197728441) (lf 7527091316375616405520) (lf 141300197728441) (lf 141300197728441)) (node (lf 1040479) (lf 102266124582956) (lf 1040479) (lf 1040479))) (node (node (lf 42332338626571) (lf 70927023808577) (lf 765702099425329164) (lf 42332338626571)) (node (lf 59926403915789) (lf 774708756708950046) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 8855193843688383250456) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 109964048269376) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3440927) (lf 8560036937906308562980) (lf 12013707411)) (node (lf 105015777091751) (lf 16107044931) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843434569) (lf 9150512885654113337368) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722466349) (lf 8855301948771138011194) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1540250) (lf 3375437) (lf 9445579735936314867754) (lf 1540250)) (node (lf 35738222026797) (lf 1144046259834699888) (lf 35738222026797) (lf 35738222026797)) (node (lf 974919) (lf 8855301933377975222302) (lf 974919) (lf 974919)) (node (lf 111225898279995991998988336) (lf 8855446073854818779212) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 9597689991) (lf 9187586568371679461560) (lf 8560027915313891016712) (lf 9597689991)) (node (lf 57728185999369) (lf 107212584542232) (lf 8560226106682844512324) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 7600923328666862616592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 7379535393577343860780) (lf 942181) (lf 942181))) (node (node (lf 9961593097067841052682) (lf 141304358772929) (lf 101158828245004) (lf 9961593097067841052682)) (node (lf 16040583335) (lf 1144003926154002462) (lf 16040583335) (lf 16040583335)) (node (lf 13758980235) (lf 105563317338136) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 116561923440716) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080579607) (lf 3326247) (lf 1153011673150652452) (lf 2080579607)) (node (lf 66524279136281) (lf 1144021519950659638) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709085573325) (lf 7600815249972386922526) (lf 123709085573325) (lf 123709085573325)) (node (lf 130307497500845) (lf 8265096210403906191418) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6509813785) (lf 3424599) (lf 1062952873400696880) (lf 6509813785)) (node (lf 35738356244511) (lf 9371630615761105649680) (lf 35738356244511) (lf 35738356244511)) (node (lf 1630359) (lf 9371900839435329765406) (lf 1630359) (lf 1630359)) (node (lf 1153054011597586640) (lf 9372062998708729348180) (lf 1153054011597586640) (lf 1153054011597586640)))) (node (node (node (lf 79791760605864921497911300) (lf 17249034477) (lf 1062924286098276360) (lf 79791760605864921497911300)) (node (lf 1044936279962468488) (lf 918841536031588368) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 4899528711) (lf 7822347307946563190800) (lf 4899528711) (lf 4899528711)) (node (lf 1990891) (lf 9371864818334892130348) (lf 1990891) (lf 1990891))) (node (node (lf 13892837519) (lf 3227907) (lf 1044938474622779404) (lf 13892837519)) (node (lf 62125695639569) (lf 918828892922937388) (lf 62125695639569) (lf 62125695639569)) (node (lf 130305886871749) (lf 9150404799263056248856) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388457) (lf 139653010145376) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1677893641) (lf 3359031) (lf 9445795905419894161444) (lf 1677893641)) (node (lf 136901614182553) (lf 1080969474624847936) (lf 136901614182553) (lf 136901614182553)) (node (lf 132505178546321) (lf 100066161770526) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194343) (lf 8855355995265201438784) (lf 16175194343) (lf 16175194343))) (node (node (lf 1466531) (lf 3162467) (lf 8707691962986127622194) (lf 1466531)) (node (lf 12953575583) (lf 7084306408210998558736) (lf 12953575583) (lf 12953575583)) (node (lf 16711885013) (lf 131952670539816) (lf 16711885013) (lf 16711885013)) (node (lf 16712114389) (lf 116011227922444) (lf 16712114389) (lf 16712114389)))))))
set_option maxRecDepth 524288 in
private def p40876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24443fa8139210a0cec18e491183f21f843f1908506760c82482c59b132a265c4808905125e248c0a6800d266d2426488893a8feb1fd40a6890914714cd63fa84e926691d0e38d86b90e85085e0fc82168e871d0c3358a17149627fa10bc6a9042d4bde0fc8849042e1aa435790ab09964bdc99e87dea67f0b7c84f533da5ce425c83d88e111d210b46f98ecb0dca3afa97bc42f25ce42b483d87af1dae37fc3728f0125ee4b9c84b907b085a3b223fbc42f21621fdc34e884921454cee357933983f2085a429c96311f226441e048458d9208d4387806d00de214c42285e2a66f047406353358b32166c23b90a2946b01ac2f147f7a66a1abc0fc87f7042d26b622884768fef4cd483d92e7212e10a421790b10062013c02590a320a211342cd83c7132a24044d68a3508be1fdc2498827106220bc85590b30f9e1c5299ac84920f64b9c84b8429085e42c48569335208a07e4851933720a2012c10b533789e200f422686970b360f1c23092e9132928663a183052662286299ad0ad20f61aa485587af04b637fc6f988e90fbd4b9e21790b120f62124851869d25ce1aa435790ab215a1ebc822850b09e23914161907325e31c7497852e7885e42c442490a30d3a11340fc8213042e0b0c1648031009641cc82290ad20a207d4057871d09e2166c145846112c6292c4d5442f83f21acc21792e7212e0b0c10952e7885e37c416292e7051a411485688492146142c2788eb0a5cf10bc6f89045058a42b4359907b03f20e3442482172146142c00b84f125ce42141c7909f05ae4134097810918594cce48f9331949a25c26f8c6b30f6307e4109442f8d6607e41099073085e42b438e86b30f6207d44249045214602bc278869925a60a2a217d0730d6607e41649097085e0e341c9908525ce005c10b442fa08a0b2484b907303ea1acc83d81f9042e4c24998841b085210742178df1211a427c859840510960e0a998d0450592425c01880af03ea41ec98a930912c60bec47c891d018d4b5696a828aa5e300f405784f125e21d1296cc1f925b14cbe3358959149a2802996c88d21654b3e0fc92cea62304fc9734a1fa0e608dc131827120d242ac35e822126220a2a3a4c7491217242c50f532b9496255a994d0ad05724112424c1f9009e1ad410b47b1a15a41ec3ca87af0f6249ec85590b30d8621243875327823a032a96bc90112b54b360fc82190d6a428c35790ad20f6411428584f125ae4b32503d31f0e3a25b4335890b140d4c9644790b0a647411435782b921594c863a284e909e24aac851452788a601ac29386cd09214b6e96d9072a63f1c7414447298e521cac319531d88be428a98ad31520f54c6e4ab8a4b12dd4c6622a86329267411400a907b03f20ad415c9097215a0ea4499531783f21acc3f38219002e0c8298ad045262702bc14f8286a6232564987ca4d12c94c3609c8312a617223c8565309815e0aa41e0828725fa2642983c1f904314c164479096a5a307e4968530388a2013c35a8472a603114402786b508e924ce39682969213242449952ff83f21aa410952fd9496258a97dd0ad0d5e086297cc959149a25ea97bc8e511314bd60048316a5e74a8c0e052f1819e4bbe50e892593de2492976c5fd0b5d4b5696a8962a5d72484974ca3b13594b5647c92d4a5cf1f9c191421183f20842972c1f9009e1ad410a52e3875e18ca970ca1b25bf28ec4a752dd8e6a02ec14b52db8752425a96cc6b30fce0c8c00b8218a5af1b5c57f82190d5e42b416d87af0fb239ea96ac91d019d280e4808a030cd54b4e3a289631496285a968c3a5259f0c7418f80170ce20862966d045209a04bc0848c18a59717ec32952c983ea0164111493d94a624f2963c6ad11214b163f38804a58707fc0d381ab06454b0602b86bd04454afe0e48be29bdf37bc3718e70a57b09fc13b86a90e1926ee0d480bb0c65243e2e485c7016602dc31947d38fa6356c6e486e11b8d24365228a47121a243c4dd8939095217040c352bb948a4ae651889baa56f190c301857d0ca54ad66508cab0dbe32b2959cd851b221b7c6c74d6581ce12fa3e9c7d31aca1b7c6b147d38dc61b946f347178fa61c5638b866d0e294ac6122823920bd4abe321860511da1952800c6430abe136c29544bf834a0742257c4bf095e178a7ffcfff2002178a956c72f0f2521ee43d88790d1513460d7802e899713442e584caa55711442d486b108ed4aa60fc86b504311cbe398872f0c654a9e27086330e5e14c2952c60b03354a8e0d381a9005d4a86305819ca53f27cc377ca4f13a91bb6377865b0dd94a7626a84f484fb07e40fd827c93a3243c4e8529b8c8a121c26d855d0a554a66321856f0ca14a5e4388896a52b418c83a824920f94a4e1ec81c2876f0ddc306819c833f250c4fd8a5a832b067c2e7819487570eac05c8296876b0edc31883b4a5231a94386528f8e9a1d6c345528d8e9e1d74345528b8362074a944c5f906be20e2943c155250b065c0cc8097070549fe93f92851bc60784645528583ca07b45fb527f9b823e5c0f18c648c2318446e08f9703be3482308d27f1bc607746a545b58b1e16d430885a0a50706940e9528199da3b2c1ac8ea8a4ff07ac0f28caca4fb41440c0908ca4f742bc856879d20f549e6341866f24ef012c10c527583ea0e441445273827e0c82938c1f10411) (q (ReplayFast.packedGroup 6 0x4c721d2c145037241cc0fa8213046e10bc330828b12c623e44c4908d20f610841d94331a0d21afc85786b70cca198432d821304fe1aa484681b920e607d4217823720f624b4018804f009641143a190a320a202bc17183330516427c842896308420cb447c896f131226ac182836b0f2a209c95e849308be16642cd92c52161002649983a5001242141988025002a06e4834907303ea084c11b81f904e242ac10c86bd0ce20884193832092670cc400a892d842607e413f86a9043121e6857873385c641321d2c331015600540dc907303ea10bc0fc83a480130cc40558015037241cc0fa842f03f200241d2c95911fa2594145871d25f500260558333066200540dc906920e607d42178213046e41ec0fc822104464b24193832b065e0024826908d213e03cc13882e3215642bc3d1871f0516258c4b2896711f223f4480896f144625f4182876f0836226c20c838d06321f8c10c86b321610cce0dc906920e607d42178213046e198433186bd051642ac4b2896704e223f4480908d12b225f41994331815606e4834907303ea084c11b83a5210a0f144b2896711fa24044ac897d0662198c35e90ab04e24234199c32b25ea087a198c1b901560e9484283c512ce24044be896511fa288c4ac896311f228244b7906920e607d42178213046e41ec7f78feb0442088c964832706560cbc199833100120174826908d213e03cc13882e3215642bc3d1871f0ede0c1444d841b08320e3418c865f0fc61bac37485f5117e171441c89db14a628f21e2c1b920e607d4217931505160e4c38e9097059242b21d2c3c5074a425c10980ab004a06e4834907303ea08dc0fc8fed1fe241141f8822125920c9c826831d064202dc05988790c650fc610981b920e607d4217823720f607e44ab895911f223f44b78965262a0a2c1c683910e3e0c7484f90af06760b8c846904d08520b0a1e2c3a5212e02ac0dc906920e607d42178213046e41ec33086b70d7e1af414590af2156258c4b2827111f223f4846896f133610a418283030f2a0f148568727208a042482680f705c61e4c84f889b07220cb41f843c583720e9439c82cc874b084c0558025037241a483981f5085e08dc83d82c9208a42b438e828b12c6259447c88fd12de25640058327143e088410f908d0d7e0164857904d05c6427c210811d0605002e16490ad042606e48349073085e08dc83d81f9063a0c841c683c9074a1f843f3909f21621a5c00586bd215609c48468421065a3a6a005c1f50446002c50343b3a4fa0da2161c109060506e616181b9211a10bc109823720f607e41e282670d5241a410c874305b60b5c84f842112461ccc720895724f623e43968991076610bc1c683cd0786425a3a1d045085e41ec826812f02123042399c213078a099c83481b9211a10bc11b907b08421cca1e2c2c303724234217821320f642ac13f82d1044e0b5484f8e3d215e108419487a31c82421472593170fba42c447788311c990b0e83d81b9211a0b0c84b8429058a10bc1098237078a0b6c16982d724f641a484f8733860a4c6c49143c5a0f606e484682c3212e10a48228213058a10bc11b904d025e0424538830312de23e44ab822520d2099c16a927b0fb230d2112c92300b2427c4968222837310bc109823720f6098c1389069215607cc35e822503720b0c84b904505b20b6c84f904d083a0164084822312ae292c4b783028373089439981b9071a084c13890ab085e07e414b8015259908961098271215641ec85787a303720e3421781f9044a392c3ec86af0e5a08641d9c015052d08961098271215641ec85787a303720b0c1629097215a1f648228225210a0e3c84f82d7209a0ebe0978109186908961098271215641ec3d18b3f0e361a3c1c6826320d207cc21781f9044a10743a1909f0fc20cec18f4225842609c4855868f085e08dc50c907a8373084c1d78271215641ec85787a303720b1414687d91d7106e61098271215641ec1d790af0f460894842842f03f238fc72583a907661f643578219009606e21d7c225210a084c13890ab04c641a435e81f3085e08dc83d82db209a0164111895711f2264416c909f075e38fc1d49097083a0f0a1d7d04d20f60a34822812f0212309a112c21304e242ac13190690d7a08dc11288f912ae24ba1d3ca3b13290896109826320d20894197909f04e20f14855842f259a38fc02583a7075e07021e2c991085e0b0c1e29096844b24cc10982712156098c83486bd03e610bc11b907b03f20c5498683130cbe199c3f19051001242c402582250d6608644ab82c511f242b48228a170f5e4c82499c213046e098c834827121561af44bd88fd12b224be0f9822104460cbc02c909f05ae4132217d07b264641ec2179097056a4112496c6bf05b242ba491c1f3065a088410f86bf00b242bc16d904c885f0a640fc842f00620862217d07b265210bc8224911a6360c2a482c113209910be14c87f720a210bc99247f783f249da217c29920f60a7c83981f90e5a10bc10c44ff89fe18ca217d07b053e41cc14c81f9002a013c4998297214642141c6859b03ee1f8c09c8910842707e42178299042610bc991907a885f10bc85892e7212e1fdc97b80170062013c0259045214624148284911829a0c644968a4b12f124162cd869d211a41ec0fc8905078e0f1420e838d213e) (ReplayFast.packedGroup 6 0x28ec5128a1b126228dc1e2800920ba1a7c0a690ad266a1d1a0a6c00920ba00fc7f68ff1029a16642cd90a309fe11da1e2c00920ba0a6414d829720e50dae004905d06d60ece157829b25b50dae1c6800920ba414401f81f1051241cc1d683a9213e425c20e836904090cae004905d027e414401f896312ae41a483d81f10cba19841108223000e0164826832b071a0cec83983ad0752427c84b82af083a082c1b4c94f147626541e0433b83e20a6c143432b827e41440a08143004a41ec0ff831f0fd61fa419590ad0012417401f81f10cba082c4a78a3b132a1c647f8833b20e61c7c14d90af050e0b8c84f839107ba0fa41f5909706d210fc45881d31b250da69418d8286770b5c14b909f05320b1c84b841d078d0cae38e871b20e60b6c8574329801241740f88327067a41a411c8220862f007c18e42c98bfa178a109c6a50e21083e3e28710837301bc11a400b809a4aaa004d07b042608dc21781b920e607d4004826304ce4234855800b212e10a4107909f07224c544b188f912de0c1418187a3215e0a16822810904330b84826420fa08a41ec109800904c6423400590970852099c85581b920e610bc11b80af0432258c47c896f060a1e8c1074219801206e483981f5085e0a2c38f820f85be42ba005c2130016002413390ab04c642340dc907303ea10bc11b907b059242b4822871d0f5e02bc145896311f225bc2198304801700240dc907300161c7c85782e10e8506d642d85cd10c5002e109800904c6423483d81b5213e10840059097085e39041138e3d065242141e592ce836b002416e8742801f0a2c007866a807325cc018ca3b141900360da81b3005d002e83d82130012098c8468429077a06e4839842f1c82002c84283931c7e0fcc1da400ba0f6084c0048263211a10a40dc907303ea10bc005909f0722214c144400b885e0a12004d07b0016425c216800b212e084c11b842f037241cc834800904e242ac35e800d074a23e44b7907b06060c143d190af208a0424107904d05c6427a005c213046e10bc0dc907320d2002413890ab0d7a00341d288f912de41ec01c800b1c820c1421f80308073084c11b842f037241cc834800904e242ac35e800d074a23e450b8a0920f60b2485690450f5e1a3c97886eb0e8a428c24984e92605002e005800900720cec9684039a0f6109484f400d837241cc217907b0e3a42b410c800d208a427c01c9097062e3904213932c862f41ec0dc90730012002c10c9045085e003484f8039212e084c13890ab06f60db421f8e4d262e42cc41690b0807307d401c4219837241cc38f90af0e3a42b4334800b20d2084c004827121561af40fa82370592425c82280af041e427c171904d00b24b244ac83f111fa04dc09f88fb0765083e0dc907303ea41ec01cc391083a4c22005c00b210900c63db90b2801741a41098237037241cc0fa800904e242ac35e800b12ca23f44ac8221065e427c964904d12c623e44b7842f20f60b8c85787a3043a0c1a005d0690426002413890ab0d7a06e483981f5085e08dc018800b0732427c1b4800d837241cc38f8665215d002e0fa8289050e199c003800d04464be418c4009837241a483981f5042608dc846827f0d5200240059085065608844ac88fd12ca25ec01881b920e607d421787f720a204e418b866706d100c60dc9073041e0f12005c009211a06e4834907303ea10bc10982370016427c196822112b223f44b28031262a0e4484b82c9208a42b4057871d051500c61098237211a41a4005909f065a41ec21081b920e607d4004822112ae23e44c4836b104e10bc4b783050f2a256447e8965135609fc35481f915e208641738031009e012c36190452146414495e80af2626124c145838d0cba4b6422f859b2161002e00580390ccb0b8c3a14285850a390201cc00b042609fc354908d085e00e4720800b05090e960fa895712c6088c199c00705150a161fc83f3259d00e60dc9073085e41ec0fc8429086a425c8598219009e223482290a3215a49ec34c92f08017002484681b920d241cc0fa842f042608dc83d800b215e1c7c01c8223000e0a2c4b188f912de10cc109842f046e41ec181821d823a411201cc1b920e642bc38f81f5085e256447e896506d1002e1098009211a06e4834907303ea10bc11b907b00160c9c110895911fa2594171904d01620a2c38e90ad0592425c822812f085204241fc8c28801706e483981f500164c5401c8285074900e60fc8213037241cc0fa800b262a0e3418e813f20a24234217823720f60a2c38e90ad0592425c8228039085208741819333018d0cc6526891e843b41ec08487328017084c00481b920d241cc11b896511fa25649648732801342340dc906920e607d483d86610cca0cc400483270656087484283a512c625944b388f911fa24044b7895911fe0ccc21490970016411409b813f015e0ece008803920a10e960dc907303ea10bc1b4c20f05150cce846906900120cb484f82130d7e42bc217823720f60c0c1718904801306e48398009041f02bc822400984260cc410790690d7e42bc35b86650cc2196c8468009037241cc0fa842f046e41ec0fc8333051642144b1896511f223f44b789891356256410f800100a6016482682e3213e10841d2830506d60da48288795104e05f409f815b257a00bc2cc849308a2))) (q (ReplayFast.packedGroup 6 0xda2199c00920ba053418a909f001e42141cc907305a604bc83d904505624134084832d046e0934846825121561b2416382d5084e0f7c1f090b310aa0e0c85686c9208a3fb47f88345068e0dac851850b09e22fbc1998c7c86d71a9c2578712866722dc31881d8858f413484f800f210a0e6483981fd071e425c1c68ff10e5a0b1c1d58297003a08d41a281d9257d0cb683d90450012417415883ad20f6053484f800f210a0e64839831505a641348228109015a002482e803b05620b54857838f212e25344a78a4d147625c4490830701961e5493d87a309d21cb416390ab06571a8c3b14315829a427c0079085073241cc83d800920ba07c4834832f04720c5482682db215e1afc11089571496252c822800920ba08e415883ac862b41ec004905d20d208e40079085029a427c19781f100b2087c4ab8a4b12960cac1d643138cbe07c44be8314844b07c418980050419080e0f88399054e4c7a0a6c00920ba0894839814d04050896112800920ba0b4483d823920d1080e112800920ba07c41018a3b12ce41ec11c906905be0b743324219909e0e0a101c203129e002410c905c840725f40079085001241740f8865f0d361a7c85690b10406414409c831907264c12101c00920ba1a7c85886a121460894101865d03e2013495584e9208a02bc96a4225801241740f8822520d20b4416f82dd20f641cc857904d053611dc4b38a3b129e0eb2142c1f1129e256c1048001043d08961129073001241740f8828520f60dac82280af023a031c490891d1476292c4a78963041219741454285844a41cc004814d20b9089600790850012417416c907b215e1afc49789571496252c10583ac801f002482e81f1001e423483d824d08521d0c4a58a4b12ae0a14834832d213e0ccc83982d7044a4132199c32d213e0a1483484290e86252c525800f211a002482e907b049a0e941d78878865b0a1483484290e86252c525896312ae003c846800920ba41ec12681f1065a248c110821f20e619841994285850a427c21487431296292c4b1800920ba07c416882df05ba19948394429865641ea142c00f211a41ec210828520e60b4c8269045001e4234004905d20f609343f34285801e423483d842100124174126829b0e86252c4a68a4b149a258c4b8830506060a1483d800920ba0a6c857927b08521e9c99690968fcf0ac4084874306061d1e998894c8e87003c846800920ba41ec12683ac8e6702e431946b7944a25a21d3c3a7129d19a60ff9310874b1c7c1d24665a15e413423bc71f07e10ebe02c81f108ee088c32d8661040e0ebc1f8447783e2255c4ac8a4b149a252c4b282070cba0fc2230c0670bc5107609f831d83fe0c721f8c0b105150e9635f83a4878b1aac449421983e208621d9c44d09e211821d7d2fd12950ea64f789ae865307c410643178912133a10cc32904190536152904480df3ab41f68d82807f122c017400fa0f6002482e800f047241a411b833d03fe094485586c9046a01b4037801f1fda3fc401f832081ab07c414d80b1050e259c51d894f041900fe33887e90bc6215c1c3860b0e25003e83d81ff001241740f8814d067a03541c683a920e60a6c18b83af076608d484b826b078a42ac01f87e107e2252c525896313fe0cec00780b1043242ba1f8c00920ba07c41f8403f8012417414d81ff03e249cc23b9051215e00fc1708209209a252c0588a4b12c60a1a1d7c00920ba19e436786c9215e42ac34a8476862f0e3403483af209a1f9c18b90b0875341ec0a680d5067a07fc004905d1fda3fc416a82d1075242bc84f9097055e10743ca927b0f461e9c85590b30d4609ac422447783fe002482e81f105361c7c14489671476253c104803f24e641421d7c33d03fe007c190439181620cea18bc00920ba1a7c0f8829b01620a1c4b38a3b129e0fc206ac14d067a07fc1c8831701a90e460a6833d03fe19e418f413781620e4206ad07b029a0cf40ff800920ba07c47f8823504d642ac34a83af20e60a6c1d99097063e0c743f081370286050409f9051007e08144a5894d1496293447b896313fe25c400790af05be0b8484f81d9209a02c4145833b0cd20044217830506061edc06a90b3087e360a217c3df07ba35fa007c71f0d72003a1d9c00920ba0a6c1d9894b1496258c1c880b1209a0b8416e90af213e10a638f9274875f42ac83d814d08520cf4004905d05aa0b4c16890af213e1e8c1d79097055e10721d7d0ab20f642bc3d1904d03fe0c7c33f8297058e1f641d79044883b0ecc20e894d26620c12214c33d03fe009418e43918012417415781f105160cec38f8391267e42ba0a6d07b001241740f8814d1496252c1d9909706560f141f8c32904110f16004905d0d3e42c4004905d0d364c2a1d9c00920ba0abc1d6c00920ba07c4102836b80124174194c03b20890536834907b065205321b4c0ad0212031a194c96312ae002482e81f1064e0ca410f86610d7e001c02c90af209a0cac14582db20e50cae004905d04170ac4822414da0d241ec0ff800920ba053418e83210fce42c41d9800920ba1a7c1c681f1041641cc1d683a9213e425c20e8369040d082e4b1895705120a1c3308007044505364b1907b03fe002482e81f1004a005c0168137028604fc828803f06560dac18f86710cfe1f843f587e721621a7c105894f12a2) (q (ReplayFast.packedGroup 6 0x4bee31888969373290c4dc52f98d160b1c4098858a5ef1d443a5868aa5eb14d473c52f190d6105c84652ed8c86239c32a52e7907a28f4528ca530c7e294445152db90d218fc1f5881111454b6640c837710c1264e3218992a5ab191c3c088af0bba03c44a848fb8c92121c2b388faa5a30d74967c80b1079050e324841502854b364e489b4a15f136c283459f8b1e167a2d5c649215d11a62d588f708d21d8a965c6430ca94b1637086e51cdd4afe22c9264a55711ec25452958f864a2e5208a43145916be2ff85aea4fb205442e4907802227bc483527790e249da93dc6a30d1549de206908c829b191c0a65275832a49ce0cb816f070542ce2ef8196a10b20f43b59085148942c632190af8c0e19524e4ca5313910bee17e82fb183d42b603a8079199542ae4738650a14720544678747213f216447e8314a11b191c84645af8b2216ba47bc59111ed42364688783116542163e08a2f946228ba839c5cf0bc22172834c7551121417640b86f110b14146370883ca09b191c4678815116116be3ff85aea08b19249454ff1a30e097c94a4fef91c2101a50fca1f10713fb636f84a886971fbc44c4349869217841a54feb90421f9a6b2c15502de18040cc47e78c8e23543f344098dbe1f021a3c649068d0536204814c967f02649504af18c8623cc4c94a71809a070a51cc197146f02340408a23a54606ea50fc6ef147d286e0468081005d28664748448941b05dc0d2841103a5281e32481a503a2199c07081290782065a4fcc59125d92636527898c92ff294c4bf49db8f1226ba4eac4291479273e52989db0b8926be40d881f0d1526ae3f788388ca3190c2bd86030ca1269e4d489a6933729644cbca31139d26563aa85790a0d264e2c08656932323ac32a498991a619524c3c5f513071b7c41e469f834a1a7a4bec5ef0aaa19324bdc5950c6525e6364871092d301140408965a54606fa4b1c0f3005d256e436889292af190c302865492a315b4297494f8dfa1a2c4a2c74b10de22421fac64907ea4a2a4a1c0f1253524ee4d48944927315dc32949378c62224a499c1a507ae06fa497ca43130524b652189369247205c409868a923f0544017421d843a2942489c64902d603b425f49058c8e100c458863103a524063238403250523fe43a88730d1523f62ca88730fd923ee077852a91f316442d748f788c616aa478c56109b6141243cc5910b55218e4fd89f886571c9c3e2832a90b70f040dd42858c8e0a12429c647082e1e0c45a40a98916178a053c0a7002602a218ac6fd0629083e36186a3041d21163b287c08fd31e243c6868a8e8f235c40a86470ff21ff443587468fcf21ac4584747915e1d0e3bc877d0d151b4e0a281c28d6f06940df469f8c920fec0bb81d286271834189466782ea35920d7c1af01c20742332c9a9130d198e304870510c1197e0d581be874b190c30283a4887f27c4214ca5314a1101e3aa889487ef05540de43c38c7e20441f788a28783054c0a7802e875b190c14243a591e219521c8c4ab071f27541b5ca4f136d0d1e203817725150cee43b88150c8e23641fb88b0850b1814142433382d6066218cc6c3115d0c5640a86470de21a2c43a8779115d0c4e0b78198858f1fe43fe868a851327ec4a1428591c61952112c9f913f6291a10eca53133d082632192ca8087010c104420d8bfa16b2105c07f12ae292c48941b98da61b442f1414d90ee050e41088b0826f07ec36981b881ab19fc341814306450016004905d20f6082c002400f93f624e2002c005043a41ea002d07b029a427c21282c720f6053484f800f210a002482e81f1041a4234002904d01aa41a417082d3215e41cc38f828912ca29344b88303061208dc12887950f4e49ec8558225216503561978239060625cc51d83130509001683d814d213e003c842800920ba07c40029069065e08e402c83032636087a002c0d5041a423409b90b3062a28ec0024315841a423409b90b3058e41ec004905d12ce25cc1c88303061241cc11b82510f2a0b54855927b044b1b2442a82198d461c3a002c2c720f6003c842800920ba07c44a7897d075a094485586c9000a21541d68237001e4214004905d0d4a1c3c3e790ad0d3608641938224841b41ec004905d049a0c0c3a383ac826f0b1c83d814d213e003c842800920ba07c409b90af05aa41cc058833b12ce259451d8a4d129e25f44b88315000b42c434f87e3041a001418c413783e21e9c44f830912e625bc51d8a4b129e25f45108137041a001418c86670cc61dba06ac2c70666425c06a8971149a264c1e041378cb619743b740d5858e41ec004905d06060c2411b824d047209443ca908d20d242ac364813721662154387868d0d461a9c93d90a305aa010c06a9072826f41ec004905d060608e483483090666425c16387a7215e0b541e19073132e1adc09b433381a60b1c0998c110792309a196c0b101b50c5683d800920ba0c0c1848237047209443ca87a720d242ac85786cf109e1a9438742c7a0f6053484f800f210a002482e8399071e41cc84b831505aa0b4c8269045025e0ac4084832d046e0934128908d21561b24163927b066610fc3ed8c348667053484f800f210a0e64839831505aa0b4c097907b0012417482282b1209a04241968237049a423412890ab0d920b1c93d803b06660c244b88a4d123e) (ReplayFast.packedGroup 6 0x22ba9f4c51d021e1f02380c7010d152116069810f108a14c29f3c45924c1066e306837f03354f9635a89aca7c705ac25f53e18bc206729efc99713ed4f760b5819ca7b714dc94353d988ae13329ebc16d26c14f562438588940f05ac50353d38f1a1e2416353d18e4e1d8a233c0eb01ca0f0423353cf882a074a9e6c99714b2229a9e5c8f9111606f29abd35701414e96469898910d64e921c8c4590c720e442cf4a1f943e16829e4c6ef26b6167a9e3c63f02c220444d98a5b11414f1628b899b11414f0e07d84bea7831fbc2ce53bf8c5a14229dec22d10461b529ddc821082a22da9dcc07309994ede385870108e54ebe02f80a090ef20249d7440f881e21dc45840a980ce02a29dad3050c654ece42f86d709514ec69d684cca75f1dac45053ad8bba21829d5d28f09ba140a9d4c517274f187445053a58b9a105c45853a385260ee29d0c5c5257212a29cfc5fb0cb10f0e1e189d525114e7602280a0a737242452e539989560e3e1c7859ca72f21a440488bd11451496397852509cd4b3e1af92cea72b121c2955393a0ba4e469828892a71f137c282538d88f614629c5c6e913ce282a9c4c04908e105ce0bc8172a70f181447686588ea704d4041808f0ea54a7e94f859c923f221c319446791e206ec23392a28ea7136c47892a30a0e04c40dd875301ca247c23a49c388b2167c27989c313ad4e162cf86ef13e61932073c63908b2039c2cf49e593ca296a9c1c5170f7a27464e88a32a703222c0e14fed88f63fb29bfc171005d4df62e784bea6f7277452b88a8a6f31ac4239537789b614a29bac6050ca54dce0d583d103794dc607681d0a6df06940dd536d872e278a4f4c86b1165260e4638982920f241c4f4536b90d2228a9b4c0f10a5d4d8e4699362a6cf1a9c2395365844e0d42989d31510694b064ff92c12626115c3f785b2a553013c954536390424cf643588b0a62b16fc25253138dbe231c41f52c1937227fc36f88c7094a16fc41e52b190d622ba953d33d115d4a1e26a851694a7272428b4a4f809a11ca526c4db0a55292e113834894871dac28b4a418e16132a51dc6a708dd28c64a9892501a116c60528045009216c2513c045009216b2512c179144301942f1417382e600ba50ac4f30a2e27244df44698b2211a2509c601250d24362fb890c9423182c98a431591ae0c52502c645254d0bee17782fa92a319144a840438d42010a1f8c1f307e10ece34c83b29403090c95849fb84964b024d4c1f52625087e0f9821e844707cc111422183e60882145c1f505150a1e0fa828688bb113422e445f889a117a2d1c58f0b45081e0f882068a3318f428c45a18b1e16822cec58f0b39193631d864c914718fc45141cb8c82072a452c63f1149228631f88a0915318fc454451d8c7a147228bc63d0a2d146e31e851a840b07c4102498f9352263a4f2c9fb13c926ce4fd89b2937b27ec4de49179476245a4f3ca4d13cd2536526894c8e4b28c439249c39462270a4b0ca3112c1277652189dc93ff290c52049eb949e27aa4f0ca4f13c1270652789c093c7294c4f1498b94a6262a4cec99d144d27be4ce8a10936326744d8494993de2522495c9ef125524664f7891892632894498466b949619aa4f6ca4b144124a652589288e4b285439249eb94261c92335c9ff0cd527a6502866a93cf2804335461f93da187a4f2c9eb0c3d278e4f3861e93c327a430f45c593c217124efc9e50b8927764ef85c49367278c2e2490393ba1712242c9b309090046481801092fb18ec4be48f78bfa23da98bc1a502d6074a453c63f114d4a2640592888633191c18c49398c8624e296cc60d25b14236435908c86270ddc189420d8b2208324c4c64713112646321899088ef07d423b46678c92199a25fc649097d11be228846e88eb114423a47ed8b2a1fb21d5c1fd075508560fc8214846b07ec11a46578c86195a329c6430ca516ce2c885b28b5b16442d645b18b2216c2273c45509cd11c6228847088e71144239452b8c8a14aa32cc6430cb112462298490852f07f414b452d8c8a14b2294c6450a5114be322852e8a63191429848b78c8e22da457c647115d22ce32388b2864707fc191432583fe0c92190c1ff06410c7e0ff831e876f05bc1db41d78c92075a0e8c64903a1074e32481d29163191c45848b58c8e22d2826c603262d3fae435904c87fb0ff47f548fd903623f296ec1fd25b94a663019298a6c300bc1e08169032d195632186030ca94d7e45c8956a6bb190c2c088e70cad253e42e81b520ba204c4a7535b828a06ea9acc86b082e41329abc045037528363248a0c83b319240ec52838c924a0a9aac4890bc54d4e2438567099d4d4626a84f2a69f007c0ad534da59a129a9a5d30520d211ca9a4c649034a05dc07681d0a68f1824470870510b14d1607693438362102c0eac64903a94cfe323933ea68319e4387533f82ee10549414319903e0c6299ec8030ff61d0a99bc86b02854cd60ac81baa6631d2c4d7532d8d8a1c4a994c5e103314c9632284870bc506be32481aea64712dc2f153218dae131a98bc643262d4c7e17f87c0938b27ec4e2436b88f64a74253836b13814c76354871081cf0e3c25240e181c2039c01753178ade194a98ac57f0132065c2ef84cea6230d744058838a61b157c281530b934e10e2984c21d08714c16437886d0d15)))) (q (q (ReplayFast.packedGroup 6 0x2044a63449987fe100421e83db06f20f5c1b6948d028a0dec1aa949b2942264432b85e50c0612642d189351aa6204467f49358b4616fc2e1893510223c1249ac5331e463c5c7868f331e5e367c79388690ed624d445289df1e3a15dc6cd49df8c72135407387ab138524d62998a5714b224b44cb81870a2e01dc26a8c470aee3c722d1cced0b463c8c78b8f0d1e663cbc6cf8f270c7a11ec434876b02be163c9bd45a3a9c23c1476c8ef70b1e18fc75d8f011dde21a43b5847b26f5126632b81451e3212642d18cfd1e1234022d1ccef19c233ac45d86df107a28f421492db114e1dac6844499828a195c78c84990b463c847928f291e2a1dac45d86df114e16d64ea883c8b473be47698eb51dea22ec36f9469107912660a286571e323cc44ef8edb29b2058424b86ef147e20ec36f8f02892f163c2da85a30932061c49a8909139e292424b44998932128478f54758b1e26044c286ef001e16d42d18187093226ca4efc1610cae14cc0a289df117651d4768876b114e295c4ff94d9107151d645d863f0b1e1b7c41e890d147a28fc21489cf0dde228c24c86170b3d277e31f81610b1e3b5c4ef8a3d139e11ec77649df82c23bb4299847b13be039c41e8ee30aee51d24efc63f0b1e11ec48189df13ba1bbc4848a57030e12842d1859f105a185c4514f319d563a9c784c8bb1e6228f421488a3114e21a43b58f089e6320f436f8e9c9e3f273c51e883a9e3314cc2df880b291220247988f190dbe039c78f8577292153960ef8daaa9c7229c21f864ca9c3059c0b08caca9bf17ac2fc8d40a9bb18e42d044b3898612cc2f154db8d8e1b142f154a187fe100421e837907ae52340a2837b06da0d54a5094d98fde535e44994d58c6206faa69ccef299b077c6c9549b86f20f5ca4d94b2a7373bf46c68eff1de63a9467494a728fe059c2f588a32736061aa5ed4cd0a555286a5e94a11dfe21a475b54d18a960e42695d4d1299e17c42fc85f51a5553462f385ed0bd234aaa67cd450be63f62a66c2e30a5152c66158ce103b63612a3ad475299a533c0ed94b0a99f33bc45d8ceaa99b363c45d8d92a9971acc402546f90d20f0a642cd4528de3212a64cd3718f6076c6e854959e2e3c9ca4a8f1ca98f367c67f8d9b83b6311a621cc431b35524640494911b4153166cf81df19fd530e6bd81df19ad52f6a508d8d1dfe3bec77e8ea5297a33a2a50d4bf298217c4a5054c199da077c6c854bfa94e3c144608f00a89f1a94a27549b887a0f5c1bd8045009606fc31786311126225435588050cf2526c16882d905ae09ec296853109664a42a4dc37907ae10f40df863111260dec44a86ab100a19fc3f7862f06da0ffc025804d080252340a2835505961d8c28288f10abe526aa5ec8bb078552ee45e947ca973231c6f4549ba94a52a4a3d85f1117a52dca4d8d80a96f078c0ef8bcaa96b528c61954b382b6069c0df54b1986a52be45d8c38a95b0a8c10343a785460abc8d64207840e0e9c1e354ab83d2339c67586350ab62942a54cc3903d233ba6cec81114a329443264c4599f636740ed8c4498a736b468681db18a5199633289d8a94f529c46388bd1e05529e77d88bb1dfd52966198d8d2947076c67454a1a93a202ca3e949f99ce077c6c5549d99b6077c6bf549ba92e07a461c8c31101251f2a4cc80910163122a4bd481107228f4214947d1a8e4b6c67c547d8c6a287aa3dd47d28f5525631c89c2a8eb33b4a3a8d90a92711642cf5491901652040ed8c48a91f076c6434c4399f2076c621548d8796197aa45cd451fb2077c6ee54899012202c794548783be3682a42c8392907089432654819012202c680547f9012202c796547da8fa32b40f18d4aa8fb07a40ed8de2a8f72f745fb81df191551e66a98deb03be3f92a3bc56d026951d60ed8c36a8e7354c6f581db19250a1e0588286a8e315a432b546f83b63772a36c5750cad51ae31881bca8d3275496d530fa61e25c2a33c4870aca133aa32c09d06e605bc950446b8ae604ba106c46b02b20832a31c90b0e8951863c188b494a329444f8545f8eaa140aa2ec35f1ad5516e3048705098d51662bc812ea8af0054050545587f2110aa29c5e91385514605a802ea89f1a8c44c544d8aa2155c7344497892e20eaa25c7810a51512622c9232a88f08c4017448591763a4202dc9e700b61212a22c6e11bd91c0e37d87030d15510e1148276a883235443583d7112550fe355943d8e4e1a2aa1dd2eb08b950e63858860a86f093c8ea543591724b2aa19c70703691e1e3c587870d1550c63568472a85f1b7c2fa88090c7e135423d876b0a2e27344cb941b14b2186c450542d8922178aa15c0d927194ea64e68a572751506e4ff89b913ba20f4254815d06aa506aa14c9b3148d509e40889dd14ad5096358846ea847137c284542182da028aa0fc7550ea211caa0ec5dd099d506e039819ca833121c294541782de0672a0ad28f260a2242a09c16d032d066e043816d0335504604c8194a6631d44998540f89aa278aa06c5cd0bc2065aa05c7550af21f7aa04c1a70375501e2bc94058c5e141aa01c631037550063588474a7ff11ec94353fd8c6a179c2a4845927094fee47884db27f311d43568506929f23844a753f781e603e401753f58dca4b429f9c37f27e3025c0ca53ef82d606bc33383c0a7db233c43593eb902a) (q (ReplayFast.packedGroup 6 0x18dc2a7864ca06f2d145a18d910cce2592480d4f706f6173c48095011b2124061b6849729ee173ca8285fd29e653642f9863b06aa541c5f28c2b2506069448083f5087610f40de8c39184e051496d903714ad541e4058161092e17f42e794f329b217cca7b863b06f60d54a819501158a2b0c1eb94e112ca06fc04181ab1b0203ac4f889f5085227fc96d9289259e364c3f792b30b6623740a290368c27152432640eb8c7604ac09a80d301d614cc6c4864d08f6184c30a94c6a06f202c0b089ff125a4b3c0c384a1093640dc4ee5505aa0235faa81c5fd0b9e3614a80d283034a10ec0df54ff8fbe148c3eb54fd83f607e413d54fb9b22202c6bf54f98096013c2d654f7a9e653640ef8379153e2a7424b94f329b252dc1eb94f6a8cf1c2404d94668fcf1f9c21d8895254e224a3f3c86b0fce22cc3bc89ae866f07cc0fb8336a9ef5384a6954f58c32145a49fc941132e24fc32080d908f6277430c8518a9e7125ca78c5fb132153be30e8516a9db075c31785df0a6153ae4ff8986a74329644cb8a4292c74a3444a4175a7424dbc94181a503aa05640ba8962a9d31e0c45a88b30b9a207c2d688f90d6223faa73c6770e19536624b83d729b253860ac81c2a9b30f5c1bc8ce929c2536461954e593fe20f2a70c1db29bf1adc6c640e1a7420382a6cc3d716762cdca69c9652993020c074812aa54f21ac99892a6a98f14644cb85c4a98b1a8c13d44d184520b92070c0e12742075c0ea817509a152ee4d788b4a963038c074802ea95b06a40d394ab811e020c01754a183d230daa4fc5730269527647f89db9162276c459549b8f2e146aa4bc1e91849525607781308267026c099549193de2552a45c86914a1521e0ed8c32a8fb51ac44954798b9e177c26645038a0618b483454759b0e14dc6c45473993a078c5e754298cfe20124ecc09b13b14e860d6817103a54e6e2bf8134a6ff06940de537b8ec222529a7c6eb00fe3d7e48c8a0e9eb3148c2c44f4989aa146a798cd4d11763522797cc8911763232190c757112906ce0d983209e5705d49bf4a438a96135423d8a429e5303b40ea4f278ad6195a482c5eb0bea34a246fc8df12093c961ff80ed03ad241696585cd0b9e2412790d42910793c7e3c187d69e33180c2be86589e2b18f423d93a09b373c0c36f8eda9b3315dc32b4d2b81fe075267fc47b1eb133de0d384e70c6533d64758656990b0f5c2224c4383560f2c0de4497892e31061eb81c2987b076c6754a49a5be24824ecc7090afe132a4e1c9c3149227648d182bb21a5292614d82b1055e435a4ecc2a3054a43824e1c9c322a6430415491429387270c85f82b5228d270e14f829d2189260609d817a926b004c9a74909809612663599306892f0f5c24b86b7093223ac222483b9b8e22ec6e54665802a00940ad449986f20dec24c94c11df912661bc83d7092e111447488d5117252341bd836d06aa12641b6948d028a0dec1bc835529a6527ca4e866519ba077c6c04665901218d42f8886925b60fac5288a5514ae52ac29986ef13fe167c41e84570dae127441d92b30cca2f9241dc1df296e3384332c09b0995126677f8ea5028a3adca3f88690932296c14483eb1b1a4e6c0b381a300e6072ca5285a381a604aa24cc8a325b60fb46bf449786f20f5ca46836d06aa10f420083ff0932168c33284970dff17c4a6f4497a9ae1fbc1ed86ff126a26044e1849729ca3d7a24bc161028a292431f94bb092e3d24629857f1b35125e2c7849713a6276437789cf121228fc0c3849b107529267b481df1b65270e4c081450dfe270c7798d8d1dfe21a431f858f02c2068c52489d3127a10a44e781cb115211e40ed80d30eca145461989511dd529260a294dd092e3b8476a85711b35270e0ef949f28fa22f46c94981828a1bfc4c08d0d1a1652ec6894981828a260467449858eae0b3a4c0d497117a33ba49acd7f19b6077c75246ff90165204a3f8809290d19962d1849907fe100421e83db06f20f5c1b6948d028a0dec1aa841b046e264432b857b132651b4a3885e50a66535c3f786ff29aa225439c874b0eae52cc0098015008a012c14b810104f6086c332880b292119963328c431302261431c94dd0dde28fc41d8935188230f426a89c2930b36640ed8c3e93032f3467a8cf719e624d423d80e68ccb19944c0833902ce32624c0c97f147a20ec5e58935926a041c08b811d209124d649a8123022640ea49ad0c121a6438434a94ac8ccb058419c8985001e061c3328117021a048c85c466582c252c4a3a8c308b4712641ff8401087a0de41eb836d06f60d542d18a49126a26442f294d71326321432b853328da15ec1ed81450fde1bfca6a88950e7252cc022804b04f6086c3328f231e3a1354a4a4665a9c2532419c866529b91bfe37f87d119fe201249ac5a3149224d478a8ced130209d437f947b1e3234ac44c4f19900a21b444a8d2b8fa204d267fc86d112926061aa8cff1a5653841ed81451e121d543a887571e32056c983802b005a09ec10d822b06724c144c088930dde1fbca45947529ba3e9278cc04b04f60b7416f812b0b0a1f7278acd9b0afe51ea784d4d51129366e38487df0eaa1d4467e84cb19ff0114a594cfd809a26b2524d4710f0a29243ee827528f603c40994a498ada51ea2d1c5a3126a2044a3c4935a98a3caa2d1c99328e6) (ReplayFast.packedGroup 6 0x27a806c1fd052e1a040174ffd87ce0f7c6894ff985ae04aa7fad00d1ff23ff41578ff4a01b406c80682b52021406e15882bb2035565635482732b27011c10a557f84da55faac8c91912a5563e33b8762aa970a7caa5558d80c6326e3678234988b326c622558b87f21102ac4c1df1551561e3648234a88f0a3ca23555b9126556c44b55839b7611646da55718c8e1924ab895832ace56167a18dc2ab0755c432386491b2e3c4cac0c3ed1e0d55fe3648063046955f6262812aaaf71c6c3a25015a022406c11c9014aaf3011405155778c460c82abac10500aa01f29b6c39526d955c632495712ae70f9c1f283e11b2955c632386492ae23c3c1ef8da0aae3191c32483dd07c636caab7c6250c46191c3248419051a0eeaab6c925018d55ae1f68e1caad30f846b3556787de0fac6d1555d80ae55727a1c3e91e8502c6058828aaacb1c7c14555638f461ae4375556180b25572707c3e71c1d557e36186450c8e1c9c3e28792aa7b001ca9e555d8d7e088aaa2c0b12a89556e3ab88f4aab3016435e82229c27385c70a85371c25555e4f7895eaaab017c0804bc7978e358464a81e917c12f1eaaa81df03c62f1aaaaccbd03b63022987d30f0605081601d8204aaa7183443055518c121834052554f807a117497580c8aa9b00d493852e18d3655249708744aa9702bcaa25549807649c2aa3c4bd2605551638f8307261f4c3c145554180b25502aa1c3072666032aaa0c6bd2a7f0c1ca9ed31b044554ee057828aaa73181c49c553788f614f428c553587a2197aa99c1df03ca346a5cbcb99172e00baa98c809117622827ddc5e1115e0b7c4584fa79f4e3e8c29e8fba9f43153c2a185551f413e9e29b85491f4d54be29485312a5b04a42c6552b8bfe1ffc43c552988b2152c930552789821a9c0248474aa4b1a8c3558858aa4717bc29e864c827b04f4059802e87f705dc1fd81d6aa43150c3b59521114216e42df864d27be145aa90ca5914b6265c43185170b6e1932a8fc76b148620449e6551d8c0202340ab8196aa3705540dd55198bde15545285517a1c2454c15f91deaa2b012435384c108e5544e39686af058a1d8a712c6e10dbe389264dcbcd03c6326aa88c2c51491543e0aa85aca0bf543c8b3913f048e417aa87d50f0476094c835550fa11e08f48c7550d945e27daa85c6ad0d622262953cdff0dbe37d2831d06304a2091412e9054a0c74a9c12b823f20c54a9e9539056a1d7457c15d90eca1cf457415d90eaa19343248b990ff05624772864d50b21ce0abc864550b85760ad48ac52c58eb622526f7cded258a37bc7495509808a02928a3d509228e435c15390c4a28f0ab48a35509a20245d415291baaa0f541c15482bb2299541e86d82a32195526e2f8854f2935541611f824522a5540e3e28218a9e70f5ca74c86b112953665db86df1719358e0ef8d62a953008401189ae92ff1abc4bf8214a45b52a4916917b056e45b2916c2af056648b2a54d15523d60af48eb54a1974a52845c7854f170d52862aa8549173d2e965d98b8d0a7e2e92a4dc8c72909525e8788833220d520e46a8c84a8e7157c32c4c5398a651cc0f481df17d1519ea27870ea28f0afc8a352c7892e0e1a8f7c0eb070d470e40192c710f1442e8e191ef053e442a9b5d48310794a9e125913894931abc3d8497f8032006c4d74901949249c23f3c5fb2595184e30985510ab634d2309cbdb0a9e2f522d2c4c704ea1322075c37901d653dc4998c9881d753dca7994d9092e0dec07588b90b4a36445628ac3118e22f46c78d9310d6184c3f34753a54e2252309c751100622422d2c0eb117253cca6c837b0ea616945a288bd0c262d323a9c37b29e6536407588b9168622f45a48613880632122d2c5a529e6536424b837b2941169624b94f329b203ac1bc88bd0b4a100c9b594a88b4b03ac10dc8b9190903aea7994d929ee125c1b6890108a203ac58a8d7f26d6525a075c90108ae1144a7994d90be653dc24b837b02c224cc6c88ac303d22f9407589f513fe26e4967821b08c6361495985790ea604d46c4807308f614f4253421ba9ee0dec4998d9129e653642f9890102c2125c0f48be501d627d44ff92cf0dae27cc4e089f11392115c6c3863704363614a81809b26a63624a3a84d509e604d4095857f01a6526c6c7421ba9e6536449994f71b0e0dec6c885f3120205841aa836d03d22f9407589f513fe4b3c36b892d13e210a44e4897f29f618ec24985492566086c0a2818700e6126c4e78619026a04ac2b680d30a32362210dd30306da0deca7b94fb1586125c22883551886360496d8d9311ba169419c821b04f6023c0418a228b4b2b0c1ed94e881d70db41bd94f729f653cca6c84970b4a03ac6c394670c6e184ca8140eb9586114423684630376361407592a28b4b0db41bd94f729f62b0c22894f329b2125c0ac85a528ce118c6c283d712ca03ae04180eaa8cf361c31b864d0a92153ca3a8d8528ce363aa50d4a126d7069499a866701c210ec4b24901a9e653640f48900a06f20249b54901a9ee24044998be49203125c48085ad06f20db481b83d70d6e2604041806702554a2631b864ca06f0f5c1b6849729ee54140b0890110f21fbc2d68159028a53cca6c85f306f60d5481b880b2512291c431800f030e01cc35b8ac5158625940758d85293e27646c38d8f2a03))) (q (ReplayFast.packedGroup 6 0x21a43b593c4838f190426a847b094a26d44e489cf038e1462b28c63908b217e44c386df147e291437792b90b3e05fc2554937ac3e0f6449b564f877e0bdc21c564d8c06158c329564b8b9e194ab24c5cb0ca5591e07887910a5d59163b585390f7d590e5e481e1192d04ce2bf8132ac8313543b588a714ae29644ff892f132e28bc28b87c10f7e17042db848109061b8436e873b066a0ce441c932f8fc64cbc111563f85ea58f61df8438ac7718fc21489cf0c3658a2b1cc56b0ca6172c2e7852b0c5e0742b1bc639292558d637086df196936861ee83e11b4158ceb1981e103ca2f62b19cca903da2f12970c2bf25c155061229540a9a317a4a6849838bde260a1c8c5e90721039e2f480e6aacf0f94ab34fa7853e54ea7d0cfa11f4d58b60b881d0a99f1bfca675621917e58b2ad9c6472c4156be31a95b2aa071ac4ad753cf8d86540a482c5f9120907c60bb93ce808707c402143b3807a0eca1fac16b07e958c62fd85acac5f181c4c8562d90d20f84b14562b8ed653bc45256299012228ab13c97d0aaa27dc51787c28593164416456258a7a11ec28b45258c6602dc2924a1589aa2852af0c1b10c925782b11c4d52a6d58862c984530c1a20542f1552190d25482b0fc3d9037d3ca60d28f28ac3b0f5c35b961b90862b12b0cc12b2c2f026c2c156158a62160ab09c5f30bda2ea2a6ad53507ae1144a8786850ce65354402961191ca1122a6ac3d729aa070ab07c67b0ce61c4cae8870eac13025c38854d587ae19cc00d94d505324c1c3408029052e270aa6ac3d70d0200a4b049611052e583c22a868508a619eca2087610eae06fc3128631112623ac47294d508820b6416b8531026204ac04c8582ac131144a87801b0ce64ce41bc80970892110409a88b907fe100429988eb11ca0f6c59d884315a6582456e5611837e069416588431581583e00d867307a60b34167933906f2025c7fc8440a61b114422a930cac1b17ec43c55b988aa114c2b594f781e214aaa4dc45108a619ec33986030afa131c264809b0e1d2d762b995da955f1b7c896484388a21154421949b117223ac46a88e916ba5804adc87392a6a53dc55c8abb156e2a94ade880907da21a4478850511462abc299857314b21dacafc8a2f0f7953dea4d88eb29ed56e6a9a949b11d62d74b00960b11d2235445c83d7108656f40ef8bb717662ee45b685f910120fb443488a314aa295c37789ff2c162e740e181bf028a18c444b87ef29ba20d45d485a72b7156f655d8aa510d256f2b05c45108aa1422af5c6452bc92e2604e95f496bb1144a87949b11aa23ac45c83d710861a1433d95eb038606fca9a862529aa11041ed8b3b1712582c5b88bc3175a21a42f3863514a220441fc8b5cac170f6c59a96098be218d45a68b1b2c0f2024a454b8988a2115429995db0a0a04c40788b88abe715cc28255eba93623acaf98b3aa9370f5c42184512936543c3428673100a535aa6ac1912bd5526e1eb94d52935580e3f38804ab7b2ae455a8ab7154a2ab455d88c70be218dc2a7880907da2942a4dd49b2c06366454f94f783be2ceaa4dc3d729ee580c44a81bf0c4a068444987ef18820514421801b0d02164c01684530ce61d8caf8844506aa0f6c0ad87e70b4e56f455c8ab5156e2ab431b949b100e202c2f18341154556f60af81df176e2eccade85f92b7220fc51e8a47127a003cb02c1cb030e034c039812aac070f5c421801b0d0a00b433996010fce20140ad947cac03580454181db156944b63b580d9225958060ef81e314c157fe3ab8f08abfb18c444a54f787ae11141fc83d71432210ca7b8386abf70cfc50055f995721b7c55555f78c6e526aa6cd4d9176557462bf95da9403418cae88a01227e093c83555f588a2114c30584cc90872394228952b0036164c0168453004607141eb844906e20df40bd815b037a1894318889310a2210c2f155f383c629d2af8c3d5089157be2bc945eabdb08048a382bd2a0d57ae2c9845306de062441285e2abd30fe422255e786f61122ae4c8212b91579622a85932bc706acaf0c8710c652e56299945b28be2e265ca85370a922e225cacb950a7a2e1aa2fc45108aa517aa87c6012a1d577e43586472bbb11542c981a50c65576e22884530132182c26455d9abb2232c4628bc2abb32e0c45e8b84abaf114422a87550a11575686f90f505424352ae9c45508a6512aae8d06320fa456411e9186a8b71144229945aab87570c466868b2b7a2c8c620868b118222e4228801b005a0f5cadd8bc32a56056cae7c37d089157360f18ae0ab9718342c98453103257260b785e2ab8f077c55c55c583c629eaae1cb3b0d1557061f98444ab7f0f5c22455bd9192231c45d8bb916fa56ee2009482ab73209c22884530dae1b84a6c84cd01362ba2adbcba3172611645d740e581ca138c29555b591ae4faaad9c5e70c9956c63b286d70fad56be2d484748e031be438055ad8c0e2622ad5cc391d9a07846c9443f887e4b6aa34ccd303b63072967c5f928d24b3aad4c2dd04ed569e1f783ed1ca156960f18bd0ab471dfc3bd868aab43089c1a75589ab122b2aacbc01b2b2d13062608504ab3f22ec6f0559bab362fe2acecc5907d23122acdc1e9195d56660f18c14ab2f1b54345553f85be09fa1ddc1ff03fa0eea4fdc0592a7d07ce0f989faa03708a4038501180c6) (q (ReplayFast.packedGroup 6 0x44be24582c887874b743194397872e209c8f7839718820f5c0ac841b026613a41b683c32422084475b946f1c921cfc916843d23f64924157917e87870db41eb815102b24cec1e182cb03fa0fe422288891086209c4b280e90256511c04293cf1c4a49640e4912e87870db41eb8795104e5a14af4815926760f5c21e8889078645f474883ed1cc545f60ac933b037e270c0d48e598e5a0a5a1e1d17d23da48bc92c82af28890e5e620841b02660e5cb5b8cf107ae05641e1921104223adc9008e58878758741eb815102b25b8467883c3242a474c91282b71c910f0e0ac89090786510e0419442a4230f5cb0f82cf0c625b6444b52018e7e48448e882af22d10f0e4b281fd13862c121cbc3d708922224b5b8cf1083a48549008eb71dfe33a4752839707855ba60fc81fd05955b9e2fe8878a8df0fb477f4e5999a63a44a378e589e5b5b9c1f683e91e595b9e7b483ef1e1534068298d00ada32354a744fab8dbe49a2702c8891f565b4267cccf906ce0d7c70256e58dc2388a4eac9d5130d5b8e3ca86e1254d4d9e25d93668a43148431956e1859e5a5c0fc94c9005d33e665d835d19f15b7e6a38cc32cf234c2aced59d07da0fbc61d56dd9a8e116469850538302061482956db83b6302ab63c22904fd5ace61982ff1bf933c66788ce898df152c637548783b632fa899c821116942462e4863298df154c6374fab8d561ab42d94d01a26605fc8484cf186be3a925e6c1db180d2d662f585f51f552a8624584ce93f314dc9444133829204cc19388272d8d1d4e3579306826731040a4875303be27e4a9a8bcd07ae5afc5518aa10be2209c963838702b25acc4b28d01290203a40998cf093f35b5c0a448dd8a6604d23a9cce902923104a9a89f9104e23741eb83fd2d7e51044358b5b16b21d4c96349f993f2521ab6cc6b3267127e64fc8f0b2daf0fe4b02c8e9190927e60af85f9028a068c1eb96bf06aa5b5c4fc8f2d07f25812b6bc3db2c0b23a422249f990d258a452b8a5b125a0a24b02490793f2241ab6ad1bf235a0abc8a756d3891e14c2b68c9f908e616cab59c8e92d665102a35d46b11295b3e3c280f10a595b36322848705915b2e05a82ecad9303f401756c7a3de5afab62c3d303855b0e1e982cead8307a45f256bf87ae2862b59c86b0ea533c631b8cf12d6633ca5e6c1e3179940de1f69036a88f0bb4a2382eaa72b034c9ca49ab86aa26aa5e6c1df17995af69988894acbb1594b2e4149829224cc76456bb81de12fa0a4c1491d915ae6a329272a7ab13349ea84ca81cb121c07256b590125ad294fc54908b24a7c3264907a60616ca0a4c149120e0dbcb5bc3d72b155ad62a48a50920f363c77d884303c656eca9a83d7186a5ad40e18145029e05540a98191031a241c78196970be218dc2748809167a3ae4753802f07d221a42458a510a6659aab5ac3d7188205140aa8153120e2cfc0b681bf167a4a8a483ced727fa3bd226cc54918e111fe300839c88fb021426744698bfa11a20a4d6b51b1d051e2cf8149028e294c4ee859d09ae136423f847d0fe61fc448356b599d6077c77d56b38a925ac61f6948aad5f05549bc8a27032d0f3e0d583cf037d5ab61b28ce0ad571b7ca0d55738dbe1b846004f0f87c60f7c7874da1aae636846d956a985f60bd46f65295a52a20f2b53c2fd05ee37b2b52c15102b200ba39ec73d0e76279ab51c5f906ca20f2b50c41326c513e62a980c30e7e13e43e189c5938a28cab4fc8d326795a7626a969b88f6594a8ffd21123620e4c8ff5699901620247895697835206fab4ac2970cde4c1ab49c4530b26178a67bc0250b2e33dab48cdbf03b6318ab47c73f0f7d5a366e18d232d17076c63356898cea19f438694fcad0f18dc4be568584321a8cac75379aa1e18049bc839ca7af173c9eb568384e212ec02856819752079456952858b9a17844109284a65b1e0cb3388d126594ca62e6932880e305b4038501b8916406a387c6750cfa33f438752738c16026493994108e1f1c3ca3c567f9b0a59f60f28ed4acf729243d886b3112159e622c86e524c959de76b876b1da159d60d484e3017907fe0ff81fb069d59ce3188881037959c62e9859506460d3ab37c631110206fa859c5cb216510b6216842b08664792216d1d5085a485ab36d66d0856108c21991d6acdb59b48e5842d241159b6212841f2391583e1f383e11b0157d604c960f2be936861ef8da0acd7133c26486a713594cb63ee87db0d464cb25d3c155174e2ea41e0566996762cdc1e0566790d61e0c46888aeaccb182c0cb8199013a0e0ab30d66103c2598e0f68d8cacc330cc0f28be4a10b182ca878155097a065a640c5530a9e14e46404a538b1e18e44f0483f8ed620dc3e085b714a628a241bc80921090e3e1c784a48b7320dc2dc883eacbf152c36f8390acbb1e14a0c565b88525882b2cc8092caf1dac453899b1e915476a87839d2a3a4de29c0c16f012e0dcc0ce5365882620840b7837326c941160b68089032d37160f08c8693d705549c0839c8ecf320c0f08dda8d7737140f08c6c873b055447c4337901217ac41c87f1066e0ce41ce8334889f102c822439d901218fc2c785eb0c7226cc41e8839089e1aec02e869110d218fc370822312b2279c39d876709ae27ac1ce89e0aca3152cb2854298cde50a2b2ac0f1272b159c9ca56539012) (ReplayFast.packedGroup 6 0x3cf41f38f689c4b0f7c1f68f989a1707746864cf9826a148c0954c8182e644ba637cec700b70774674400f801e58bc02d4c059df23b4c75a85f524b12ce60dc82348db719ec34288252d2519f633a867d0e19138e339867b0e19135e22a84e307810c4601486330fda139438141f7835218ac0b781ff2d2628941e0405baa6a003c620815518de30141eb95bb0c8251fc7968eff08920d541bc8eb71bfa068c434962914aa295c52d898d13fe24bc14481f71902124c7798b391d4a163c2f58a5302ce0cd4988883d09aa135c4d981cb06221fcc36d805a990351fc5ac883d0dca3b52637c00f180a0dbc635c3d728a93016a9a88d5001e30141bc8355083623a40a48dfd0dc231040aa8eff1d6e49642f58ef2980b003c60283d711d2106c0a4881d188205140398c6b01125a5cb344c05980a003c1eb8c41083623a40a484e9104e06fc0d48c812542389438a8c6f026a04ac679c0f10b0531be2c68c6f2d6647ca602cc4107ae003c0df81a9180a021cb344c05801e31041eb81bf035232049508c04990305b4b344c05801e0f5c0df81a911aa110462083db02a6053c20d88e90292209cb448843254653246024c6b9de6597c76a4c05805e4f5c114819d0b9601c406980fd19023bfcb2c8eea979b5a5c1e0481d8c0227aa1a4c35106922074191413381324e6a007c4e9104e003c0998bcd0f2a30141eb899111d617342f286030cae519c2998d0b07fa510443587ef112a22bc39c876518da58d438a87bd145a27fc2dc883519f2202c6358cf29a1713a41eb88eb1322180ca3385e50f2a209c71796350e2a5b7ca228355291a49646858c6b1a0938be24b944498db125c22444f985f213e2626c0792149211622c854b0dbe17ac32081a310d258a452a8a5714b2296c52989b9145e0a2426984a5095611e42e08845039530165e684e9104e30141eb899111d6180ca33944506aa125ca4680a7245e076c41387950e2a17e4ab9926518da314492c8459189931b6b5b952f18e931466368c511c4f1b7c92c4e238dc220da710c4bd09760a0465cc04f27c9301695b85f9179a1e54274882707ae23aca228a710cae11147938355092e523429983db0e2a48bc65c858f0c7231ac60286e11db649647574c058c82382c7108c051c4d32e641387950e2a17e465c8fb11e8e388c67fc6e124b132e60af86df207232e40af85f90c82202492c8cff1e4132e636f85f91c5e3f3403d8f1507f25222635c6df257d29c6538847097fb06040c2965e979f11c4237930300921a9c1404bcd89d2209c5e68c6b07ae26444759445088a17342f2860306aa125ca4683db28ce2f3c6a18bfd1a592f3e27494670cae51c45e7886b112a1f244574bcf814e190465c948f179e5b1c6828d291f6e349ab63c6e500f24964854968588b2342a5e7cbcf28de2f4aa47cbdf2dba34c403c90a89973190465d8cb31972330c7dbc58f0c723012635c4e9104e2bc495b8d431a5a0f5c475944528ce125c5feccbf0e2a59e25e6c4e9104e511424b8fb707ae2644475948d0c061114053946707b648bc24b8355104e523c5e694710e2a5b6c0ed952f18e12f3640485f90c822f340ed8bfd0b1e18e4b428c4d18d630160d1886909aa2794b144bfd98a251bc6364bcd82be2f340ed858f0c8230046028bfd09aa11ec0d1886914a6240aa47d6b7291e5a140ed8c74ad6f076c607568588b201ec854552f8dca01ec85a4fb7a88a125c1aa84e9104e2bc495b83d711d65234a33922f1f6e209c38a85f91bfe3d84b3c8ed69ec33d847d6946f8dca49627dbc8270e2a38e47db96791fb9519ea85846e828f21a41f6962914aa295c3778146a88b0f5c4758448a4b3202443483ed25cd0cde18c94668267523400783370dfe106c09992591d6e202424b835510d20fb4b148a5713fe20f43708dfca4b30cdc0079259104e510e1fc92c6a4b3520c77f522f87fa4b1a916c04b2671484639f87c2866f0cdc6744cf1898a1c520fbc1f503ee0e8a19bc00f083604cc1eb844911aa11041ed815f2a6a562c6788eff1d4a3bcc75b92db14aa295c52d89ff125e0cda8ffc04b0ea545f63518280801f53c40074e05827e0c8a007c00f29690e5e411881d2519003ea9a8e05001e2cdc1eb94e11086259441394c9070d003e1eb94e11c0a0d541cb87ef2882106c09984e906da003c9088899112e084421e88651d6e51bc9168cd31d2237b42fc85b5901216d4b14400f86da0f5ca70835528821ce499d81c3028a45f449b875d059610f40fe884312ca08c407482ed026204ac3b2853300e602142398e2510f21ef42f28a33145a003c4ff91ed107a20246a6517d87ae53843ca8b3b22fa259400e83f9046203a417682e50e4e0a5a8bec6750d061d8a702ce0529692a0655981db15013816a4684e9072e1fbc1eb94e12c3a110420d81330f2a3814b0f862f0c62225c3ae917d059607e4a699338a2fb53840fe896501d20b64095813100ca0214a9785829c0b0f5ca70961d1c0a07e4108930712ca020c35496c69c0b13a41cb87ef07ae1124a708e052c3a106c09996b719e2107459b8965003a510c724873f22fa225c75b91ff244b21bc14b45b58dc216d2702ce052ce6225a1cbd4f1072d48560d48296944f12f45138472a4031cfc17c80c321d10e5ea4695bb072e52d28f6c5f902be061a8e9c3d70881))))) (q (q (q (ReplayFast.packedGroup 6 0x13d2508c4d52d8d0e7670586e11e9505961ce81e102c916762f586390b39275e9b28dfc934b208c9aa45a3882622c21cec39d18651456356846e89eb17d44eb439d98de030400784e9104e05941ce860b0132168cafa8a1124e605140a98b371bfa3bccb7c83630b1e17ac31c8eeb09ea3a941c1880b07c6059c59f8a1f0bc205b43f792a31642587ca9a8efb1c92145475b44f58182209c274800f073a168c93980991422182c0a996f91dd605946fe8363166e053c323816f104242a472482ef09ea58f4b7044f59de618e42f5814509d226844d286ef145e16843f78b2109ea3bea590c86b11a22c8445787c5112128460aa92728b4703041ce80990c16059400784e9104e519459b8ea510160d6c1f1816709363bcc2c785eb0b46054cb7c8eeb14223becb708b3b166e14547db8e488a2b068c29c86412c9e0bdc4cf89a5127a273c51781cb0a2a5a3a508c7091641168ea328ea502ce0f8c04c929326e628447248eb71df6068cb27899f127a168c0e5449b8c160554106904509352c864358b20a1530f64b0f96970c5600fc2f144f58dc214e4908449baa1e114427a439d82ca21ac060839d028a05545ac8ed51de6116431c859f0dde28fc24d8dfd06c61b9441e85bf2386039a24dc0c1073a0554779863916b2051476a84590b3e1bbc51f89d30b1e13a40a9847102ca190404b93651d4a202c1ad8167107a261c4e78efb093623448544cfd87b23f321cec165018259fc41384e9001e03041ce8b5926e64a4c0b2886b1daa4a147248eb71de6116467e853b1bfa1b94177963d134627fc4dc883d0b7e12948e1c54b0a6a3bec77588d125a933f6752966710163bec36f854b27910e76942950f26f2114400c839c964315fc46884cb19fa002c3a88890873b21ac300839d13d6470c3fd8b20ac7b0f7cb1e4c6f82ca31bc619546f86c60efc984c2ef261131be060800f09d231bca37860b01325bdc0a98eff1de6163c31c96f91dd613544f296e0adf3121c2b3966aadef4a4c9b98e251dfe50441aa88271422392475b8efb2deb5884a49c21d2c9d51be0608c6f16b23bfca3781451de63b5431c949313a610a4b1096e1aa6a3adaa37c0c128de59fe1aa836327e237f2a37c0c126e631bc77f8b591de63b5475b946f0b1e18e492c89e5012e1b7c26a8efb28ee3baaa37ced51d6e51bc6fe4c6f838a543c3008155073a11449b987ef166e3bfca8d8eb71012069c0d496211436295c0cb819513fe4f5c1aa8839041a17d4b3f4a11a4e61c245084a2b877a10e229dc37327e113d6951951a82cb003c763416382de5aba060c00f18de28ac0f096e0817f239c2b4939e802318e42f5858f0a761354320847b08b250ac4e589cd13821bbc4ee84f52926058c0b280c1017e0042b76c4d313c121161f68844add754d46814a2b801e31bc51596eaa7834b5c4904a2b828e28ac9e08bca93cb19040d189e4a783051c95b935d2dda21ac46989890fce195c2e685e50a6622bc3b28ce127821b7c67284d508f6145c4e689b9094a116467353c19a7a350c26a847b0c72116428b8a1513961ce437793c111215bb60a396ed1a515bce17b968eaddb051ca9a96ed0a96339466e969d19dd5bc6113827a9457051c5158bcaaddf234c43589890b9a1e444575039828a524a6a3c8e728e128ae0a396ed0ad64adc51583d11a8e10cc21596ad0a96476a6a3d373028a0f3c0a396ed1e4e234c95b948f120a40e436f854b262a351c668880927931cfc17b9294a073051c694d2b719c128ae0a38cdd028e5bb495b8d2908665ab42b586530b963c9c46992b7291e2414078852f0a561d943179039145228ac21496211a8e5b7431c93c89a53068c0a396ed0ad6194c2e58f2711a64adca4786411a523c9c46992b7291e241436f94f7a4b233ba694cd291a62163c31c89e509a653dab76d35d19d55bae0078c6f2dc3051c66f46598c06158c32c53138aa60364b2b49d78b3a275c37792b9147e4c4a39ac73509cd5b7e4dc84a4adb71d94a7256c78a761462a15c54d09aa50aab5ec5fb11f100fe229803ead6f0d7c74d56698c06262298ac6390dbe524c07386ef0b7e28fc4c34147aa6a07740a34f47a60a3d1a590c7e9115d2c767218e470dbe152c4c384592629051e0a38eac945b202495b935d1e6a194c79f856b130e3ce451e89c91485051e516835f1d365a845908b1d1d9a21a41f681db2c5230a452c92b726ba265c75f8ec91486051c761948f1d8928b6b3496b310d6234c2fc92b702963c9c96586570b9a14cc45787651d925adc76184d5145a1b7c75f56b78e721cfc44a83d91c8159a6b3496b383b630a2b44c331122959a695b8ebf26ba3b242fc86df2a5f496476654e59042104c45b54619042104ca3044f78aa6030c39f84f6828f116431c858f0346057c2fc86411012051a2ddc5bb13c1534e41088aea25f05cc410912e937b26f4254548f8ad60822498c29b22f1052e46d899280230044498814aa913202c1ad8838a8ff1a8c38653e589aa294a105c1f300ae082a9c1c86b11a25af4b33531190061d7444b52bf83ba3b1a917c86b2cce23449988890a0731b7c2a587c098df003c6374fcd90d6234419049e590d22794b104fb787b2534a7d8c41321193d1e44a88930ff64a32516c7bd270628b42df94e49d6b265c4eb45b98b724a2c3de4e259c4a) (q (ReplayFast.packedGroup 6 0x209c38a94852b024f649115581904e0e2aa42c4930dbe1b945eb8147197d4fee2b093faa8275a1468353d986c60d946584d299a524f6495b95390c96003c76753ff86b63a729fcc7910b054fd6095813501a614cc28c53d99a5259f40f2800f0132527c7704f0f87ce3c3a9e4d50d0f8134a60ee8d2900b534960078d24a62b26242e6969ea627090caae405b83ca016a960c6e105fa1f0295dc4872c8d4ae602596d8a4e70f64b4b51c391a221ac834495181e21e144a850a9a57227da81cc355107940063ac82ce9fbb181c2c086529f6f11ec29a84a69f5b01a411a4fa38d5a1aac43c4f619d7e37cc6e28e9a9da7034c8004eb5801e3dfa751c5f906be202c7904a4d8ac22932716c6df0dca3862711c0970269387e31781be9c2b1ce4aea82ad05724682230c06b08c111f601f847c9c23152c98a4dff826204d4071805f005d37162fa93f49a4f4fe42824cff8aee0822643c5790261320e26d85610a0d32062aa92c085f70becb5496a71815167622c859d18ff14d49ff4c6f9dce3146ad58eff2a7233ba603c4632a1d3016a8d860102aa543c0d481a708da00bc50d941297f709d409a4bd797ae3e8c3728e2a97af1b8436f8e1e9697157cb2493769653157c3294b258c0e194a590c20d19025a9251cc5f1290927ae3c194e493cb163c4058167164127463e089d10a391d9e3b385470ab2349a3b3cbd30a7e2f5a27ac57f0fbd059623c93d88183152c27a401186b60d9466d400f8182059430390b113d61aec008800f1d891aee00880c102ca181c3298533216231bcad68a3913d61aec2b58ef51df23b4ca178ee88d7713a406081650c0e42c432980110ece279451c89eb2b5a31bc0e286ba947303040b2860721624adc51c950f02aa083422893cb208a4a8c58ec1e114e528e60b292b7002228e24f2c35506b63a8ca87815513ca287a516c3df07c63a6250fd50f26f20554024819493cb12f40ca4767802203040b2860709d205bc4f296af143e03040b295ad09d2181c0b789e52d5e31bc00881c5145a4e0435dc7672a6a1aec2fa81e118a2321a516c0c102ca56b4274860702de2794b578c6f00222c74516953518092c76ad68fdd1c5a3eb42fa95351ec1287e50f9381147307846184a2d8dbe5b924f2c0c102de31bc00881650c0e194c29992b72c9a51948428a1f145a07846038c7f13ca320a516c0c102ca56b40088dc4943f0d8c6fd484587de5602008c011143e03040b286070ca6003c5168c6f14723b247668e9b1d7e0fbca9a951f1d5a3b0c2b58845185128e60b2964d256e003c50f8c6f002228b4b4c8a3918523b2474d8ec307de4c4a516c011018205943038653001e05bc5168355033206740a28073163a15f42c08b24963b03040b2816f0c0e28b41aa819d00e606640a28011001e31bc58e8b259d7e597c7644b1d98de05940088a1f001e59347668ec92a6a3b0c5928c28945b00442f580c102ca181c3298533001e28e458e857d27021604594814526e628b45a58ec8963b28e4060816f002217ac0b286070ca614cc858800f11ce2c74594814526e606641b98ec91d5a2d2e92c8b478dc21b7c7084b298bd63b2498a8ebe963b003c0b280c12162004451c88e70bd65934a3295351d922c745928bff19fe312a592c80926260fb47564b1d9e7233fc70a4a398022287c0078ecc8b3b3ad42ce49e589aa0bf4370883e905707846484011943e03040b286070ca614cc4f2836306b628e4008882b1d3a2c742b585811d4250bc7534b1d93ca0d6c50f8363147220ac74e80c102ca181c3298011216213a44738c250b0e3a9c42295351d3120ae06081650c0e194c50f89e506c60d6c51c80110a6620ac2b593810b0237e46ff942f1be920ae060816513ca0d54303816f033a01cc0cc8145143e0d8c1ad8a392162239c705965f03c230aa008c3550a66181c0be8e031d563b6c5a38b4b270205bc61c8199033a0514039965f07223c0c415856900223bc251cc16501824adc855964d147220241f38b1d28ca309475393131d412c766fc8bfb262637fa51cce0328ca3aaa4f2c5eb0182059430386530a66388c7db857d0ad6160451c903913ca50bc36f931524b205149b98eb293cb03040b28e230c0e194c7db857d0ad6160451c903907ce202431c85eb0b32163c2998b29164a3a74768967709aa229c4f28a571d5e59044ff89b9079e0bdc58e503987ce202431c85eb0b1e3b5c7538eed02ce135423d89e52c763ae44e9903926e528e60608165143e181c3298fb70b0215ac2be8e230bd6163c3208f031db61b7c51c8eab1de205744058b209f6f17ac06081650c0e194c29990b1238642a44738e0b03c23eda8e1ca1f0c72163c0b2800f2c9a470c0f08c2f09aa2794a9a8c26a3870714ad550a9943e3d2e0f08c389c47287c2f580c102ca181c329853302de388c2be856b270216047a596e3147220241f39259107a28f421488a70ed654d47594a398c0e194c2be85eb0a663b6c5a48b4d14713d2e2f58ed71e063bb46ff8459101211ec37284a5257620f2711ca1f0bd603040b286070ca614cc7a581e11872388c7dbcc2b0dbe4c5492c814526e6309a711c6070ca614cca32964d17f630bc17e8e229e9731bc705c1e1186931be060816511ce42c2590c47b1e4128e698a81451471287e0b295ad018113d631c84590dbe) (ReplayFast.packedGroup 6 0x5542f083552cce3204a7b49ab943e26ac23f416393d6180432581650926058a0b2c05b02ca31ba4e0c76b279a4a1a0cfc19f039505960b2805b0e1e3b0431b882713d627049a8935300b65a642f894f70a9e2d447665353813215fc711860b070649d40ce85df2cd60134264535180b63b044e089eb0132182c0b7819702a65be431b85f100b63b3476188090a6e2d46a9a96b11d59270602d89eb163e126a387c05b1d7d0c462998e2282cb016c637805b13d6059404c8ebe82cb016c76089eb00b64e6c387936116a23afc4f5860b0c6e17c4435864700b61904a7b854f0c9a27c44f989f50dde27fc4e081451d36059c4058ec529ba059458f8b230fde1b5ca9a8153029e20f418e8355274606742ea816d27ae4a8c18841658b1e167c0b289ce938317c431b854f0c9a27d44ff89f3138227ac02d882727e259941aa8e9b101620f436b947908ae27ac30585f1101620f436b935300b64a4c9a88e4096a3016c4f5939b0e1e4d8475f89eb02aa27ac300805b27e223e41aa87ef29ee57dc4058b5109354d86a328ebe8e1f4e6c4f5805b104e4f841c196771d7e2cfc0b685d5104e065438795f50c1621ac323815326c24a8c31980b7025559de4f5882727c259461c1963d82aa06529f0d39b13d6016c0b793e11d7e2cfc1aa805b29ee17c431b854f0c9a27d44ff89f11392209c4f5860b24ea016c6f986e102a620f4b7c85bf1d864fd626a93f4a737016c9cd8ebea7c327ac413860102aa49d23a1c8fd0e854eae4348f5aa74717349f05039939a26e47db4f8f80e616fc81c81949ee700349d1802e9da71b849684eb58a9e5ac274fc457028a167a203c86b11a2101a694c573013623dc23187fb09961bec9d5870297fb2ff4b284cfb8a96290c3b584d508f627349e2861b13b927ae74f89eb19f658f4a9a805b02be17e4b3e92b70aee24e410485cb1d7e19047668ead1d8a20240d183ed10d2163cb148a5714b62774144847b03963b4c7614cfb80b633ec6918d171012003c31b854f0be25ac4b754cfb80b633ec0a38ec093d73a7c4f5805b1a5254d475a8d231a3e340c9ae8579132a0fb44348d1d026a04c426984db2c52026c0698d1914b234544cb95369d6b54d402d864102be17e4b3e935d256e15dc49c8f9d1e7e3dcc10485cb1012068c1f688691f1e58a42c78a5714b62774144847b03963b4c7c34d299d6a34a2b1ec05b19bd3ad602d8eb49d3f59dcb1e8e9eacfb016c713567780b634a4325800f1d8133ee02d8cfaa6a33b0476186370e7e4d42b23c98d074154be29e8f8684fb19f413e49ad8d5a26b2a7bc1491efd4b56468886b25a90eee0d583ba93d727ac02d9377104e0e2c3ca8e9f0c964adc00794f711a63b0449c95350bca37cc37093772a5e3ab2a7bc8270e2a36645eb92229d3f016c74f521185e6484275ac64b26ba3ad27a1c8451e863c4a4f5c05b26ee27acb2394f726ba4adc68f8e191f3a3dcc2fc86e52a6a496479f564780b659060ef8cdea9ef016c763537799be0d9c6f95369a56e59024f5c05b13d63a7e66f8e2783be3b1a694c05b19be33ee0ef8c6f801e3df24f5c05b0c964d744698d991d69275e22c8b9c8d770b5c16544338ad64da2215c31928fe4a44448439f86b60d9467d405b93d6016c04b817d26ee08dc6948493038a0794007839f06aa0d6c21993f1085605540a9953927f63a9477d8eeb0dbe11ec29f89d718de1dac09580d313a10e7ea9a81e5001e27ac02d817d26ee08dc69485f5038a1aec637839f2a723bec7138eb6873f17d477186df073d1aee249886b2b5a3bec35d8eb7290a0f7c724964f134627fc4c3880b13ae3a92215cee11d3e108e3039380873f3ac492c8ee680b74ddc694805b06aa0d6c215842303ca07744f5800f29ee336c6718ce919de24e4a9a85cd0b9e33740d1962110d229544c6839f061e5682b20c577037e18bc69354f7801e590202dc1dd00b654d467586df0bea53dc66e405bac8e58f402d56498a12540e0269502ac8f079400781dd19c559066748ce32c7b234c6cc537783ca27ac9bb935d0d7656ae2bc8e22a6ef4d7402d4ffd933a257a35dc6bb1dc1383e0b784189a130f7c70749eb93d634240f28dfd2a72003c6fb4f53801e38a24f5d5351ffa27ac7a98d08a5cf11640e34f5383ca0d8c69486e50bea003c973880907ce496441e8a3d0852229c75b95390c0e3d4c329876b0ad63d3a973c1e5001e4b9ca9c8ee6a5cf079477f4ffdaa6a4d744f583631a521b942fa81e51ffa496477f4ffda6ba3ada7adc80925cd27aea9a89eb1a52124c413871503ca3424ad683630dca3d6c1c18efb05fa473a7adcd0903ca34a424988270e2a56b443586e510423d6c9bb8ffcab03012c1085485ac3e4a4c1ec87610c5e054c44b95030a114dde17e86e5082647a27fed5ad1df53d6e0f283db07be10940e488b71eca1e443b28f5b08f614fc4e849eb91a221ac1b18d290dca124c4138ffd244627ac1c14ffd91a221ac18c87130ea21a944484d099a5217d424994852b024d740ee8d09197e330cb1a953519664f6492c4d0983ba34a4ac094852a6a0d8c372935d0c9617d47fe800f19de202492c883d1a1e341c51e89390aee10a42e588a70eca1dac9bb8d08ab03521469485f503ba07946a68cbd2a6a1b941b192591a195216694805b26ba234c6cc88d30926))) (q (ReplayFast.packedGroup 6 0x72621489c90ed64e9c0e49352ae1f06949f781baae1b272c9adc6ef26b55c2e0d2885aa8430664a108194aa3b180424d8c052a395c260aa936eae0f055462156578a72595ab82c86b0a4a22bab21d64303ce07745f15703847a093c8c45701acc2360c61481e31d8d58ce6748bcb03da337a9ead6fb27aa1632ad2d633193e569468e56ffa13a128491c56fd89121332b7dc6090c0a1632b7bc4e10a614b4696896f7118623347f256f79fc223147f34f959fc63e7445e8f949fc722fc46488cb1fc54b469688f96938314e44e056598a7259621e4c3f307915bae3b593a6adcb18dc9b55591ab22010a9b5c5f126d5009e0148027003a549a58bd33b059a084241ac80910163aaa112c5f10dbe25f41128834962b2c5c58a93f6adc7011c10b55bf87fe4c5a953c0eb2b7d47e6b7192a70dca3b5a3d0d6e523f21e848fb56e58f521e8c934535ba6b654bab70c1a302ce0fa40e556dd80aa00cc082807ea2eb1aec025933b05ae0b3215dc2bb22e95b2eb658296adb7593438a4e2d832a06740a985d50bb605b471656c983c62b62b63c3d71172573aaeec6492bb95ade1eb95cead57054c0e156a98e2a37bc8f453a7939210a49d348398bf20d9441c443b86de3592199d31726fe10ec19946fd902e204c34582c70df95a7e3c0886b2b695a66306885cad0b0944aa440cb815a032aa8bc05904454f36031826501490af68a89167048a44ea0eac1a503a90aee15e82bb055e0ac488042bb857a43a415d9516857b0af415f82b321c145d68ba93cd21820b04a8b53cd856e4f328bad15b21960ad48ba567f90d6234c449401188360044940567d90220ce2b3bc1a52c3d0f261e48440acd718f431b940eacbb20444628a50aca321ac4484d39adba34e2b24c41b117e058a8f7d1ef07094e9e28e851b0b7e4e9ab1cc0ef2c71591e1b78b3eac6f128422e562d858a1d4a9c3c581270d07fe0b7881903fd57de3b083d9112d07fe1bb81feab431d1c8e147d58ae21c143aa87d4a58f2384331501ba58e0e12787c08b203536867878da096b317c45ac552f8bd258da822c60b208906b60d6962ca83717d4a0d542f8a7250ba9f4c54727d1277e29f89deaa332304a8c493f8a8224faa93d4e112c94e662f4939886d714d41b5552191825482a7bc6f710b152162df88a891ef1ffc47b53ad8b964eb2a3cc37128a951de63288cd191d517ea2f88c5119a3242a2fcc671182318aa25c1550b5d1ac6a93804908ea1ac442f541986ea217a9f0c2cd26760b2a9e6c2b921894ea640b8860a74700b400d815aa7371aa43fb53618dee218288cc90923fe225a85ed0bd023244629a9c8a70b7e58aa9a8c8d7102a49f442c870707014c660478498a5a33e7c4608f9aa577354c4608d4e8dfb1bf40da50a9ad6e337a7c7c36519c53dee2b392ba81cb159c0724f798c164c927b7c59326313d8615491ac9c5b4a8c3194c818dbe1ef226dc5090a16136c2c54c6fa29e45fc15690ce96a305bc1b995a0948f19cc34288048b5b136c2964071845201c2263c709098d11b623685ac947f136cb2e49eb814e1c5450049e581ee5b224e8c9f1251125ee17c968e8abb136c2ae9418921f0fe41b6844290f7513c3eb453b8c5a141c2b886310c5a59240e044958d1621ec4bd427d8ada512a0b1c9eb00b6058c13e95391d8d09f629d89eb04fa020404684a502c6016c24a890f012e38b4249808d00e617d49fd8a471d8a3b0cad790a92555243e24985790eaa2654a2f850b09be11d433a83c0892b27ac13e8081011a016c0dd8b1f16464a8a13ec9eb02c654e402d8ec704fa27ac02d8153029e243a13ec49513d64fc41aa853b04fa28fc252816300b627444f285610269279636f85f50c823a6c76189e51d89243e58f890e93a3016c764453b82c627ac02d950f08a22c7c602427d892a27ac29d8827147e1294249837304fa016c0a9814f121f2c8c5094495947e12942fa89eb00b6209c3208e2d121e0e0c0ca814513a23a6c6f9816710164b4424a8ec4948f1554a9749d1904e5942487c05b13d6129451f81350a6637cc0b185611c5a124c5238e41121e054c0ca940306aa04ac06985f51d923b0c179847b106e2744b6d8ecc948f587c3189484921f04ac02d84a5147e124c413871513d6243c0a78b1f164652c2487c9eb00b6209c93a81bb2526500c48781a7042228040fd8069164600ba51fc1630af204d2509d4b10255125631a858f147a28fc52389cf0dde218c2cf84952b5d26ae36f96268e1f591c52a44a582c61c3c4f58099293d059607183c082c727ac02d864102c612940b285f513563df47bd86072b5a4d74329858f1f063dfc299856b10123de423d876b2d564ea20b2c16300b6059495b800f1edd12960b189eb00b612924d5c163001d12963008ec71d8256b49ae92b704123b347648ebf0a6615aca178ec282c712940b1864b02ca124c2f889eb00b619047608ec51d36152431b858f27fa059c405864d028a27c44fa89cf13fe11ec7b08ec3012e4fc41aa898728ee3b22252c1630c9605944f5805b0be23b0476285490c6e4ff422c864d028a27d429d89ff137237cc37284a51f1e12aa0b1c05b1d82058c4f5864b02ca124c2f8805b0a9218dc32689f513fe284cb4c89aa942717c431b864b02ca152432689eb00b6058c4fa84930be2192c4138a13143e) (q (ReplayFast.packedGroup 6 0x10a40f68ec30d3e0fd47508eb3102221a496d88a9117222f43b287d51ddd100ebc8936f16622cbc9f78c2f08064c5a2abc14f02a64e3cb8f40f9a6de5e4498b80f916622cbc9f78c2f0aae3bc4201c403068d155ebc880f926de2cc459793ef185e155c0aa8ee90c6a17bc98b83db03da3b0c503c69f07ea3a84759881110d2294445e96c71ddd03e69b7814f02a605ac25f8a0701f22314adf8b1f164f2c8c9fb4a2b87ae3ab207cd76326de2d345a493ef187256fc07c4a078a7a4dbc0aa814f02a605ac25f8a072b5e2cd459993f6940f4c5c0b584bf26de054c0a79763140e034c4f889c92a6e185430e853d0bde0f6c20d8a0d0ac62c54b2e8b4c940f034c4f889c92a6e185430e853d0bde0f6c1ff8b230ac5268e40a909e8ac728349fb8b151692597458f439396562c9c2a2970f18550d1e0f68ec2866705543008332837b231445f8efc81f307b476640f3ab5a2c941a38b4d169203cc778855f0ac65c2a079c3472b5a58bc5a68b49075a3b3c31e83472b5a58bc766860725da3c0c5928b4d1692281c61c83011d3a3be42c783ad1e0a14cc85888b9262e0f6c0b584bf034a3b6c6cd847b141a03cc07c88351d560f04a0d835b037a268c5154347964a05ac25f9317165a0d1c59e8e9d0abe0b8c1c98ee89d3b42c430381a502aa4f2a59ec347165a181c0b596af166a2cccb854347965a0eb41a390b111722c940b584bf01a64c5c1ed90ab209a59348428ef51dbe59647744b2d875a3a748268b3d165a46aa59ec16b0c0e56b41d68e9d2c9a3aec855962f068e42c445c84bf01a64c5c1ed8ecf167a596459751ab82d658bc30395ad1d763b3e0b584bf141a03cc07c83c12cc93aee3248a0d0db53a76bc883ad068e17ac85888b90c0e4c5c1ed816b097e58bc97682e307263b447768ec30dbe28342058ea11d660d6c9d543938c0e4bb4b1783ad068e20245928533216222e40b584bf01a64c5c1ed8ebb14ae296452e892f132e269cb1496590ed614742e0847b1d7e3b3ca9c8c2b0602102c75f8eaf07b6283416b8e9d27fe46ac19a8393087158a698b90b111720eb41a3860725da3aec52e89a72c5e2c940b584bf07b606947648b3d1682281c61a8a0d081603cc07c8ea71d720f041ad963f037a0f647254ebb90120f6cb1488a710d21dac2058eb8868f2c9429990b11172181c0b584bf01a64c5c1ed92ed1e025e4c826964d1dca3bbc26a876b2cae146c40889971d5229641a388a510d23aeabc9c60725da3c045a18b45164a14cc85888b902d612fc069931707b63b64b85855f1dde1dac23d851d132e296445288a710d2204475d83471d515c2e5928607140e4bb40b584bf0b0e4f0c07a970aaf2305ac07f84beaf1f0f8c1f48f3e89ff16442d787ff2a56224402684ff28615e364e989c918fd5e2e45c87e6af13216442e87010701103e40a840ea7a71d944524731a7a64fb2273c73109cd5e1e9eb819caf0b22e48585783980a126c9bc57818c12133abbfce1f0a115df66058c0f1176230470083ad18115dee45d88bd1c6158de3499636ae47045c06352c98d7e1c7cb9143f1a6564bf4964866107e1555e11195570dd15de645f8809114d4f0e0b693c28e674b743968733052d4c7e370931eaeef151c41b57759b0a11646c557739596003c5bb577182de0d440ce81992edf018cabc576d89be0f02bb5c93f03955da60a981ba9f37003c7cd576785f63904bb2d7651c320be45ff576585e20bcc6315763882e4c5abb0cbeb001e3172bafd0e9022e41fabaec1e115b95d6e08082e8a5d74bac0675759821a041c81e55c98c8e5722564c1a515962b2495157578dc631cabaacf9108b23dd27d2c16d14412f5e5eb8e011f8a1b8c7d240b3816606940805753846a062c0dc5143855a450aba8c1fb03fa0ba2ba7d049022e42e2290c4df0b0d07360e68520ae9b239ca36574bac5e3902ba4c6ad0a02160ca18846f009a1f9c44496bcae6f17fcb9b524382aa070a417d749106620bc9215749a49e20c4922433790d60cda9ccc54d08b24e62ba3c0810132062ca16574584d6561a42dc1a501e603e442d5743939210a494397418b7e2282112c8c1101208921a6c16f0699519647986508fd723cca36432382de2d44a328087064619e42ca87eb0bc618cc28f8490ae7f14cc32b5705834a190c4c488d30b8e17342e79705097d5cf62098feaae774e9c4f8573982ee4a0aa49d49325b55cde44981b510ba1b1498252a182da0224950421d843a4b6ab9ac5712a055cce3b083d91e115cc64d792b0ae5f1a8c0da556182ee074a968c30512e64b5cab04fe387e60a5a45ac815116902c638e80b09fa712ec23743458b9e0d140364f879f0e3f3c4628fd29f334b447f18f95118e22ec7cc41378eb2142a036c137046a01b42f1572d9e0a3b344658efe93f71afc11c89faa5cf163c973572b803a00540515729858a5652a83c18d0385451e8a3950705820aac85f57278f3a55ea42bd1d922de08e48ca479b8f3655ea261c85709861c52ac8c0372b2201fab92c95f12da5c8e111800705155c863538712ae3f182c01f802f01121322b8ec135026206fc0e18091010a04f2b8dc3d30d6d5c6647994709a570ffc69557178c062642b8ac9392e27173c9b4c0ed097d33fe2bb8cff037e070c317804d0a0933fe67f9368ae2303d430583c10665) (ReplayFast.packedGroup 6 0x14cc73e807708f650ac22c934c9d3b3a74242493f927e5b82948d4f909313b3e6bd945d192d2c167678b04a11b35e46bd86df1add3b3e43584851d2a086c45c90b11d9e4b2c95b89930b9a4c546cc92b12d421e3416f801125222244a3f93d1211a1abc13c529184364a44846827f263209e2846c21b1bde10dc8e74ecf890a4e9424288b91d9d3b6e6bc90ab1add3b460fd81f904f13a569af8484871f17a422c853508f60e3a748c07721192c46a268c190a92305a242cedb090a18347248ed1043622e474893ab1d2a5b1c72088c516262c444a787fd058e4c142728e2d011a020495181bb27de4d2a272c62f09ca5da40dd83c101025e1a9fac4dd13293a562428edb1c923b44b638e41118a07b46114e91890a392476d8ed12d8e390446288cd1d2912167688e911c82121410d96be8a7714ec44c53cb898a16329ddc669069d4ec60b6819ca757205c3788860a7331f7ca1f87dc888f0ffc2234edb9c924e4c7208ed1118a3b6a9c9c3d7043622e4224538f815a5c8a9b1c1e318213b465828e491da223347254ed18f0639249f688cb25e23b42778c9cd105a5b7a582d5bb1c81168e41085a291fb00dcb1b4789a31e09448c1436b88b20daa201ce491de233121fec62b037d086e1fe821b06fa390445c840326a256b4582860d06ee4fb44358feb102a10343c68789271e216444886a326c61fa447e831d083a50229b1c68526c54e3e3fe87f9058e4d8eae18b0a960b2c244668b04a6a32054b33421b8436100c1fe8feb082610041c051ab808a056a84fc04d08e1100e45c840312ae0ff2201d09f1c8246ac72488c516262c4466c8403269707946be51aba13e086c0be91ab070239040ee8a0d1aed41762ff952b0ffe16bc82e88590d4e4d1c0ac934aa5eb507c44851aba13e07ac72050ad83be331a84fc3fd06fa331472489331de3077c6b44ea1aa561ffca8593929d0f0ffc0ba43cd879a57021fec3fd04360e0c7268e872b76392445e8e4e9d1b331c0b38c969d0f22e41fe821b21620e1a1c8cded19aa39ec03d83909ce735bc6b986e51e29266673988bb1cdd252674588bb1d0d0f1e6f68459246a0f1c4cc8949072242b403d81ee872314cc369839099a7116485243fd9d1a1a7c1b783fd1c9a334c3258ea103be3bc2669ce8d06de334c662508d8c724e62669ccd31d1a1a7c1fe8e4d043637b445c85f91c8639247278d690dca01ec3f38657117620240af8e470a66392c2c789931a8e076c78a8c1aa10b29246f8889899a73a341eb869f06de0ff472688b90caa12146698ef1210a2c1ca34857f2e3942167468e4d07fa1a7c45c86551de20dbc0ef8ea09de335f445e8d769d1b086c1c58e4d1c82232446588b921623a44a308e8c9d9f42c4b214e9d9172264a10dce9d04363bc41b683751c823b3c9b19085117e5ce46be5085ae7235ea77ccee90e8d3b3e74e821b1de20db41b983751c823b3c9b181dd19b13b3e72088bf1d9d3bc6778978504353bc6778935f04353bc610d88b90fce406a774c8c911863a5a3a3ce93117e3a5210dce9d043639043a38feb1dd23a3c464908d1d193ba63a38e9d117221ac45888211fd6086c72088cb070a4c5c768474784363904748837506fe1d1c0f58e4884373a7410d4ea199ae22f466c4cd3960a22f45884485890a3a5c74788c11d25121666988c70909334e74688bd1d291d1e54d8a971c8222e466988cd118a335466c95a110d64fb440a8747199a1d943c09351268e18dc66785ff199639b4668847b08b2285439c88909cdb39b429e92f49cdb39b429b8e689d3b3a841d68ea106f60dfc7248e41119a231474e8edb83d6336274ed3ed0f0633540ef8e9c9d433a8476d80eb1c82232c7244edb9d1e3b6c720837907fe530a76dce8f1d22105c768c1e51af53a467688e9711963a42768c8bf118a3a3a759c1e718413a8645c8eab1c823a8445f8eb31af642c4767c1dd19ad3ace20885ab07093aae3f384969d43106cbc283850822104c66c81dd1af93a766bc84171d29367602a84a100fe3d7c3764d9b8c6621ac9564b4d80c2062c04f4b3d8c86191c47a47f58d7a555a2cdc049286104e62768c688083166c02081390fc61fd259ad37908e12cce30493b0965f182440c837528712cb64648162965717f40534b27ad4a16ba58cd78d2a5d2c560f3855719d10c8647483d5064129d60f88631277529ce464800e940f3cac2f142139032183496c821310b91f56a0696668b3f11ec9fa456382ce20441f7976a8aaf05ac25f80f326de054c0a780f916762cdc9fb451b88f6150428e4347902a146428d84790eca178c31495b481f35d8c49980f91d9a07b49b78b4d16924fbc61c40f9a6de053c0a9816b097e4c5c07c834712662c9a1fad73b2b5d0e4e4348d9c868f0ffc58f40f9868e03e41fa85330a8a0e4c2ab84032bb629d22abc16b097e03b45394403a6de053c0a9816b27ee12fa1fad36f029e054c0b584bf262e07b41fa936f02aa2cd459993ef18610fd646295af13e210a420d83db141a102c58a83f525b62c6a1fac6350bce226c2b193f710d22c621a3d36f2f222cc459793ef185e0d1c1fa979108063bc49b781551dd218d42f3931707b6281a1fad79108063bc49b78b31165e4fbc61781551dd218d42f380f91da2051498b83db0a66156c2a88eed1dba155c22b859f13a6)))) (q (q (ReplayFast.packedGroup 6 0x16ec33e963b0eca35cc23c8432872310a44e4935d1af20eb46bd80d72b5a181c6be86530cfa15ac6b940f381ae124c1d6832304360e44b1795ad0c0e3904976865301e607846bd8d6b1afa42342fa835b07ca3d6c43483ba81e714cc325821b18422f8c6098c232932307c1ad898701e628f42af81c918350e4619183ad01ae192c10d96431c8223ac96587e70cae17941c88c2117c62f240798c130b8230c4405835f0c82057c2af86df0b1e3c8423d8c1a872323ac96585e50cae0f5c1d680d70db2335c64b8cc71d1a202c1c8855f2a6a333c66480d9127d1b6632b8533259617943f380d70926086c03b81db1d9e35ec6ba8d6b1016163c0b086d92e3251b47398a711ae237b422c8eab24351b662c78d7b0a66124c10d8d79211a2ff478a8d710abe35ca1f1c3e307ce3972215c86b08550c8e19196a1141a1c5c36c8e412d42086c6be805b03c2308a38bc3ad1d2d19f623d853f0ed653bca9843238e2e0c8c392867d038a590c1d6964919ad1c9633e81dd0e2f390436cc8eb07ae57a2328c21b0ca119f65068d68877754d46b64323941a35a406b84930c0e4bb41d6962f1c8205bc10d83e706460eec33e86d9032e008400c8b0d02c6028a1ddc0d7092637bc59290b10e2e37b4720816f0c0e06640ce83bb02a60204031821105f6461c8ac86dd8476473a36cc0d709260eb430392ed1bde58bc72083e702de086c1aa867d26e6065c36c81630bea49640f08c148db339045878a3703c2308233ec0d7092637bc59290b10e2e14cc0b786070c86086c0a2815502a6063410886d902c654e484f867c8db337b472082fb2bf65aa233ece891cfa1164073903524a211e4202c3430bc50eee06b84931bde05bc303821b1aca06640ce814500e655e40b195391d263a24a688e7c864705bc303864306e606640ce8153029e021c19188712bca0f4420283bb1ee50c8e303816f06e606740438199029e054c113842325da035c1d68b250c86192c10d96710646208c36e867d0abe1b649518b0f001e2c0236cc21b0db119f60598af325462c34249889b0d0619f45848b0314d61e4c55746dd810e035c249860725da2c9429983ad2162190c325821b037e22047b7863309a61b742af84df07822c345848b032d362bea36ec21b0b0e135c36ccb0d001e2bfa328ce93001e39ea191c16f06e606640a7819d03ee0c8a2e0c64b17c603cca368c1e8b7720241b289d52ef116de2c78ea28953181c47992ca894f506c52b4481885227243b5854726a5035ea9a80d681e7086c60c800f1841035e06b962f0902035c25395ad256e3904826864b075a593425481e101e635a2254c21b183230546118c21183629cc1f0965917c6034c9f144a78902129c85583ad1d25129e240904d01ae42ac325821b1cf6003c0798eda890b05ac9b844838b762952240c0d72e96035c24080f31add120620d83ad1ce2086c02d81e1182d111e20b8f28867303fc9a140d79c86111c2428483209a180c72092b72c9a333c5e483010ca614cc54a8a99199a192c10d83ad1312335c66c800f10121dac64b833914ae29644ff892f132e28bc7a492870f82591496080d301ae17042db84810dba1cec25f81d502ee0f6c663835b291259f49978334890712148268603088e390432592b72c9a194c29983ad1312079c196433984362284453886907ca54d47288a0d1ad90cb610d8c1918363084611800f10121dac5f1832d08524e9c45380d307b60752196cc23101239041b2821b147a28a4b518839065a21a4a9a8c14865b1b7436c8e4118461dac10d92c117c6202426a8a6d14d254c49e28a5714b21704241892f132e3d2406984bf03aa05dc1ed8c1306720cd43f1832d0e7a2564111432d8ed61354a8b895912ba279c495832d0e49121622390ab1c82335495b81e7183d111eb8b8e428723192c10d8ccd074a003c66b421b917212143f5821b094e22fc45d8e412c5e0e443288af1182e332c1eb86b703b63b6a1c8c48504361fac58288b90caa266210dcb051c9e086c24288b92162195c22387eb117e22ec7208391095251c460d83d70d6e076c6b944a98fd622fc72088bb0722086c24288b92162195c2238c1f07ae1adc0ed8d78888f1fac582848519b2333c45d856919a9086e3f58b05090a086c45c90b10952111c7598cd88953121445c973e888f121410d84471d2a3a721c8c8b9090a195c3f390b109261fac4138b05132636644a483d71c5e37bc1c844a7960a393a223c1db090a22e43f3807708f618f43f585f5104e2c1473f89cd137212a425388290dbe3ba422389490e8e163c72089dd0d3e05847534447890a22e43f387eb160a086c22384591d663a2a774c48511721f9c24987eb104e35d4846845928da35c273fc47b0fd62c14242821b1cfe35f4759c8bf1d3b51147204e7f9172121496585cf0fd6209c5829283097e034c28c84d5088e0ffc74e44478fd62c14242821b117251b473f88bf088e390274ecef91c81167e7db80730b3d3a563f58827160a121477488bf0e8e4d7461147eb8fd6121445c85ab1d2a121445c8b0519ae3a747748e9313263aca74ece4112661fae74a87ea8ac703642b147eb890a22e46bd87eb0fce3a223f5c7eb1d262c1474b88c3272639023f5ce9d1842078474e8c21090a22e472090b12596335c32897190cae17943f58e711d0a) (q (ReplayFast.packedGroup 6 0xa84924497f8a7a1144af78ba112fe27c4ad781eb1732543c556497f8852588477395df03ca2b423eac41701da0baa09bc579026d167e591844b0b3e2c1446588bf2bbe2ee22cfcb2308962d2c598844b16462c344bf88cb117e2a0c5c68ad7177217d47d8966716b6201c0b395ef173a2b5c31e8029004607742cf8ab5174e025c3ea4b0d96be232c574c1e115ad25fe591844b1662006c014867b0ce6008c3898b0d12fe040c051810116be232c5c68ae915ae1b9403c80d9209d2d7e5db81e315b925fe5868b23089625fc5a5cbb7161f079456e497f889619cc33d871311722c8c1c686810052008c46588bf15062ba45dc87831e3e3ec4b33875712fe4cb411a8297140204a41744b0d88962c345914b05960a2eda586cb0d176e4bc4aec4b0d919622fc9788bb8960b577caec4b01813e132257fc1a507c52beeb1889092c191d1e0f48b7c8a8f151c2fa86df08f61d1a263c45108a6180c2bd84c690a74b2c2e6885295a7179c94f4a6996621a0434286890cf619cc3ca95c30ed61e4c2c4926a889758742258b2294bf114422a95f293cf0dc46354941abda451a49dc4550b2606dc31948ef91de5ada481c1e31595236646c88b4913b1144a958ad287c70f8c0df480f927629744a089970ed60fb4a42851c8edb0784541444b88960eb459d474186ae0bf421c444b889619ae0f28ac488b70f84536444babbe240c44e8b3108a2112ca9589e714be2aec558886907c2179c31a8a692b5e597452889f11546203c4068429133229b44528609156e1db455588e10822495422c845b155a19ac3aa8a170e824972534cb310a862e5455b49e788a254ac481864916621834ae5816b2d26201c98b84bf2bba0f6c43280ed13ce29a40f68c3094d32cc42f3863503da2a34b2e8543172a2a1a4f3cb5f16ae29dc2f386350a8a2942481d5df120527760b595b29207231444e8abb02d612fc07681ed151922760f589e726be29a434286890ce6279c340867b166227749af95c31766069431e858f0bda577c5dc8afb171a11ec0f38a832bde2e74579935b113a240c0b08af095f7516c2bf81e715052bce22c85ed163231fc0bf903893bb07744ee4aaf83ce07745328ad726ba2b624f3c1dd13ce27761d689dc93cf279c1d68aaf14ba4b6c578c1eb15e12abe228952b16620eb4b0989e707c218f44d381e703d62a0c53496770b1e2c1c5578b8d08f62a64578ca0d16b52abe1df84510c1226645ad83590872593c1778bb313b22ba254cc161284e4b6a54ad2db14da3a9a4f3c9e7075a07ac5dc4a6d90d21dac4524a6988a254ac5d449e783ba577c0f5828515ad27760f58ad68ca301dc32841b190e206c24eac1ab083106c632481b11edd273e13996e2936b1144a8749999032252632481772d2524fe1be94d4925718a431185e28123024409a4775a186435415390f48ee71dcc3308774910f0f7c7b548299c72231c71a47eb9032208447a47e38e3a3e9a3a3d3e925551cf6b6c8858875f08e41d7473ba0ee1c96089904a8e2f437c861829b21a91b6684f81ba8ca311ec22c84d51f6e4b3428c45bb8b761144a9546418e0e1f5a2e2c63d0b3d1706a9384968b3f11ec2c78459139e17144da89970b3d16ee2ff8ea08b6f416c121913c8b57034c25f4479849a46221e3c3c708f110ce3b5974287eb035c72443c781ae0f1c72443e3abba221cb0543c783d603e2196c5430ed60fd207cc0f919890c8e470905c81e715b4a4a40d781e60c8c196935d1c965c541d683bb078e035cb1c935d0b5623ac720843307c60f9474b443386b64d1479483db0866393a2d5d713259510ce2fa821b130e1b7c51e8f5b139210a4434867d1cc10f8e10d8e971d263a14a8f8e7c86731b7c7ad432d81e60c8c1f1855701ae23ac72088d311ce0eb410d832d0672079c6108c23183e0f942dd87650ed62d2c60d43398866035c10d8bc919ae336466a85f507ca0c0436f977706710cb61d688eb1c8210cc06b88d311ce192c10d832d19ae336466a8ccd0bea0f9436f951f06733d6c667886901fe4d0c664432d9c8210cc10d85f703ce30846118c1f18320f9436f854b1eb60cb4434833918290f8e079832307c611e64998e4087c716ac1d6821b07c62f2461092cb02c2202c2fc80d70fce195c2e78c31097e163c0698479183e1b7c2db855f183618f423d8ea28b6f4b2c2e784bf0cae195407f858688f31f9c618858f0cae14cc06b8d4728da306c60c863d08f61354a63443386b20d6c66b43e38b56079c66243c79022202c74b43bb91a63664b824323864638f21c8c7ff112503ce07983ad0646192c10d83911ad6396c0b188eb1b32003c72a439181e64d741d680d70646086c1c883bb1d260f1c66b962f2b5a181ca9c8e411d2e194c73e83e30ad6547c74243c7a6ba035c24983ad0c9605f40ee8e4111d60f5c3f386571b3229c47448e2f1cfa1c546f783c687774d741d680d70c96086c0b188eb2c5e3c9c3f386571b3214cc328880b0bea1b7c1dd8ccf19a24b9c66643bb8dbe059c320821b077639d473b847b0b6d0eee10d800e87234d741d680d7043635ec6bc880b07223904475962f0fce36642198c9687230eb46bd880b26ba35e406b821b06b6261c51e8391192e0eec6be88d30fce3664219cd7517fa35c21ddc1610436202c1ad8987147a10a44e485f507ca) (ReplayFast.packedGroup 6 0x2cc42a3832503d62a8a1c4ca912bbe2aea192c3dd06b6202c2f888cb071a00b434283250c7a114433d802303d607b453089d90afe2e5411a83891526135431b853713f247f49b5918d204627c44fe824526da4c2a2a3c0b31646112c30595d1161a05ac98b84171d75131e228801b08a6008c30184c70af62c022a0c60b270257d228cc6d71711138e2258b2309c62edc59880b3169615045d68bb70a322eecae881ed151514665db86810d0a1a2433d86732b86150c28c44e388962c8c05984e315724adcad68a8b0a8e5d7222dc8c308b5138e591844b09c602ca2a0c541176e26d455c84e3a156526c2d543e3a59621f4aee40b39646112c1f180b309c62edc2a0c9b51695138e05984512a1e112c591854107c6138c30794d9156a214c3d0c1dd2bbe2b5a307cb310896167c2f8860f13f207ac0f28aad15fe2a42307c9f1085258840f58abb03ca577c548459f8d021a14344867b0ce6570c3078bba81670f8c2a08b230b3e02cc464860f91962eca059c54116820f8c2a080b32942160c591859f16b2112c27187d510d6183c3b287a1171a25fcaef8ace8f43114436f925f13ae20c4a80845913ea27fca7287a116ad20c600d802d0052008c5cb95af29ca27d45aa89ff0f43202c1ad89828c1f112c3d094a10b062d642718b3108a2006c0168029004620c436f925f24ce22b4455925707be0f744eb8a7d15a22e5c5aa95af129227dc3078a2f26ca4b045724a7daa024f7c63f49d793ae2ea2418c44b0f4252842c184e316622e345c58b872b5e18d44f889c927b63d242df80d3106247cc933936b115a108492b4831971a2e2cad789f7145e4b0457188310f5e47d445688ab23ce0f7c1ee8acf16a625249b2860e906320c43df47a1a942160c2718b3124d2536436f8b8b170e56bc4f889c90f423d2406991f710630c040988a7c8fab52842c18b3108a21a0433d879311ea49ac931876b2b6d02ce591854107c6167c22584e316621a0434286890cf619cc0598b8b1756570c36f87d50f2623d44188bae8fab2c8c1f180b32bbe5a02059cb230a820f8c2cf8b3101662e345c788cb0a861f544bf8ace8fab232cad789f108525884aef8b9281670f8c59185410b3e2d642258b310166232c31a853d0c9a27c44fb8429145e58845558aaf0faa577c5df47d588525884598853d11960e3436f960b0d0200a439c87612c4e1ef414b82f70eca1f545894aaf89c6162caef88f51f562efa555cb230a820f8c2cf80b31196079456c86df2c161ce43b0962705ee2b02059c3e3089615042718b230d021a14344867b0ce653645d988532b86577c323886b15ae3dbc02d8ba51662008c54180b30b16036489348538d0a1a2433986810cf62eccae18b3117721e4c47a88318ed649ba2cfc44b16622eec5db88cd0a862eb428cd5af13e210a422d8bc32bbe2c3a253c1611d451026464888110fe21f4923924b0f5e20c421c43e38a822c8c2cf84a70a3210240d2844b16622e445e188c308b629644cb8a4307c62e82335c1e71571102628c844b09c62cc446495dd034a1a04339967707c61d8c06b84091dce2e4c39f86df2cde49b2204c2f7119258843b58a59145e10245c385392d1d102629f84088a3306942258b310c7a11445c78bbb177e11ec2fa88bf2c42202452b8a5914b627fc4cb83e3173e135429a851901a6283425f8ea702ba52244d987ef0b1e58345d545478c0e19aa253c59f0c961504591844b094e2b645dd8bbf117e003c5cf81dd156e54e40f08a86894f167c591844b1662129c5c88bc315ba11ec29f88c308b61dac52c89970a3a290c0ee80d917422ae4a9c8a8a894f1a042a0867b0b3e1e4c22584e316462cc446484a7159e2b8429f86df2c421dacb4e8a5714b2499c56889b9132e28bc2bb854714c9129e59186810a8219ec2cf87930896138c4298b2d03ba1b7c5988029004604042538abb225a2982253c6df0a7e11ec464863d08a2181ca8781e1151a30c4b1088090b1e129a429c64b14e62e1c0ee8aab2a72078453e459f964656b42cf8aab2bbe0774567459f964615042cf844b0ce621ac46992cb0fce36642e692b110a64f44523893690a7291c4484651a2fe444415291c48b3f577cad6802308962cc401481010036008c05084e311a6167c5308ab915222adc06c88c92bf244c22cfc1dd15ba299456c807711921b7c85a454196461e542cf864b16be4d742a095ad0ca22abc53081e11521194646d88528a83239c2a045ab83ce2a2a2a0c79528da112c5988651216211ec3258a61155a2ae455d854109aa22fcb10800f14b22a444cb92cb0a32173c2d546518c9619445574b99917e003a328c5f708962cc450692cb0cae1f9c2e78533097e034c5cc8ba1151619445d64b998bee11ec31e8b990a32186426a8ba316aa22fc54c4b99932e2964b1081e715192e56af78aac96bf167c5af935d14f92d7e225859f164607840f38acf1556181cad6866b82d63aea2cfcb2308962cc42cf866b17222e342f8897f159e577c5c9962114b6218c4fc8b872bde07b453e497f83c6016c53e466b967625fc598859f0bde27e44f889c92c46034c591844b0cd62c3c9f18b4b83d62ae2335c5ef13f227c421496211392588c069866b27c6577c0f58aba92ff2cc459d859f1646112c4bf95d703da29fa586c1e503da2992582d1bf23ca))) (q (q (ReplayFast.packedGroup 6 0x4c340594a69aea2511a0e3c535038d294e31f8cfa83ef18940fb4837917620da41fc8bb107d294645d942e93bf17ac70849dd9176594a4ecc5392d39275e13a9682939b17a44ef497b8aa625ea4d5c8c7135526d67108bce93331754b3849838c72514a4bfd3d926ed21161f38844929330d40f181e91b1e155c675451b9142266c28d493faa1a56ba46cc8170d92554a459c00f1b2522b61b7844091571a6c93848a7a2ce092c89d4789a596162a36ec6dd0f123fc412d825920d51e2636e9065230609748c746dd8dba1e241218245211d1e2636e90750496473a36ec2410492091c83e42bd8f121b7415e8241049245623c4c8a70f12093412a9186914f44ec89c825b227d1b7611c823f0db921de32486330baa074a309c61317b235242a98d328f631ec410888538cde005414b48318d365532414c3251c6d1f56091811721c91e8611c8113060625cc96f92d70c3b49c432d95168c1f25c418245ab860a4c6c110457b8ce24d022a3c86b11a222ca2a0d78502c5112e0078b9c816754d4059433bab8a2df20d8c5cd256102ce0d88843089622e40d8833b02c602cc5b181b103c229e2225c0b30a8e15040d88b6d16c642c42254547816615045b181e50361150642181b181662c6c0d88ac48a3b273452b867c87f70fec56544e383d62b2a225c1dd15490e7e3b588c3114d0cee1cf833b016654d45b6439f875a112a19dc33b073e02cc271851d01da07ac9f18aa48a3b02cc4998b6289c706c41cf43f387e60f2c22044c793e256ba1fdc1eb15210e7e059844b067654d456381df03ca131c552433b873e112c271833b004600a408083fb01662cc400d867311c2147406c8ac707a25794abb93071fea2b0228ec1e3158e238400d867307a25794abb9009260e3fd410d433b96620fec19d851d0c961624011802902022cc41fd85450d021a14344867b0ce65b24ae1912b119e1e4c894876b2b99147606c81ed15950cee3258589004600a40808b3107f6151405986810d0a1a2433d867311ca0cec5638b6f01b2570c895433b91ca192c2c480230052040459883fb0a8a0cec28e80d915b229a4570451d8a8a401caf244e38362138a28cc6932715138e05983fb1266138a252c60909990fee059953514f10e7e22583fb073e129428c83fb094a210c5324519961a29ea252c1b109490e7e22584a508aa164c0f181e9073e578454844e383da2d8a252c3fb016629e40f68b63094a07a455244a5816629e4adf81e3158d0feeaf7953501660fec52f8b6487f72cc4059953516de150c34286890ce6192c340867b2b86138c2528aa508a256ec5b983fb139227c4ad7952b16d10fee23d85190a861a1434486730c961a0433d95c30be61474b1280d30c3a18649e38b4f07f6210c56345198eca1dac5b9840111b1138ea9a80b3094a2a940f58b62894b54d40598b31094a131e49f8b62894b1a1434486730c961a0433d95ef16de570c5ae8b650a7a1144a878b692b5e27c421489c908f612945a784c716e627740f28ac6898f0f94b1544a58d0a1a24339864b0d0219ecaf78b6f2b862d745b2853d08a2543c5b495af13e218d4306859308a62664ae484a503922dca252c45108aa18345ae83b727022b3c0398abd0bde14f4a91850513ea15e44dc8ad90dc64aaa240c1e51705112e059953516e110264348876872b21a41f58a50830f061c36f86e515d5061e5c786e115c502ce0598843030d0e263428673100a510219ac1e915ad0c9e8db91a7055e452a0c3c18715890c96bbd8828830f24cc059c44b164602cc2718325064e15ec0c381e7066a2b5c55a8a0d0c16151a19acb23030e079c22580b309c60c94193857b1662180c32a8653117214cc252833515b22a44570830107c21dac2408a29263e1f0428c8abc866b112c0598655064a1294340867b0f26180c329853311724134591818703ce138c193857b166218f42288a0d0a8e577475d83e315460e245569481156e21940ae960d06b60f74b10876b090213541808ab114aa295c4cf8a290f82294c4978409072a0cd2252d6690165061e2258b230166138c19283270af62cc426388c9094a180ca4d85ab14ca29dc2a3835b07ba2984aef949b14ee05842fc95dd10ca1954301845108a62a3454a96731eb6295c0a286d7125a4ee40c344a5898e232456b8a830a8214e4aef8bb92c421dac52c8a2f2de612922bdc1e10af516aea4d8a0d14c915ee2638a730a82526c8268a7e8a832a0c52f8b9c898f2a1ca4d8bb2894b0694a4d961f160d0c9e0598b2308960c9c25284c70c16151c58644c783d6131a252c4e30be22c8c46583250166124c59884a514be0e7c2a0857b13f2150c5cf457b8be2232c94481eb155915064f884292c4207ac1c4439f8aae2b12193cb230166112c0f581e50af615045068a90864b138c0598b2316620c94193839f0af7283458644c783da29821cfd5d10be2232c0f581e5172a2a444fc933f13e2596c55d4327864a0c9c0598b23073e131c55a81dd15e22b5a1cfc32501662c8c85595d1150607845068ad6864b138c0598b2308960c941cf860b215657445418ae90a8f19240b59317082e1b6a1cfc4c716b62ad41cf83dd03ce2a0c2bf854703ba2b5c2fc845108a61e84aee8bb926d221947ad85cf2641151e45f87a11771131e95b84c6864b138c0598b230896) (ReplayFast.packedGroup 6 0xde46ce944f0e26546c78a450384a60f5c50c837d06f23674474857928161d5473a85029cf30de49f845038e265c8435285029b3b04cc129cea107ae094a560c7510eaa54ac491804d268e50c254dc7530932226254bc0570d7a4d3a2d9c691105a0162129c1c31db616cc4e188e904a6502cb6b96bf037e1adc31586250c62069c449800b152e54ac1bd8851126a056c6f68981008a2ce45004a979db616cc4e1821b01ae23a4129940b15822a5c0ef8e79001e3a3a54bd6d72d7e23a40df901b1cda0e1c0d395fd0e961d440d496051db616cc4e18253152e2a6c6ce4ac1adae5afc47481bf203639b41c381a72bfa1d2c3a881a90d6e581476d85b31386094c55f8ac11b3b52ac6ce827a8b6723a47b985b3121251aa7b9c5b30d664c1c023801b1ee607e412988e90e96112409a849704c61f247368e7d0d16172c2e686d49b3b3e8c115868a8b674aa4474889923fe16ca636c0371b3916ce7b988e90b6631b27d1c45308aa02cc2b694bc94971154525403980720c2a7b9c8e921093dae83891bd1d1b4c4c8c04bfba082440c98990d088f3099c23c429d853a46fc15a90dc853b0a7c14e910684a73a34b6b8a1904a604d4098805f03865424382838688f31b247d6425394323a345fd423b9ed6094cabf823b23aa08e48c8423b847611e27b5d16b22be096412090612afe4502129c25321260934841425384a650da790c327053a455a498d1b70536476a1d3d6d5074e24c48f243a7874e0a748af452988a6115429480b29d1b1f447464f158cf21bc440246f38efe1bcc3ee4edb91d20f5c76d8f089df309bc22443cd879a0a5a774ce6d0d153b6e47484451d421d2c767cfe31d7702e40df4eb3a1f2438c15790c68fb71f6c16d81309d4707f415b4ea187aa23a4aff4d05a8263412740ce8122c646bc14d91c89d033a048d082af22893a06151829d22a139d63ed86c30fbd39b643687fb112539ae7368e811cea15247354a4b88a6292c0594e9d9d3a43ac15782b5219d3a7688391790562479215bc7850166568a155c63d27c90aa637a930485430aa415082b7053e0aaa15bc2a123760ad486d42a1856e0ae415090d69d2f3a2c3a94e95996237f40ef8d549d1b23a47844e8b808e04aa525c56d0a551bf630693ab058e1bf4b4c4351808e1d4a1a4c16f1496089c1a48351027e4ca2744c92310b93a16460950097b32bc45ec4e7f808e565424c81b49cfb4aa473e4e05808e099410846718fee19c47024b018ea62bfe5808afe9cfb4a4443c4bd997b239f415f91429cfb430415390d29cef1bc41634e7384ce4bfa738c0470421009618f831d0cfe009414b4e5d89aa260a710d429052d3856093810f217906c60d892ca9ab701dc6ad47c38ab61f0a708c00f1c0135f61928e009aeb1f9c858815a99f718c49bd4cbb997638dc71988c1290638ea65dd483064932de65b8459197522a60468194833f14a4295876501a6067c4544cd981c233460d29334999721ac4678894998f0f94b2e4c6b82d6065a611c55f0cad2f66578915b23520a948744bafab4a2ebc5ec81e903b636f25ecd5a503ce2eba1e1c3ab07852f3e5e78bd922920ab48634bd9857e0a9c86c4bcfa21245ec15291c097871dd415682bf22891cbe2e9872f1245293eb068a4f2d792ebead28baf03d607745f94baf98c2077c5f54bad8f2e55ea48ac699007a1172160c2c112292ea6336958e8497092c1054ba79f6611647eb4ba58ff21fb25d1c7611359082e019820a973f17fc2f14b9d8682178a37fc0b3293a1e4a2f6d4cf0dfe179c2f68d4a90eb0b4c095487390e621d43f494ba873348c49028399237d200611683508d4f17fc353880110b12e5e7d187d70d4f1a9c3528878972b05bcb234a2d84ba4272217c42f145a36023fac2cb1386086a02cc0590fe92e4e35794c49723263c4fe4b8ba0ee092c8ee41d982ee03b40ec4853abd602ca238c097050111be238885308dd2e2608c80d0970f1a9c7e94b73897a4e225b8d333060d1e76492811d01a11d163ce871b09e21d125b4c1fd0b2a164c396927a96cb0914aac4b5f848a4f04aac42218d7e08824b6c71f2aca1e8c35c896d133a1dba5aec71f051625ac492932696b726c449380d096af09c410b49ad809226b25aac695047e1af43754b538f520c1a5a7c07f000e031a5a5c6a30fa21c42596c6c316592cc60c691aa965b16542c986a328792c6e02a810f00fd2c4e1ec80d707ae392472080f983d6079407c8d68961f171c8484b07a5ba141a160c33101910aae14e910085530aa416090d305564382160c2c1055a468a154d0e923520aa48ef4b019c2a575414f91b095ff38548e84af195e20ac415c829f22992bc657890cb0536436a578c2a1056642fa574c2b10572404a572c3631aa92b8e4cc863286c30d847004ad98b2218ca569c1452a5d2af6352880487630ec49714abb8066046c03f47178e2e2aec8a8829f22892aee15882a523412ac64698656955f01dc85249d9828a4ff21a2c5e10689273645d89d88fab11ec4e6469d806655d2092c1250fa916ee47085ba881322ec20440418d3a01021c7c639071d0f3647483cc80e3021c0384aab88362cb2552d5d72b412a8e1589684952b18dc56949998b2e2662058c2a101612a4e21e8eaa951b011c9e64a7dab7202ca39ac0bb0e6929e6ae980b294ef)) (q (ReplayFast.packedGroup 6 0x3784b3091271aee44a617b91e4a24f5a5cb0f9293034e054c2364f799b9a37848158bf30aa648fc2c68f790b114446ad691110c1a4fb440a886b112a224ca9287f9166e1fa2888d0f51b1a43ac77e510585c604aa875c00f02c643aa87ad5cf21ea58bc77e9101801e3b8287ad62f1b1943ae63b81e11ef943a691c90e79946329c22c8ca0a1b72fbc0f38ca2a1b32ebc3f390d91e7f19545388f3ea1b3434c86ac7e70caa29c41429239001e5d52869cd1703b6317278ccf190fce4b2c5388605247234bc69b84591a893e7678c87e7259629c430292391eea3e0422c8f909e7f396c91c4887a1a63cfc4438f9ca19b1f4c9224f57a19a3e0c1ef8f56a1a736fc6f483e11b5d3cfe1f383ed1e7d433e77390cd1b4e0f846db50cd87ce0fb479b50cba9e2125c78c92cb074a195c26192450fa62f5c0078e0104ba0944122909d22f22a348ce47a1a20e479414c9179059600ec16b82d122461e848ce50c785ae48c2861cf4102c6368a79ac163193d396eac18db693c33d0479f8f351e72277617c867c8a2f13543b585390a2d0aae43482ab14aa27724e5d2db1cb640dc6b545178c7e27844e58a552e82145a860c299252e225c9128940a17f090c8a043ef83263bec75282f307de47944728efc87df0fbc1ae82f32392475c21e91e4a15f39c4108804b0329084e46c821298bf3b0422c8ebe98b7319462f8c5b0c32318a617cdc11b7236d430c8dbe95db30ac30c8c2e94db2bb47c844158ed61052241c539090517de29f85f710221dac23d8a6ca1273b0c0eb8ebe94330f5450c461990121dac849847b0c31424e404863f0dbe147423d941aa1230ffc69580ff29d9208e4e7909c9003208c400508f82e65b32846d3092c413bc638f8c7f80ae1afc1118ffd0edd137e00a84de8b3b16747788c7e9a4f12cc3864a299b4a28a46d347038e9e4a3438196fc907f135441f4a518a7e19f636f867c89bf137c693452d89a614b2514ca511b5120fe37082fd107d1f062fd8451016629dc43c888928e519f63b587c114522724214867c9c5f4d1466e47718d7e1dc20fbc18d03ed32de20d8360975b23a465b4ba58d1e2eb21a2c5d506892a8ea788e2e8363234c0d8491589e22452208c8131749076620881d88f031a5455141578c02055a3bec77d0ef21e04059868aa0d74fb43bc877d2d3e02cc16343478c8e0d1a834c7ff2e6d203e434880e839b19140e641f7831e07da791cb952d713c7640a928480b7106c02d4f1786ca32621adc35b1afd2bee9548afa9e1b3a9c78e8f231e2e3ccc7f88f0c9edf324c4618c8e9d275a9c7b782ef1d253fc69d0845a928b13544a24ac19bae11ec6e449db88a6115465a487390e6276a512c7ff2a56238497a49458a6a4e322d8c591144a16c242ec7051fe111b650d8a12877321740da88170e210ed620c8da12461055e0ab846c83670ed40d983b88c8354ac22885af0ffe25145608640a0cb150c76e505d8a5602ca827c3e507c23c3281cc0b3296140d622c9238a04718f4a0750138c62556a804c7392bf9401e1f083e71b61400621a92089fe302642bf97808a5b034c29645198d72113428c4a7594ea3a927f6c8e10e0a18249a384cf0fba1fe43669398869b20641a64fd782da02040ce4fd39b4a11646d34fadaeea361a3a0c21d0e813eae20895609f471b8c2554f7385ee0c046104f6fad4e38da7a4c4591b913aee75d85469e4311ec29a80e6884348c421092169e2b157c8574095812a09ea76dc29d23c9268e43588b6862b4ac43a789ae82d30ddc059860d11ae20543238705109e0c544d18595063a007c0b4942c9d771e040594dc7950607ac53047e98f2202cc3f448ff91fe4faa53ac3571bf929363048858938b03bc526497b88b2371a293c22706e6025c13f44f792f6271427b448390d218fc24144158a723d220f8c63d10160d7c36f853f130e11ec51e84a7139253d20ebc5590a3a26e42fc80771fd9050e20a81771042191c2b781f114ea075c31586310a4e050c32785e29d4308e48b84e758c160264b7c4c81aa1a3202726c56d2d9d00162a680049c8b14c471ec62d1125067e0d1886907da067a28dc76b0a3536761bb88192d3131ae04c960893cf23944f3461b98d6186c45e8f90996f0f54222423b84760af226ec57909b904de09b8849200132d629880b298d7231430d44dd8eaa23844ca87df20d2137473b461b9f26232c7ef46198c3618625e1d4eb0a392bb60b18c3095cf32dc65a423f847e419230cc619278929b69e28619278d27761f68a6c8907102426a848313b925fe3038c6a9263182405046dd857a1b7415ac0472675094e7008253056906f6b9681bd1d8e22f4765477595da23145734743978646c43ba82a522d10d864bf8ced06c23b2a281c0b30c8a3dba15ace1b1c2e22f470e4253919622fc71a419387ae064c3ab82b504a628641bc962f1b3a0d541b785031bda0df4726821b1c9239147218e3d0a9218dc372880b26d50ad60c9875704a60f5c50c837914921d2c4e18ebb07990abe15a8743055e0ac48824743a1ce478a15ad17722ba0ad486643278e865cc2151c3271cea0a8c4984e759e4245c20c9c25311d20f5c2228a1906de0df473a87df0ada3a843eb88952da218a4311886d104a0b8c09581932e8d3a86474877f0fad39d647483d7113257f41298a1906fa) (ReplayFast.packedGroup 6 0x49143618bd7139e441c8f2924905720b3c3c28e6a97af39ec16788dd84e64c7209cc8dd247231dc84e91e511ba48e49819179049e3a742288139220e00cc08c92491062254c4928369018e448c05791bf038629c40fe804d02a252c246ec8dd247e42748f2910717ae492462e879518d31f443e4924509b2493262ed10723ca427446e8bd7249248fc09c80330232060432585830a1a3174a8991bf053a02bc063891d25fa24a4ab2924d0a46448c02a80dc98bb441c84e803323ca45e474e824f0d4249c44a9892506d203c48914901a20e00cc8f2811922f23a7412786a1120203425ebd23f006604640c0864b05721a6427880d11242247449392e91252242c47e8745248a49343e585830a1a148c8918055015a037246ec8dd0271243e0038aba82734794883909d02320604325890f027248fc2c687d10f921e54922924d04ba136491c930322f23a74588cc690f01136612e81192a9646fc01984a10d26558c54b8a0f233a2464b6e82d3224504e68f29107023204e491c930322f23a7412784d90f2a0c1c4b992df040913665eb854f09b104e624f8138921f441c84e91e50232060492482b918ba1e54487923f162248e49819179049e20c4634c94d12e20c1a588c181213a317415c80330232115c278869918d20344b7f8927248a242c3e587452499243e88391e524920ae408c84ef162231a4167849f121d32f624e8cbc8f370344977879a997b13b4349954e98fb2424a6b4c778a2a5384a184c5d8c96163491f811b09de2f5e63c855518d12ed627784ed2492166c91c4b2f89de13c491f897b897a48e2497c2db2245243e981923890733c5c6c845a38b463282360cce906b23a9202ec6c100ba088a2e2c5e90b89208eac081c28303197c0c046639efa3e3422c8f708c2355048ce43af8ed62bca0ffc0ed0261060635b81ff075e06022d1cd251a5d10962128ca100f23252212c0751ab50ed67e1800f1fc906060c090b1132642ac3f392af14e248e41da892f1cb50ed63f38a71247242c44bd8bd703ce439a0c0c5a3176a0ed48f2890f084a3894918818103ba10b41ba8611197906061da84251c4a48c48f28181165e0dd441c94328303347440c8e170c22485c331818104b209044119134884b47946de842d084a0dd491886111ac1243e1bb842d1d8d0ed61da890f1b792ed69a885a2904742748ce80632a11184619f88232339168e62e8d8d1c4a43ac918861124fe2ed45db841902de547409985a314e248e262ecc5d21d62ed45db938298bb2b5c56a9382875f07fc1d78c5d074a11241be8193296931761d28d8c875f0ebc85892cb0bf61124a218444875f07fc63b91e5032631741d74c7783fe064c8f28bf318bb04748834ae79ea63802411c2450472090c922882322f1168e7e08fd908b23ed21d7cc8b05e7003c63b41ff83fe0bcc1d783ad0b45243e20c8f432461168e0ff82f3075e243c2d1892f12f70774573492f96a2076c4978f9d18c924be007816318b9168e49792cb0fce19542d185e528ce48e45498ccb1a0a0d9463e8dcf12f6376a682cdd11e923772665cfd31b5531f61f088691eb61b7c6c24bd7a1b630c422c8bec925f1f9c79f490f83fe0bcc1d7890f125e07740ff82f3075e2f5c4874c719f363dfa5ebd0d521b2058c7c0492f875e24bc4874b519a2e003c690492f925e2b9e0f08a2d02c63c62516cbdd001e2f52497d0d51a2d243e2d1886b112a59fc35581b10fce4c5432a93d128ce10ac91c92451cb61f4c0f387a11e4e587c05996e9295a44123d0cbed17ee1b7c5fa45a38fce1954a3390e8875f0ebc2d18d8d257e1e8241ccf711efa1ffca1290351f191e866c68e252462106468e8d4923ca10b417e83751979168e1d7886b27da332c44987270ff21ff43b183efadd21fa21d7cbaf075e0fbc6548dbd1b5a37846f28de307c258841b2880914ae29744ff89a71072593c3f789371aed0ebe5d783af07df058c30843af90d6168c6de8ca91bc60d941c2921685e70bcc1d682f32b7607fc32a92cb0bf629c491c83ef075e24bc48787a1145a076c38a80a7248a5bfc5eb800f18e50ebe67a83af28a92a4e6e98ddf08b2372a1f7c655259617ec538923919ea0fbc49787a1145a076cace9231288a2a4c2618ae7014e4914b7f8c7095cf2a4c26180a7248a5bfcab98c72945b195496585fb14e248e467a8d0507da48c4a2285fb1526130c8f280a715ce28b492247a19a72076c3d0492fa88a432c8f247a1992612de0078c7c87df33d4a2283afa596195475584c321990bceadd81ff1df612dca3c8d8d1e5a48c420d83af23ca11241bd8e0d05e60fbc73143af896e51e46c68f2d2462106c77f94b523ca11241bd8ce902be0ebc70382f31c920fbeb62893725721e821d7c44906aa479443481a325b6295452b8a5b1bfa2634497828907de0e84b3e96e11c920ebcb628937257245e225bcd8d088a11241fc8efd001e3f0c7a88fbf1a663c6c96780eb0dc238a20ffd0b1222243d4815902f1d1e18347bc8e25246210640b781ff2b9620646ce92d906ee178c3fc87fd29b60b1c98288950e5206a49618b51069e1c4411884b707824a927bcce8f0c1a40ac8178dbd1b5a37941f09231083205bc40c8d9d25b23de43fe94db18d60eda747d12b21d63e5c7f08bb5176e49fc89391291d1d44ae6de8ad715aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e88381390926001c91c806900a612f40249515247e49140c0962d237e02bc8f281210f72132c76d830712e625bc01892fd0516197433086ea830345e474e80072472014ca8a9245220e04e425e923f23ca048412887b91621031e951849480a7001c91c8069040a013c8f2962d053a441c09c8069000e48e4102804f2c5a46fc057909d23ca132c08c81f9006611442498181247e12ec92280c71242245c3a2807f0d22014c927800b25e50606034909d040a001c91c804f197247942659107023204e42fe81f90066114424981810a66113423b8975141e491426782870f72122c49086ed25e6245c0058abb105e4cec02b921704c64672265c237267511de84e910723ca04640039239040a013c01980690272124c0c0844d12ea0a1c49089171576015c99d826723390a1e068854f060d0816883909d006604e4249917923ca3a7408c824f050e45e41029106889b00cc4928919121e031a1cdc033271e5a2458d4069800e48e409c9107249201a425e9515165e48fc92287ad073647943ef812118f2026c424439ba48a492491f87ad220e45e415f82cf0fbe39ea034d249000e48e422881390926441c84e8033073607e40278cb923ca046415c844d224611dc91f84bb248a09743d7868f152e467403492f32d4a02d416692a888ef42748838139000e48e4924839b23ca0ae4226912302321ad40278cb903f200cc228849309de0344490891726724aa411b82cd157602d402996a525e5117e14c92a8889b001c91c86b5009e441c019813909264e3c49089172dba08dc99c439ba13a00cc2499179057e479408c824f10620a1e4a9892512322d3a003c139220e001c265804723ca0d2c92489790272001c24984cb220e47941a5924908ee131492286930a6600f422681810c9615948df81f5015e13c431b8287224604a43a4924d0f461c7c35c956512da259c01892e91406558c373845f101a096c3f88a38850f1a4c05784f109d618dc01e9029205a0da4490891d25ae4ba497e8b6508be0a2cab28287233a56bc390924d13e20b7c4f1839b24611596357804703f2544c1628565042a02cc045896488ef4794883923f024211dc14c8edb2b2a544c92287dd197a0b6c056912288ef13b4090803d0b42034432e8693123a491497e9729075354ec8df434b89262cbc34c8915057211dc1d485a109e2042450e923f015e448c1a591be92374934350c92f237d132e0039107007a04e424981810c9645e435084cb2492479474e85a1247e1314922878104a2254c4aa892513de0da4ab19123249a04a43a4c7c91eb1168601e812109da50ec06844f1807a4bac22e44cba2f200f42498b2f122a0afc1d489b1143a249c06880cf015e02b48df91230696047c91f434b898a0b6c9228ba52499001e22b81390926441c84e91e502320d2c23b9249000e3b6ca89879518d213c42654007a20e04e424991e5213a046401e85a1248a0974349874512420da40639123000e02bc03f91bf12360b6c4f7956324991d1612e8031122e558c03f8b1b249a1c8e02b912305c246722d0d10702724794249909d06961d14299811908ee492435781f9007a06048159029205a40bc36b87d12a2646fc05780c71242247497492fd2a76559432e87210e46493422e845f0d8618dc2f395af13e227cc4fb89e30dde28bc0d087bd038205142d087ef112618b49828d9b0ace2a1a3a2c493213a046423b9249007a115c91f84cb09da0344490891d25d24bf422e865d2a7646fca8984f18e12544223bc03d057213c45ad89148697441c8f28119007a45e474e824f008656444a980072ad90b0e02581c28273441c8f28139058648e49819389009254548bc8e9d26f2491401d878112a624941b48745224648fc09493ae858704e48f2910706960b0c3a4804708ee25e614c875288ef011c3ca8979247e1f443e49245249a2ed448e892525fa25d408e84772246017c5eb8c198252028a5ebc237060d11de3578477237e0c1c162823704292ed635c8047007a0da4891805f0252028c11b8265233a0474063953d060d25e601e8bb50e8a248448e92e925fa25e49228693093a11724bcc7c52e5249343d9d1bf015e55923a4c2c30f2a0d2c883803d027247948bc8e9d0766254c4a6892512e21d1491f87d1248a094408e8306876745e4350803d06510b0e1a59107007a04e48f281810c960ecca8991bf053a02bc3a4923f0b1a160c08181290a1a031c89181c3037e24744928631125225d406f889303ca4ae411b82c28e9302bc01e81210e8a32f448e924525fa2374ab2924c8767441c01e91e50302192c8bc8e9d0766254c492836922461d14a96923e8e8b04845da80d08767010c3c08237047249148ce86a312f10d2e883803d0272479492482b90d3213c43d9923f06961e541d9874924921a648f282b9007a0604325858517ae448c1b4892712161d143c2924c97af011c02f94ff04e6028a1d9c34b0f2a441c92484f10d32479415c803d059e0ecc3a4c10301a21d2449343b3a49213c48f282b9023a30621a5c7b3247e441c92484f10d32479415c803d02720604325858d020604a4068912303862484056814525d2553c1d985ef0c6a56bc4f986ef0696168246ec6c311b91ece883924909e21a648f282b9007a04e40c0864b02421ecc3cd80d1249a24849748915093a) (q (ReplayFast.packedGroup 6 0x48fc00384e9019100ee8bc8e9d23ca001c01a800300ba02b48ce823900aa48fc27480ab237e441c01d812101a2248448e92df25fa49c432e8fa6815b1f1436186a30e4e07ec136820f05c2132a055c05d00aa48fc8f2800709d2441c01d812101a2248496f92d705b6448c16a919d0472187202ec003006a017414c83511d39017602a923f23ca493400384e900ba46fc8838121015e02acab2405d80ba000c01a80472c5902ae0c1896a80bb015491f91e5000e13a48bc80db22f2015491f91e5249a1ea402e9123022a02ac4fd919c8157015491f91e522f201748918115249a1ea401a957f015604e4175824d067e485a055d24d23ca448c02a923f0a2204543d4800709d20b449189107015a033448e8925125227b44ba80df0ee60f9c184405d80aa48fc8f2924d0f52001c274805d233a08e4883803b02422dc4068405da49a479400384e905a646fc883803b00b9015601a80550006011c4bc800300aa1abc01a8047000e441c2809239007a479427480ab249a1f2439380dd248a1a4c05891bf015e033c278892109264b5c105919d16ca448c0948523275e42c42c5420b808e07e403182650d9e028c16f85610dfd02c601a80550156493406e924500061abc0238007220e140491c803d23ca0b1416d8215224609941b48b5f233902ae00180550d5e00d40238007220e140491c803d09fa4794274902b205e01748df872d2e520b1492282150f4608dc13783a907620a5c16b80ab22460424aa1405d815e2d7202ac003000e3a748838501247200f48f284e907661e744a94003a3ca001c2749249041649143d7868f00aa48fc88382b90242000c926805d233a091435e954101621a82001c68f174a1e6c50e800303072494066405da4924794170912305aa46fc582805c80ab492410592450d1e47943d78055006a001c27491070572087c0c1924d0442467412286bd016246fc16d912302125502110c04700c6099464d8a8d01464b642bc8def05aa0b320c1d249000e00d402a820b220e087c8f282b9248a1ebc274871b0d722e9450b8a1d12164cac97e89ed124a25dc0c1919d048a2d9496482210ede0c1489191bf07ca431a0c1c047000e13a403182650306028c8918103015a033210fc03523ca0d2c4bd420b80aa080e4e780348307017c60c40dd898a060206dd2450193441c090803b14621e02058c71d28c65c9202ec71d25a602c202ad24923ca45e400384e9220e0b3c02a919d00ba49143d7825125c21c6c38e924d05aa46fa02ac03b23ca0acc34d800709d208e4455894b12a6255497e892512161f8c02a405d806a45e401d91e505661a6c00384e92afe09b46f6824d242e0cfc19e9231240a0ca44a5895312aa4bf4492890b040601561b49727123500de0c69508806b479400384e9213a00d422680db006e48fc0939107053a0154922825d0946017489182d30416467202ec033015a0b04b6e4055a13a001c8f28035089a036c14c8037247e441c019829d024e13a4814902d0dae39cc8ce80570486015492687c505b6448c09780ad0192248448e92d7122e24a402e821f157601f406e84a70a7e14f46479375191101561218057000e441c019812709d21ea4989895912ba4cac198891912de032455d830b015a127c891923905ae4b941388420806f0a6435781f9000e13a42809239220e0a7401b81190e5a060c92687c905b6448c02a80ad0192248448e92e9125223f492286c301ba143416c86fe8307001c88381190a0248e401b84e9051649143e88e73233a015c121931312b225741988919019201fc03e80ab092639644388893121244d40c1921704e2213c38a40db889a00d484e91e5000e13a406d923f024e441c01980d11242247496b891725fa1174111924504ba128c55d839b0e45088e0038035089a479484e80db220e00cc274923f024e034449092d7123a4bf422e8477237e54ec33084d9233a015c121822289b31f1436187270d5e07e41708267041e132e94d849585be1bfa23bc44d000e00d48f2909d01b6441c01984e9247e049c068892125ae247497e845d12520b1416d9123025e0b5402a80ad233a035c1218c1d073614f406e445da20e42748f2924d262646743d9924d23ca427491f8127058a0b4c891812f0b5a144460d40db800e13a42809239220e00dc08c80d11242247449292d725d2245c97e897511fa491422e919d00ae090c989924d01b646fca9d8661044511768838501247213a436482671696124c22e865d2a7654448df444d806a42748f29249220e0ae4019800709d2046406889271216247449092d7122e24944ba92fd0fc646fc27482b9089a493406dc929023200cc16d912300aa02b416a919d048601f418181dd01b51136b939313174a1a6434b919d248a48e49278267009e5b621d4d1e50842110c7204035a13a479400384e922f200d4127844d220e3a744808119247203442808921123a249491f92df25ae4bf44ba954d0cb6197423b924d07520b6c16a91232a2e467223bc11916a5113684e91e522f2093c01a800709d2492415988ab12a624945c49106874f39b4946428b8f461362143c6af03f23ba2102c4bb260506063e588dc827347948df83a72a89000634a86bd16aa2824505932b129a088c000927080d31f449e54053806e1a4c58d8f5f2ac500c69898ffd0ee1) (ReplayFast.packedGroup 6 0x1edc920418381b607cc2d040db8486060a057c2e91f3246141218d7d01e203a413f80b30b8100c64268f9900663c243fa86af03f21e74375823704fe125c736824d048e043c3d380310ec21d3473e8a9b0b961734acb4033909a1fd406d803307320cda019c7f5109a02bc06d82230066040c0fc8f090d3221ac1388319257a13242b380b3086e0c5410d825984b21e9c8de829f2205088e11b83368067036c0578103109a3c248c291e120ee438419b82372aba257448c8033092651fc36292b081b721343fa8f9901b60e646be40db9e121fd43578237051502be05787f507322402057c51111361fd44808271046e213478486af03f221ac95883191036088c06d87a72b8646f48819213021e1c64057829f086a4c3a06dc7b9115604648389087053e10d406d44c9a56217742e681f90a52132418a92a8844746148d191e120ee1e8c35f955d0e3e1e94ae1895f23b61d344ce85890a1a1dda087c223220500c67cc841b0f3a162428680310232043c06d45118fea213448082710a2124064268f090fea0cdc375c79d1f32093420d86eb0f3a091c17882ff04361d842c4850d023a00c247ec44904de0a2a186c7f511ba3c220c1c18320cd0c2e057829f12d907ce18680db12e64b5c185919b03e6490246ec6af05150c2eaa58e8c84b30c2c4b992d717f60a7c7b542418482419c8c58259230900c688190d121ae410438f803091b3273c126c24d20ee438408d91da915f0a7c38c9181237a31fc83848aba206434486b8ef120811e8e3d1918490e342143fa484d90621fd22d0d0e10b424342418c8311e112106091904090631d5c35787f7038520be3ab8a4890533cc46a547a3a3464784778907688031004173479d8f461e72406c7e30f4b1e943dd91e08fc7476c3d3923c821f043c06186e681bf1d343ad928f1246037c36a47dfa8be32223e5c7f912b51ee66318c8f119632223d9c6d5058d1c6e605871b18111ebe99892b08f5b1aacb97471b9182303a375c6eb0e3501fe022807e898333c426047a9a576231c45e8d508f47043c46088c719251e767978c8a8a9b1bc473b939089e3476c7509196847b13c48c2950523b902c611e80b123090c563ae8314893f3e6424f86bd0a9a3ecc37b879b858e4e4234cc6990f3623244668e328f3738c44658e368d2f1a5c3cd88cd118638d23cdce31118a38e23b8cc89150a1dc23b9c84f29ad1dc618a945e8edf2d5c009974481a303448ee91c904be41da064c0c922a641dc12b91dc8e9309ac224410da0ee445c8e491d923ba20cc6364007800e043483b473daaa21cf23a2c27508911cee7f18444819f033c39d45a1922241049899102848f091c83b410d8b42476a067c0cf021a445a392c86b26f51c8e0308a208e43011cb6c471b9c321c6c4144247822e4382122d1c7065e475a051c841109a4c8c05142439716091412190988483091c1218241210d091e83b8247239108f6058823d22a500ce02b80328e3b570c575471b880232ea375c3251c76230471946e79f8a3efc45e8fc68d7b3f1c7bf88c51f7d1a867c18f7d117a3e0234dcc6518ce22f463046999c32385c4638e1a8d2f386470b88c11c39029e46c88610c12029a160d6fb05824f52347c68508aa1fa4029449f97622dfc4628bbc893b127424f4661905e4a02251c649175d127e2519094893b127424f90988cbb42ec88a91210c3a444a32dc13b0312056a154d44f0551187635e86950dd25244aa446118b222e7a2c2c531094a1612307c48d0b09174e16c88728b6f0b548c2950500b108f611e90768b5b099413184768b43044488b4565a1c2041e0839116814b007400a80a4849b1134126453dab860ea2288c4491f3113c62788239048a45ca278d13d04a24662000d16d245600048c94427884e5e3c6df44efa46a4474aa0919489d7192450344d99e5612fa265d571204d11dea9f844288bb0b8c22243b1865e0ec2226c127023243f2210c2d90889001e0039097022a412a1d9d13d222645cc2d9917687631af42d543a997022efc4628bb28737011c808439984e211221b4d5d917722df445f8bb68273040409c8a348697540c9df43298ba618a4457407f926a027a019c03300fd0c2620991328583002c42c42b3969a1122145d22d038509766068c0f117a302212dc3371f31093e44c92b928d5093682081210011088e08c909a8443069c0ad421f884e4002105d0b10caa029a101c2c7124621842e586d48147028c053860d1f49060e12e8243233104e60338100821f322464788bd1921037e2e5885881b741c484d9067060a25cc4b792d725fa4b22068c0d12132096490740d184ba096c84340cf82461c92066c2d108890326064905b04ba45ca064c251049e4262058c5b7049e08e483340ad8926161a055c2690891017635c86bf2331015621a860e80a7114c65a403b892611ca01ac4a100a5001e093810f223d000e8f280350006015491f805d0076011c35780ab248a1ee40038299042a08dc132826f233a441c14e812105b6448c5b2932b12de0c2c16c8420800f479402a923f015649143dc803b00ba000c01a800709d2441c09080ad237e02bc066891d124a4bf44ba89a9060e08dc122825b233a485c0318c9b05be0cf41cc40ad8d5e011c16282db042a448c13286108157080c01dce9d22f2479401d924500aa))) (q (ReplayFast.packedGroup 6 0x3e1c44380010a6a48a2101c28d05da59dc20c4059a19200cc34686ab055e080c06f918500b2445a06fc2b1076502e6784803103fa1cb40218033066e0ea47cc807f0772015405c826f048d02e619b8f09006207f4396804300660ea47cc807f07720dfc05d827b01be02d402f82e90eba1d8449185112df602e416388588a233c2439681fd0eba248c1bf81c3164e4e745d186090b4a216424482c685d302d478483991cb1037e19b80550062010c01983b9046e3e5406f82990cba042486890c521fe1a5402c410982120ba2227d0e1022a43f206fc3371f321f2c10d803100863c240fe872d00660ea403f83b900aa0dfc11b82ed1fea113486484f101be220c227873289e3086c3b186bd0d56030c260c203055d113e2058bae87733c2434b823d01b60b1473840bb8bc202ea1d8c37b00ff1eb403f40558fbe517c63088c31919005616286af2c5a1fdc00a80548733113c5d743198d423b9c45f88c51f81091e123831910810c1600e945685d308f48c291530c3a477202ec30512e64b7c02e8781227a45b41d8916080bb49048cc922b2406017419785aa820f04740834203a1a216cc85d41f39d9e111205dc5cf0bbe1ecc42c40b98daa12d430740af97fe303c4628c0880ff080c0da404380623c24021807f015e02e41cc951081730b143518f99086e1be4a8840af8eaa3c2203fc0311e12010cb9495130fa204d478480310086544c39682c500fe02bc13884431fc6005454d40afaa223c2203fd7290fa20c2c03f8707014b1a6c05788bf1196323203fc2c50d46085400a804b00ab4dcc72c404383e6010c3a280551e121d8402a8f0903e6010c19b807f014a0ba4262858302522d2c22486c7109e3912052d51519e22034052407f83e654547848337008601a440680a52a5611241be884f00fe51f2052cd7d0dce144427884ed10ad01560f980430e8a0cdc78486a300621cb43b181f30086086c2268ff503fa157402a801d002a02ec05c8633276a220c26095510dee0ee41be80a48983130438a455d8cf602cc2ae8710893f0484084911e866f3c243ab85a085d3111435d81308553438488190d10a224b4485d40558e5a1cea021c1f31e121a8c018872d03fa0cdc02180550df20aa409482e885531be478486a30a521e6a02ac04303e60aa478485a10ec25454351869710ae144402a84c50b0604a438886c70a6218bcb0f4055901a13c427686bc808707cc1548f090b421d84a8a803105321a8c39680690a5220343ef849f09e245c48ed92330d2e010c13a894d00aa483224fc6bd0aa2127a2d0cf090062167e39684c9837e54d490a42a985520cde78480311f32132437a8b691f323c243ab821b1fea0cda288d0e121a208e486244c984a640547848f990eae086c018844d066f535ca9a88830e6507ce19b81f30ee61122226d00f20320ac47fd4337866e02c40f98f090d4600c439681fd0d2e1be4226848d8d0a14f2226c0311e121a8c19b81f301621a5c37c8277109e07f49c844378e5a07f43b187cb0a7a4a3a19bc1f3055300c4784872d03fa1f4429486a30a9907ce01881f305520cdc3ce80cf08030b5c22243379ff21112154c1f31e121a8c018872d03fa1f4429482a90dea09dc3458e6d092d0c2e185833723b6113484b43378236048483b4319823a091a154cf09016207cc01881930eae0974154844486174384226904085531cb47f180b5019d07ce784803103fa3e641b480b104a61bd41548b691f323c243ab821b1fea54d439940af99262314645403383e600ca018c031015e579c18642e993b61e6a173c8130e3a248a0c1c0470e7902be0188f090fea1abc0fc93ed015e060c0238259058209bc0da87f909321d3c101867b0a790b060238b1684b31d5c54d41839e121fd401880af27da1abc42680db0d2e09fc1ba818304b20b9c9f696770cbe106212cc2e90fee0b9c07693730831060e4268f090fea00c405793ed0d5e07e412181830ec21d3c9ea84511972248c16085ae83071fd401893ed1e1202bc426824301b61a5c13f86af03f21f2c54d92a90036060c3a680df251e248c42886d52dfa12343c44243849a20343ef4183a7da2ea49ea8a410305036e12180db230902be01893ed0fea3c2405782e904b21d8418582730e161be418c8cf30fea00c49f680af04b20c2c139870b0df204d418ccf090ec21abc0c1858d0d0a0934406877086171fd44e780af00624fb434b8f090fea1abc120922d109e51f212cc0af05d200c49f68f090fea1abc0fc821b2b2a1f2c438823704e21c2c37c8183020603c40599069251e32e42c1880d0b061af4111828b04b20a7c21a91ae8517476427691da8447160c87d90fd1f422e9a0c1c6af03f2060c3d295c30e9a16343f1418383f21f7c1d4824d251e1632057c0311e121fd4383882e80631fd401880af1df20c32057c0af0fea00c4023884d1e122a6c08cd2b1103e206c35781f90e9e0c54087d5c30b3e2e02057c7f50062213478486af11fa3e62019d1e10f3e4772018c10f006600c444d80af03e6036c17488ab2562226c78487f50d5e07e407880b3062a26bc457821a821f00c420080330062226c05781f301b621343dc88ab021e0464838830b213102be8c291a323c241dc8ee82430f3e3bc2018c033109a1fd40fc8f99083600c408180af01b609640c181f38f4e) (q (ReplayFast.packedGroup 6 0x1abc3cd403d806e070a012d5bb001900663fa82db0085005e39381f90d5e1bfa006c017001a00640348001026a09bc05880690262006600c8017001a0dfc0348f090002009404d808f04de1fd4393803d0ec2132201ec7f50e4e166ca9584c92c3e088494940259e12006400b800d012a09eca7e8b93004a0004393803d0a461e4c33c81090ec2036a084c0b30e4e4f4406e858310a21ffc65c8702807b04ac034400d804a060404a80690032005c78480010e4e1eb413f8279036a3b44041809b011e220c3ff87f9260239fcb16823d05321d8436588610b8e17242e7821701961af4084867b020608dc3c78307044625bc4b88331007a0b8c07685251002041c00684271d4d00f627784ed007a447a10bc02503023c2404a801704fe09e400c81b51cfe1d8400087270f5a3b443fc823d00d2026c3c7858283030064af38016812b006400b95e7012905060a0831c812b009478480010e4e1b0c00b80190d46060413987f503fa02520c0c0251e12000403487270d8633e43c940958f96085a034c019002e579c00c8017004a3c24000872700aa01a416d87f503f21abc04a805f04de011c13981b50ff208f436588612aa624c204ac727049a148c7ac87930b16140436186092df901a6012805500323c240008727019e010c04a875d0ec25ba403496fb0b121e3c24692f8812b009402a8043019e006400b8f0900021c9c10d87cb030209d413787f5089a3fd40fe82450eb613f411e867b0f1e1b2c2c580950116182442c88830c6600343994245802e009402a80cf1e12000400c8043030209bc10d8275219208dc39384f105f215920c0c7ad030239fc13c41818d861c2c0c084370fe909061638e88847b14f43cd42178a7a1c0200cc019004a3e6422e8000803300947cc8017042e3be401280191f31085e01280cf02561e7206dcc7d0385005e000801708ba005c01280011e121a5c05886af042e036c0238215058a0b0210bcf090e4e1b0c3c980f10a46236402a40b185b61fd200bcf09002e02c4745933a8163009405880190d2d032e06587bb0f6a4772058c0b100b23c220bdd3050fda4a3206ec0b30b06248c52640cba3b61edc91d40b1802e032c0128f0900021c9c35186c3041e1e4c4a1856727a200c4b74879a802f009478480b1002e1c6c15a80ce802f3c2405886af002e037a058c0dd0033006400040a385ce21643fc871d058d006621087f4802f037406580251e120004393955f0d86083c3c98609090e4a6c4f3801901460904058837d108e07e4a898217165a0b940098017264a0ffc0bd40a39e12000439380cb01ba557c36180250f26083c243929b0032033c38d40198d4601a4018852b0c4e18b43cd889300320acc05140dd804a3c2434b8059004a0154000823d019e0374021423d9e12000439380250d861e4c107929b00aa1a5c05880690085032e7848001279e00946be805991ba08f201ec03d019613b48db83f1232d010e02c849f0085037e11e80db008e4ce2012cf090eae3c240128351048902e686489c3047a02e415780df105a1a442db9116848b000410d89c31e121c9c26440bba3720a7c87f402581763c2400087c5004a1abc0fc882f04fe125c73682b68177000478487c504f6036c10d80250f921c9c3a887550326270c864830b03fa299c12e8c030b76248c6188fed28ce300424e9448804b0004784802505b602ec3fa420386a21fd20f9c1f90f35042614590e0820f48a487c84ed244d031e18c84590c36198a012cf09004a02ee1618258804b3c2400087c90062009205cc23d0982432203fc1a513a9017614d91b48063114c22a905c804b3c243ab87550ea200043e2803104f609e43e487270f0a1dfc3fa81fd0e6a0adc982805d06ea0dfc49182c70822216401285cf05260e6418d94aa80bb16543a881fd260a1d5c10d875504f6017404780831fea07f4063873280bb0c6410d80a50186016622790ba80a71d44393879a8063000478487c5047a00c43c280b31e121d4439381fd04a61dfc3cd40319e1200043e2823d0eae086c3aa875104a61f2439382a30f0a1dfc0598e130eea1e6a000c0012b760004194864700623c2402982c513d221ac206873280a7000401889e905ae0004784803100b208dc4ed872d03fa4ac418a89af0436513c35580532191016619b800127da096c11e869880a7016441682ae8087445c08591da802b07f43d7854708aa0b5c02940019e1200c4396800100ba0b1400a80431e1200c402e82c51d2d010e784803100ba0004162872d002a3c24018805d00020cdca8880430e5a07f44ed83b11e1254443ce8ef9019d01760008043006207f403f827b04f2125c02e8083017204a429495268173000403f804304f209ec02e8083092e00c40fe89db2a4d017605c8337000201fc021827906f6125c736803306da3a9c018841b0f3a02ec14c823d051a0b5c18f810700ba434487c832f21dd041e1229184817702e400080430532106c0198107055101fe02183370066000405c8f09006208f40fe872d15d635f403f837d197e02ec200823d064a00cc71882990836197415481090e363c946b140b980023c24018872d03e5005605a873a80033c24018801501720cdc7cc8f09006207f4396804300660ea403f83b906ea08dc13d85a10ec21af4101812905320a3407882d701da) (ReplayFast.packedGroup 6 0x3c2400081fb004a014c02e89db04d208ac132805480bb099416a87f480ab006439687f480a73c2400081fb001a0094115805500a61f744ed87510eaa1d2c320805d25f2172c30485150b09014e02a8001045607ec78487c90062014a02ad5e7001a0154036d3ed0211015600082df2bce00347f58108804b003400081fb1e121b2435180bb00aa1f144ed806d011e1c4c0128180811f01540008f090f8a276c066406d80aa3c2405d80012bd21a8c3a587572b0e004c00e8215079a1fd202acf090176000436482190d461c4400681fb00da023c4ed88ff004a0152047c6c904321a8c388860903f61c9c596955f01ba0b7c37f848d12464c941a2808e80db000478480bb0d920864a3c806d2b0e008c36482190d46043406f876f0fe901b6ac380230d92086435187110c1207ec3938b2d2abe248c03640bb801a00040fd8f0904da036c05d87c50fa21c1c4ed800703031ebc05240bb81b60004136800d017606040c1c0cf016106064ed800104da3c2435186c9001a07ec47f8109819e015205dc0db00023c2435186c903f61c9c05d40db8e920002066c6a303f61d2c2a6405d858e38f200ac647000256ec4358fbb002a0ca418493ed25621a6412d85cd0192018c59c401590d656ec0008f090e4e0b7c06e8feb1162513c34c88212b1a0322006c00d00ba421400a40a38e96006202ed5ff00b9025606687f4811f07ec36487110c12090202ec0db00ba00340008f09011e27a418482d10fea4fb408c82112562004c3688234811f036c02e89db001a00040fd8f091f321a5c08481810066060c39695110192025410d87cb089a3fd40c5823310320b1c345928f2a4a38f405186090a62160c047418b8702018c3069752812b3c24a8882d10e5a276c0c081fb0eba0a3c146818b04660cf404a418b93b60324265838100c607ec306818b1436165c59c41839e120004006805d13b6036c7cc810903021fd4175833f0256018c11a86d1030506060fd86c90d46213c9c8410981b6003434b8f9900ba276c00081fb1e121eb408681b501a2018c39087f50e5a248c4309551008a4a4c2cf408f821214bc047410d8f5a276c0fd86c90e221824120874f0e5a39cc3fa40db8002033406d4109a3b645c4128923a81bf1cb40fd86c90f36086206dc00d0619032e46e87f480bb00340008f0900ba1f2409782d5056a1fd202ec00105aa1b3c784872703f61fd4357805d017703747cc848d0f35017600082df0889003600680cb0001005e8b7805d23b1003606f8001001a099400acf090436167c4e1400d9e12003400b80df0892086c5258795046e040c09794590fa215fc1409303021a00d400a8f090e5a4c0c00081fb04560b441438019043e031c91b92352416489c4198039913e3e7a01ac10d017600d406d8833086a00e408440c78cc6031c7bb88bd1ee9042634986ed0dd2128435c909a806b00d487d40dfabfe003206dd21321e2552c8d74035a46e552c8da401780020b543fa800d1e1200043e48265025d00360068017000227a416880350173098c3fa403581723c24000800d002e4ac436881fb13b6206c9478315043617742e6886b29a627a49f6810305a2036c3b196f70fea08dc000826704ca4aa401984cd021a023c2c190972466447c91d80352479036e357944f0d56036a06ec6cf03f61e4424a4017801a00043678f090f220b5416f801681b711c43308e80817356ec006409592460b1c0bd400d80023c241158095001a036c0fd89db1f321f2c94780b90fea1cb421b82c70e021ab43d680a31c7a09a4298812f094a160a05cc1fb13b61f2c94786af04ce0994131868b025e1cac95480b881b7000400689db045207ec2e0844881732ccc9d69614801b000478482d5001a1fd2051c5cb0bba549204ac001045607ec78480950fea1cb416a82d113b6028c7cc80b90032032e134812a817309b409540a388860e9c24b4095800209940954019858e06d2006c26304ce1abc11581fb0e4e16b47cc81b50ff208f2000c00d00021e0c00c4059856a3c22012c043098a033a00cc019004a3c2402c800d00023c2406d8f09000200347f580950d5e0b643fa40959e1200040068019017203749e896e9012a028c02180cb01be302a051c00d00323c2400087270b125bec3c580df014502560008f09001a006405c93d12dd21c9c361809500023c240068019017203743c8858881bb3c24000800d01b604c400c80251e12037402cc25b00b21a6206ec019001a3c2400080b901b6037205cc75b0ec2421405c87f481bb3c24000800d10d603741e293d081bb3c24000800d00320424393875d2dd21e441f787f901b90426abe820e81b71e443c682e305b6005e00b87f481731e4405981fd0ba50256018879a811f3e847d98fbf0a6a3f3a00cc025001a000478487910f1a023c04a80b10172162400c804305c6005a05cc78d0f221c9c3ad80b9002e1bfc0fe87f481731d8417182d90406033a058c7b90162231ca3b40b198c223246454095800200343c880b30f1a21ac7848727012a02c4458801710361fd40fe82db0dfe4a34a2786ab0436032c05c40b185c604c204ac001001a1e343c88f090e4e02543fa81fd05b21bfc3ad961717250256000800d0f221e34784801705c63a5c3b09618811f0004006879101661e3478487271fd60b643fa81f900d3)))) (q (q (ReplayFast.packedGroup 6 0x28c20d88e71172032c445888111c6234c1ec80d701c23c0417b8107021a2834940410d87a20ef40868f6d023210e41ed83dd2e723cca08cd2b71f7258e47ea853f178257740d2899f1342272408c8fc926b63f7c99a96bd02a2284a08cc1a5127215dc587802509a6034c9c6410dac724adcb8a810d133e10e41ed9739209d04362148a0d02133c34827881125b60e7c7ae410783ce30da070c8e303ba364206dc1dd1bcd032e05188e319d9031e4048bc28147028c413841b11ce22e4321888b111a220446983d107b2035c06381a52bba032c066836501a24adc333963901b6041c2c885fb19a22bec56c8a4f25ba19b433a8743092203841c283431739041e39f8365104e106c3218a0d034a0e149b48d01204a05c40ad86330096037696e874281b70bdc77380b91e8a29447a740d1819a0d9406583d103ce30e405c8c26819b032c06680a5904e0292066c3d119de02e466e40cbabba06941ec83d1104e106c3218ceb06ca032c95b8667019a334457d96bd15b2293c0a892dd0cea00bc3a180e1035e0d041c240cd9dc64adc0d28eb91e06588452a8ef526b63b5a065cceb03ce30d2063c8e707b20f444698881111a222c413841b1172190c32580c7256e058c78b80d10196033439f80db01ba16442fd820915f65af443c8a4f02b24d9c33783c30e86037eb78838a81bb3c5c6c98809017236945fe8daa81b7106c6d0838508324862068c8b90836058c6c740c787a2234c45c864b018e032c1b280cd001e079c067cbf901722fa2066c3651dce02e40ee8da68197032c0078caf1e2e02e464e40cb9dce341c7c780b88193077406440c78c9622e405d80c7001e03260f38bf4818f079c63c40bb9956003c69a40b987c25bd2051c8d311ce22e444683d901ae02540518cef03ba079c6c99715187102ae0ee8bf881470f641e880a306ca079c05597150163309c1f0962114ba269cb278c348157028c0f381dd06ca413448280ab015f15dc09a40ab97ea2fa45f683e110d20ce2051d04d077a028c0538bcb2c7215dc2858033160e4aa41ed8af119ba588452e89a708725ab46758a5119c9029e41382f519ba0f84b108a5d134e10e4052ca0d0021028e20d809f1796058c6508cab19060bdc5288ca4813f078464c40959102222c32185fb10f25af432984fb036e2b62047c63906d501ee1f68c4a80db28341c24069824a41ec08f903c80bb4d6c52a405983ce2fe202ac115024240ea029c11b2171010e6e1800f1f0500e65a88c9e806b07746f54033ac964a0a018cd2303b6370a012d37d0ca5005e00b801983ce0784656401797ba00560ee8bf6801b003403a80791a5d0036639807b17b9001e5168bc48007000c000c001000e003478482d301950036003800105a60094000800705a602e4003800105c20b7400a800d002e08ac16987f5046e00041338f090d5e00643ca800103f6151c3aa87570e960da4052831904361a2c14380c30fc232e486b90ff21f6440ca4b81f50e3e1462006c001000e0b4c05c8001000e0b4c3fa8f09000207ec1158267001a028c00d8258801b000413381b5000e0b8401982dd116a005400b822b03f63c241d487ff0ff24a3c0068242802b000400a8006802f000400382d30172005a00cc9e91f31005e000800705a6009407880b305ba07ec784801710e61abc8be40178002001c1698025003200547cc801710620a0200bc001000e00541698025003207ec11580f101663c247cc92f71cda1d5c10d8755044e0b7423c87091476005cb3680c6804b09943fa40198032000400382d301710066000800705ba0b8445a801501e202cc076822b044e0b4c0fd8f090f5a4c140128033050206d405180190ff21d343a781b325521af44438b330b06041a012c22705a611e43fa401585ba1112006c9b527a9001e784800103f600340038025006a033c01880150eaa1d5c029821b04a60c6417880c321c100560008f091f32005435795930e9e037408c4035814a014c0584025800200940188034804b00e40188007004a00340678f092b761d5c02e825c8073000401880072b7600343ce80cf006b016404a40318002001c012800d03f63c24018826504d200d43aa875700a6086c02a8443014a0c6406184430086432475990e10f92525c17a80392205015616887f4806b00040188265000e00d47cc87f505aa0b444f44035800202ac018c001000e009400681fb1e1200c401a8053019e0292029c78313b61eba01ac74b0eae1d5411581fb006a098c24b87f51cda0b544ed92f6806b033c10d8795045608dc14084770886276c3ee82d1050e26d401a4031800e00340c18007001a56ec067879c800f3c24000800d004a014c00382b50062276c03187f50e5a0154a83809f008a070a02ac1fb0f5a006449180a68063018c16a8c9b25b20e6c3fa4007804a014c003803100aa033c4ed800d000207ec78487570f5e02bc02eca4901910156018805300023c2441780948063001c006806d019e001c012803300a600347848c0b19120324068837d2a222f6c17583ff03be2fd2003c053004a00340008f090d9e0b5402a87c90f0600c4003805d015e0324357872703e501760008f0928f208d4009933b0fe9015600086cf1e121c9c02981fb00aa008c339823501ba51e4246405580020b543678f090e4e07ec03487f480a7) (q (ReplayFast.packedGroup 6 0xc41eb80a311ce3b22018c069256e0f5c01883550146239c45c86430c96222c446888111c6234c1e883d91c8202bc03e8591291e58f4b5e8a4f021a037c0db866d1d863b04956873f01c101f695b835500fa031c2b5963900de089c6c1873f02c6414c76c8f91213e54a2063c35500fa037c95b86430c9604347618ec10e7e414c06381b70cca18cc27380e181c21dac0ec8042821b34846918d171a2a34644e68d0280fb01f406290c2815f02bc03440c7830a3fca034c0a307ae00c41aa806900fa238c50680de80d30f6408e83d700620d5405188e71172192c446888111c6234c1e88223021a031c034411d91c60472091c63f153104761ec811d209a0f5c01883550146239c45c8e41111a220446983d11e2a048c03e8ec902be30a48498ecc824739041aa810d018e3b24091815f97a2348c68a8d190ece2772086ce4106aa060406f84190219048eb598d82823b0f5c0518eca822732640078ce281cf30b40078be481c3061485b40dfa1524a0206ace1b02c63562063c607282d01f630393dc8063234c018406f9e6a3482036c1db1b8100c605183d711ce3b24471803080af015cbac974e80af048c089811d207500c6018806f07ae223444083d901ae01b40d280e7037500c61eb80a311ce22e447183d1006201f447188b907ae0f4405188e700de222c44683d901ae015c2fd8209012a21e423f96bd15f605649b380de80fb430c95b864b018a04d409585330ad615dc069807d0086360c0b1815f07da07d47c440c58c9654e4062804380863e7a062d539044e2c942b585330c0e4adc0818c2f02c629b40d182ab1f1101f60638d2080f700e4020822280d300e4020c1db1b0500c61ec80d707a22204446888b0c8600c4b5e8afb036e07ec5ec403191ce0f5c037888d11020f441ec80d71172028c44588e300ae01f402092a91852038439f8031037618bc284821680630f6406b888d1172028c1eb88e307a230a4070873f05f201bc47388811116015c03e838b0082098c0fc8643028a06dc3fb92790cca24d40258671127619b414b817302b6165c31980690c9e00c410f83430bc6147c3c9975a806300c41ed90cf03e60d4c82681db100e36d40d98dc08083035c03e838b2de2035c5ec81fd00fa0e2c06281bb03520eac33786770d0203543868603209a194c5c389d7254605cc78782d700821cfc10b4041808201ec070c2f92ebd03165ec92dd0c8606dc3328633052e08d433786770e7e1c34826821680fb190c303816f06e6065cbb381b701c1015e3258385070610640c0817d0c0e08cc08192b71272089c39f81ef128e245c8508103046e4424062807d0d3a015c892919f047a098c1204041a4b6494c9038041226d09065e782d304f508f6138826b179e0b6cb65866f29cd08ce1198c28846b40845749004846710640c0821f843e0474091904284573564ab58e0884433b147568e9b1d7e3b0c2f481a30ac5087e871811720f101be1eb80a300de087c61480ed0255037606b864315b22bec06e421f87b2087c06b41b5836a0474091903e80df0f4403783d7014622e447183d901ae087c1108c671f3e058c6e1422187b2035c10f8220844f3e040b18db684430f6406b88e3111a0f5c05188b9077a0882111d76118c908861ed8aff05060b5c0958c6517d6312c81b81a310d21c3a10fc2f9036908662e1851a842f434c6db406f87a201bc0ea9283034a223444083d901ae577443b92dd016e06940dd874303f2012c795418183025614789407b80f6319a037c3d100dd080e0ed8cde83f74b7456c406f87b2035c44683d701463b3403792190e7e07ec0578ec083f74224614811721e504363218607021a2c920fac1a3101e072a03dc07b17d50606422818083e7340c1f68c9e824b049465641b5a0ea045c86f41b38ab21b7c03b890d130d067643483eb0b69062e2fa83388307039484740c79a4634540638d188303559c6cb41259aa60fb4688412183ba36c208fc1e719d5046e0f38cee80b3077402c40bb8176353a08ccd5103ba37a2084c1e719c5032e0658be5020f079c64c40cb83ba07845e540c98196032465540cb83ba07845ed40a38146239c45c888b111a220447183d107b2035c065897f01cf4c5c9f195dd02a6053c16b93f703f22f62065c47f2b5a0ef406580e705ee041ca9c8ee70e7e364cad6841b2a723b9c592856b256e14cc0b18fdf1eda3ee47ea863907be116426a84f31306271c0a289a7032a0d5421c4107ab5a032c6c995ad01963d2a073c41b1fce37a40b1882a819711fc59285332b5a181c32183bd01960bdc0839539256e15ac084816f0846065c0ce814506aa046c3e981191bba2b046e880e71b91046e95b841b02c60f9c21c899f1342272421486ef0236116c7d48fcb2a5e3ef208dcf5d1eaa290c7a6410985ee3684084805b06b6046605c8a288213042452a8a5d0dde269c21c8355032a3bdc7728ad31db1041e17b810702de065c0ce81b706e60386ac080e0820f0bdc20d83bd1b42106408683550872041c4cf842902324b6c6c041199b2a58846cf410d832a06740a981b7127617542ef816d0c664b745e781f925524e6cbc384d7099a1482083c2f70872267c214810725b6078461341079d32588475440cb8196106c6c781631e0103865ec92dd0c66402c81082bf1fed032e7058d8e8147) (ReplayFast.packedGroup 6 0x41fc15387ab0f32415c83e90810d521b0c6934095804a01640f3804700fa01dc1ec8e4105f2420a03ec02503ce4a6475f407b804a308a037cda10301011e01286570aea079c764403389fa247a018c0250fcd00aea36802591c600ac95b8025006223ac023807b006602349bc8b250ad6160429981292b5a181c45c864b0146058c63883d1018a3d02019c8e3256e345468b88b90c9600e469080332c720f6c68c847b11a658e468c88b91a4620244e088e71a3d00ae469802b03f6238c018802b164a00945b9804711d622e4325888d1102239c1ec8e4100de2c7c03e82231d82030c6c18c71001e1cfc7ba8f9108b2443203ed5dd2e1501be02388eb07b23904473888d0056009445c864b2c9a090c11180431d8201bc9008c7080df36e46dd8dbf0c720332015c07b008e23ac0158827018d00ae012807b008e23ac45c864b005600e2012c07b008e23ac45c807d2a7224e42bb8605004a01ba03ec8d311c6239c03d804711d600c445c888d07a20f6404a8a7700fa337c3038b25165214cc2b78ec9015e31947cf8f751e823e2443483ed01b208640fa40af8a660ef406e80af1d9a07647208c5b13c2068c81b83ed14aa2634123828317b10376766822118b502be76481c51c820614bb2972b19e22d1caaa911b18520364761407d808e23ac473807b006222e403e8607164a2ca4299856f0486028a03ec059193d01ee0be804711d6190c057888b111a22041e883d91c8201ec95b80dd02be16442fd807c82bf4adc02388eb07b239041e888d311c6223401888b90c964e240af82270086430c39f8d8302c63e447ba845900d2152c7c4856b24c1057e0af803081bb239c02388eb1d9101ee02388eb11a6238c057817d1172192c015807a819b13543b584f6815f011c47580af111a0f441ec81d51c8102be473817d008e23ac0188059111a234c8268f152d225acc0578dc317d636e40eb8db480b34134010404791c600c4475804711ce01640b880dd0c96033411e95ad2a7208d211ec8b911a6354c0b18cae819b234c0188059025208f40b888e7008e22e46a9888b111a22041ec80cd01ad037645c80dd02c60904ad681291bd109064698d50823b069408e84be82e3238c0ee804702e2234c6c9417182fa01644758031034a223444083d102e108f6b8a8058804b03b401240dd91c6234c7f3405991a6016206dd5ad019503460ee8bf480b3011c475864b00b205f406d80d111c6037411acee71b2629cc78240dd8c963142068c0db11ce011c06840db84860162068cc9103c237a202cc0d1008e016467740d191c600ae01880212c9a02cc445888100564dba023c8eb0062190c44d80d1046a03744738a7d01b6025c0468081111a220447183d107b2035c8038e931ce22f6402381fd083228dc951818d0481036e47380dd046a4adc0688031047a0f4444688e307b2035c06d8245291e15ac9c4824d03ba34bc69b8d450a961cfc9f3424d9b923744682854b0e7e4982122c24503ba34446978d3f1fe234da122cdb11b92375c7f88dd081b7036c6a7423d846a22341e883d903aa035a06ec235006204a447180dc82532c9409493e281bb0f6411a81a501a223ac018888d11020f44506815f25020e1406e423581a223ac01888b90c86223444088e711c60f441ec80d7047a181c5928243200e08d444d8047083205bc11a9007008e0ef412281a1036e06140cc8e7106aa2f6421c8283133e262c1238db103c2315a123c8690741091628181bb031a09045ec81f91ce238140ec809d010e26642c384d70c65090696e82d115c5011e8f590e304820afc15681a922aa4694023969484874c5c1ec93e305ae2204aee888d0062069406b81bb17b207e473881d9013a5c2a11ec0d111c62204445889b0062190c11e893b002e00ae02286430042180cb26904d0ca612f425a887902b61994015859719ee13ac33b867f141a2092120d01d21c647ac31982ad25ba469211ec0d111c64dbc00b42359ee60bd46474233851e59d20ecc04503f239c40ec80872ed9076695487530a1106160b783730331034647580311172190c41380d1030a2c940fd81d9256e058c04b808d0102160438a87d314fa223444083d107b2035c7388bd903fa4b749518633046a400c15c901e83f7222c23f41d987a2061406880311172192c1de88e707b2035c0ec81fb046607840734233904e2f946c58d871f5a363c959863909f107ee59285330c960274b2682fb03f6003c1f3823306c637da119c439133e10a4b108eb083f72b9411983e103f508ce6d48da71b5e20fc6ab41d987b2035c473888d030a2c94299860701a222e478a856f03b207845768c3483b32f946c28d8903b2363a0fdd62114ba269c05c963f17e9076617a8a5080fb39f403e8a4e830b23ac068818507a20f6406b88e71172058c78b81d903df02e46c741d982c636020eac5770a162c1c9548bd8830b034406540cf83ba033a068c55707a2226c41381a511d600c4068888d110205c61ec8a0d02be0e1400880dc82bf06949b4811d837605c48d540d1806222e401090ab209a222c446888107b2034406b410d96021c5a010c1a50042008c9ab4021834a4d5c18280130042017c26c40e186ae10e203ec66f00f9031e4718d20815f238c6e040a3985e370a019c1d5025200ca03ec3c317b101a60d182aa8063))) (q (ReplayFast.packedGroup 6 0xad631b948a85675b141e9818d03090ac63f38ddc855f076c12e429582aa083414a42ab9ece36b40078f50855315ccb8e429f853e30c2151c1db1a9d0a7e63d8c7303a2334a14dc1db18ad0a5682292a284e309c461b428f984e0a360f18d8084831544120428b9ece22ec7b442879022171213cc8bb2cf109d629995ae84e714cc9b5424383c6355211bc237048509c60f18d9084db15ec55e426b8f5220a2133ccc1198622ec65f42398472099cb8190be84d34a2c41e423984ce418411c906c84cf420cb81915e84cb1404167425d9a9632a40078d3284b72b9c6b04259829238aa129c1491a69094625b8bf8849b378cacf8de4848b47e47008f010dc63b62113c0b301e2089a121c6e5073908f611e94b91bd509062ad8dce847b22f44608de6846b037c6eb42278ce61a3a038c0fd00e1088e94d8e7484432fd44608bf884334ae4390819480e3123c03841fb80f23e8a0e6c0b314f207344ed40d78c1a41ac40a969f24fa035c42c41ef963256c479041d991823b320ebc37710324b1a0eac8551401074e4be85550dc64f220e8d5732ead06168ba812a8303205c9aa4171987222f461b41698c9652fa0afc70509e9050e2aa86df26d504a662b92db188d046629c843280bb14d402e40b9917602e208bc8d10f5d033646180cc8227289c5b940df91820cb2018c5350061004600880de81cf0ddc1a640e1802a070a06ec86d0821036600a967e81af1bc40b440d18d061392067c9db14d103361f0874081930dcc1a440c791c21bf2062c5d90e5d030e11b86dc817703fc05993f68163270c72c82ba800322e400040af91a2223c3a8874b064d02ae17780e0814f15544be951913ea201c2df89b9276502963ac940681471e1484840918afe02446ff409f95fa2be4501404183ca010204ad0dd057e453a048c57f0121023e1b3905080f707746d6404183d63272012c2950e6d0066b5d85df138900561eb80250fce023c1ec80d70032009400a807b2162337c0208ec10caa30a475f8ec51d923c9c2a5873f03623b0c3b2803080835c14020407b811e006400a9705004a42c49ae807a811f00943f383d901ae00640128015011e025404f89572e0a42c432580a31932029495b8f270cae06c42998765014e1cfc5398d451a5e00c469f40a79a9e34b46a180bb00ba34f2052cbdb14e62f72051cd3719462f545558d34813f42c49ae8bca812b023c00c80152e0a0094858809e811f079c04783ad03ba009400a80192e0a0f6406b8095014610ac6c88d8f17ca36147d692b311921cfc793854b24d24994ba4926c81475c140ee8d86812b006400a970526ba07745f2408f804a195203dc0591851017622c85e908f61672018c4590c7200c2023c515008d01660208cde808f32e42378bce803300944ab8018806714d481189bf253900ae69080c71a9d00660128015005600644c98f270fce195c29983d107b20f5c06b8f05256e3b940198f911f5e3f6c7e58ff11ec500ce95b8ee50c723b647808eef08b21dac39f803188f6285200cc019186e00ae1eb8019002a0094858802b07a20f6406b80330062264c0238ecd11920462023c8bf11763b22018c025002a006401583d107b2035c01990b100622fe45ef81dd18cd00ce85880331326058c6c98d83107207bc6c040338c96039a015c025259606942e781d101da00949658603002a17ec00c83d1005630e2018c8bf185100ae6148c2d186206946138c2b00ba588200cc3d7004a42c400c8ecb0032337c01287e700323b3400c8ec5004a005400c802b11763b041ec86551d7e01dc72080c30bf2023c7618d471d9100ae00c8015004a00c41ec87e70caa3b1475f8e41018600aa018c0151d8100ae03b8459208e4e24887401982060054012801903ce0f6400b8cd705ea34dc32b92cb034a173c2fd86030db207446a28d2f01a611648f880c71a9e15a469f847b2e1a284200cc3d1002a00941de81e707b2035c00c88bf19dd006667782f50c96044c96585cf25060f6c0528439133e10a4b108cdc802b009485880251b320f5c00c8c29004a255c00c8bcb003200cc0188015119200ac06840318066006400a8019008e00c4618858f006601ec0129299005607745f68bf10f4218f423d84a72d422f9a019c047004a190c32b92cb034a050c2e385cf03a612fc1ec803301ae00441c282d715fd011e00c804700b202ac45f801480b30f6406b83d10056034400b8365019d011e00c80250c86195c96581a50aea171c2e781d3097e011c1ec803305ae035c17b805911923dba02cd1ad23f60ab487640479922323c45f836507a20f640588c1e8033011c66f83ad012a009494c80470f2a016421580a3014e232400c40a783c21e5495a883924465a841c24059812a009494c804700f61d9c18080c700b2029c0f080af1949016604a8301004a016406240c79192230c6a940c5a106045c87640af995e19f465640a783c2328204ac3ad012a028c01580c8814700c4012865700b2050c008901b036902560238095075a0094051946d1aa1028e01288bf28da353a04ac047004a0ef41e883d901ae0eb404a81e128da32aa04ac6570aea35440538d4e808f079c023804080fb3ddc45d8f74808f079c0238795004a190c32b92cb034a01642e385cd0b9e18140e881d3012a01f403b83d90066390416b82f920de) (q (ReplayFast.packedGroup 6 0x8c4a45828c846308c40b4424d901217c49b586171eb501d62ad8adb03d256bc6568ddd00ea093211ec129001a08f4b8d944517e508f60ce8129001a28641ea958b2e360f24220844904422f9c5fb8bf517f22fa41ed8bef101617c415a419d87aa235411b412987aa04a44728236825300341ea958b001a51140948efd001a51140ce412983c604a20cec12907aa00340f1800f088211241108ee082530f5409488eb046d04a60068a19186a56ec1ea800d033a324c6458a891516077c5ee83c908821124094822114b631ec431854f2d0e56bc639823d18610676add9499001a0f241ea84410892088450c81c5033a17c41298c49187630fc31b8eb484a756eca4c85f1001a286416a8c2684431d840df966f2526225ca02977f059e0b34a8184bd0976088495c425191663b9a126c3f7052a287a11ec29507ed08de0068448846b0d9c1ae8cda84630f4c921422185a209fa100c6f9275107d60458aa08323021c9d841818c12060201bc8170c124d82006c3d3001a5b14b0f81a7006e0df41bd88e5126e11143ff91ab030900de0758036824b09bc067c12b142603c40594037801a0f4c01b844505660fe41c34037ad8a00dc44492b92d8500de46a88eb087a22e400682b72c3e069c31296c5028a0f4cb749697032659dca9a835525f61d7491682cb03220494145825b04ba07d443483870402538401b839729622c8409580cf0b6201cc3b285e51dfa20244508a5713fe24b441e91ed0fa508060ad85ed008a04ac09a80d301e20b4c29990630402378c7ec8fd11fc201a47e04201901220f492c8a3d1bc25bac6ea41f5876a3792092c3d3001a5b14b4b96e92c3e18940d388d52a6a4bec3ae922d05960644475843d11720adc0d081932cee0d5420d8387024a07d4a708045025604d406980f105a614cc0ef82011bba37ac11a8de6840305a410082591aae35746b384831abd080683182211b2507d639c961f034e1894b3b835502b600dc1cb94b1164204c406785330eca08040fa823d1012077c3e996e51ab908062f981df0fa637446f387bd2a1a4a2201bc02308a202ccb7380f1006e04aa0fac5f30e72587c0d386252cee0e5ca588b210262033c299876503ea202411b41f583be372c6f48dd319025a1a092d61f0c56189497d82cb05061ce4b7496972cee082c1cb820129c20114095813501a603c41698cb10b0614cc2f69063140212cc0ae8231195a354c0928d4f1a2207d469f423184a63374128828f19dd080610581a70c4a06840b9815b254652c45908231025604c406785b106a601cc29987650bca0c3c1268253040258d46618cb324b23252126cd53024a34dc688886907462e44944420184a6080437085bf10121ef469889bd146508f60ef8d66846f08dc43488a114ae27fc41e81df0fa508de11b81df26d618dc6d3420bab7a2a42100c2530dc209a43de419186de5aac0c881890db611b2006c3d30d6e00320a4c7e50bc500361e9800d11d21d5c190889910da052442787fd059a3a8c3eb414981d600340a483f9175905a631b86351dbd05260b48386801b05a41e995352b7600341b8837b074a239415b8149040216642ff87ff2a5616bc736889d1132542c026847303a22b5454781e914c508066c6959b2d82327465186131956329c62286371182179c4088394829300341bd82b711ca0e941b895bb02d20f4ca9a81490bfe1ffca9585af1cda2264228950b009a11cc0e894b7150107463a7928d124653da0a4c14903c6528a0a4cc31186656742f3863518a6077c5ef861317b631144608392801b03ac00640758ec25dfc0df92930b524bea006d5bb02d20f4c15b800d00ea53c44c88cf511d6180c261820b28ce1f4c0a48425216a42945498d05117620ec6e784591bb505265fc8be117ee2fd45f78c3104f22fb203ac00d056e56ec0b483d306aa07440a48de51bc637846548dcd1ac2093440482ff0dc217e403a8553107a4a54522873912c2098410082ce82930d54add82b7001a07440b48bc7047a0d5420d947b04ce05246e742678ab61b840f48251994632bc31b822190124daa0e8cbf317f22f845fb8bf517de088440486e10a9e5b92006c2b72b7605a4a9a835503a2094432594f1132233d447585e50c06130c105826b001a521c70081db198658d41339258801b0f4ca33835504e2003415181db1a6e351469786e319a509c613881db1a6a350c69680790dca334a138c6e1051e076c138428f91764962138cd39189a34c2135c28f04d60a6c688426b84d609c2147c1db1a1d09ae45d826a84e3076c689426b801e076c683425182d256ec0e882b703c60abc0ed826a83a356ec0b483d32a6a0d54138864b29e2264467a88eb056e179430184c30416519c14781d118065df470841d183a2323c006829e83a330d40e894af24b20942147cc5918ae31541608c4e84e356ec0b482b7296e067615f8c8a82d30f4c1be816911d21d5c1908bad2bfa2264166886d07ee0b6443d880482d356ecb17836f06f20df4a9a835508360ae414781691b1a3bf477094a7001d05a60b48271033a35fc0f18c24833b20d42f882dd05aa364c0ce8d5485ab0fa40f182d485bb052477142d5986a30b461c82b58a9e0ad2160c8bb001d0afe3ce82f317e50a3e147828b9eca0a2c15542b986f20ade1e981bf0ec2070c97d92b9059d) (ReplayFast.packedGroup 6 0xa2e00d802d0d120b6411e89da851300f410d8231050609e4059845108aa1a0434286890cf619cc5c08b7d16ee570ca958b7b27fa59545ba4125843609ac0e182cf003600b43448673024a48b2137c673245a0dfc9d1426b8166191400d84550b2600b4014802304d6578c806426b80ea006c339826a807b09e410d82310d0219cc00687630166006c22a802d0d1200a4011826f201a595411e83f3079604ac1bd803c850729f410d42798436099e22989510165086e133821b04f22aa453083ad03da2ad213cc3ad04ce086c13c8dc714f509e613381e70e8d09c6b008a65066a2a42137c00d00ea006c339930717b109ae983894084cf0f5c10d826684d30a747b090ec84cf1144a9593a30385086eb0e821a84a729941298aca84c300540df421b84360eb4b80425985420b3403a424d849a2994129c1ed15ad0936586876c844b10c4000421b803600b434480bb27c5043e53d890316f903e634086850d1219ec339810e80eb03e472080752b76393a0fdc647225d03e607c83f4833f5384bc1415790d6233c1c8409f834a34ac0598e8680eb0fd403a81df078e35a203ac3f500ea067c04f40a38be2581a03ac0a31c8201d472383f504361804a878155066610ecb83845103f6040c0f18abf1ad635b496d8a5714b627fc43182251ae2055c603824d06f206441eb92f2849b35bc10d8ded284237141be8d7a844b0fd410d86370aa219342f8944b1af507ee60880a31c8201d47238aef2a1e1144bc183d729c1028e1fa81eb03ca027e0fd8d6900ea5c24723407580ea39041fa81eb013e028c0fdc3c7192d028e04f8d6907ea01d472081ed034a4f8c2428a6f14d6216a04fc0751c8207941fa407580ea390c0fd809f172a094c05141fb81460fd40cfc1df1989028e04f869f1ad1027ea9a809f0146067c0c98ea6833f0fd42f386350b1e18ec10d8811033e064c73292db07d6296ca4580fb078e35e20cfc07507ea179c31a821b033e19344f8842925b6399472f857f03f5067e03a83f50c6a163c31d821b0a66064c7378e651d064b6c2438a55033e52546bc419f90d220440cf41fb87ea397c73094951ada077c0998cc881470fd411283f50c6a179c130881104360faca45809f0146151431d858f25b6296c07d893317c503ee14481670346072c28789b281470fd431a85e71022086c1f5948b0a664b6c52a886900ea163c31d80fb183e306c60b848701462f8c0cfc16703465bb40cf40fb87ea078c0f480fb1ae6155c66740fb87ea18d42f3881104360faca45855103d2078c03a81fb1c8628fc94d8b09161635e466a80fb2e2107ee6b885571999027e1fa809f03f6027c03a8e53049a0f1c6b5424d9ca221a41fa85e70c6a163c31d821b04b2569c0d1824d0c9a5ac44f885c3127a278c0e481cb09a64e5472b424d81322bdc57a83f50a66153c2a1812d1caa119c72b409f813e38fa111c8e52b9d027e408807507ea179c31a821b25b60fac52a8a5b29161bbc14485330ab6153c2a183d718220f1c04f80b3160635cc0df81df2dc2069c0d48ccf01a6286c096409f87ea179c31a8599013e39a46b881df2dc2333406996ab0445027e0e18e9f11e101d6a468075013e0fd431a821b049a25f44f8842904c24b6c112cc1512660892130c3f503f7304c0f189331ad501d6a46869f013e09342cc807507f207ec6f6849723a507ee5f183f50c6a086c4be89f7145e27d44dc85550f2a124c2f3864b05fe1b8c0fd87c308ae116439c84db1ae101d612683f50c6a086c4be89f1013e10a42aa84930bce09840f181df206e5ac45e48c21100e0fe4306837d00ea5dc2130d59907e908960f18d6c813f027c1fa8635043609344be89f108520f5c1e382251af609840ef8cd707f222b2130c3c70436272ca468e66844b0f5c1fa864b11ca11241be8402813f0fd431a821b049a20240a1835507ae11041fa8635043609344be89f513fe20241eb814306aa08943f887f30fde040c2aa841b0bce0f6ca8c948b29c621944338769112e0fe41f9809f0e7239444b989ab1da60c0a12cd0ad07e909367258193049a094e9b183f4849b24cc6b4424191523f5c5114221802a1ada0eac1d504710676333952681cb005467f40c9a542504407283c0814b3afc7648ecd1d861864765407587f20322006c07503260032013c0a5037d00360068241001a094c0ce802707aa003422496770882088411acefd220236320cec00d11d657c2013d67704b2009c1ea800d2c225302013c3d5001a562c325819d294e0964133882707aa01d4006961d2d8a59dc22094e1004e0544b74826107b608f4b528131025653242998085048a3a5411a824c84cf09641ea8075001a5874b6284412d2e06fcb748935034e00bc022804b025656a40c2426199de59dca66425b95862b14017425980ea0f540df81a72dd25a5cb0e96ab08d9094e47295f0848322e4af84213903205bc10993bb1b3908f60789038846f297c154423188a223c4059407587aa01d445c823682534c144b1407587aa0034b08800d288a04a403a83d529bd023e2fc808e80eb08f4094800d14320f54add958b2e360f246c982311bce2b746cf8db1087e01d2118c3d5001a2864094823d2b765c6c1e48441089208846c9824107b608c412986371b0d094e40485f10c96522c6294231801a286440485f10482))))) (q (q (q (ReplayFast.packedGroup 6 0x5a600d8d550dc22b0cbc18d8b0c6a043c6c2860b01323dec93a8d89029e08f42a1812d2b5e15cc4fb8d87145e4842087c1d302861d9440394fb0826268a066c41b1556058c4658efa80a3006c0fe94508053292412c4023801a01d41eb96ab2d2e008c1bc82112a6a02c2011c0a107ae5a5c028802900461122014c01b07e6067c0068075005242bc4a08e21218100a600d800d1cf2025c1e082290051008e1f983d71112008a050c00d00ea0f5c0fc81fd138501461eb8222808f006c0508b37021e183401283d706fa3f5cb558964804b006c050810f0c1a2cdc76385572896363408b8eff07ce00949b9831327e64a4c75b8ea5083237f403a83bf0156033445c8efb02d242cc0cb885d02da06eca01862f254659ec4ca804700a105a600d8a3681a3006c3068240804b006c0508b37021e512c306814f2a6a05a40b7938106ee0edc40c8b3f00e61ac44b48a1b030e031c068874b10de1dec01241879daa37f41bb814528963bcc77d82130dc62234a6894231dc105a600d80a102a6053c59b816900ea0f64b4b846c82d3006ca9a80a11d8e155c59b810f022e10640a9814f1dfe05a404b8a1282d3155c6c68153029e0f9c59b8dfd14ea0bbc00d94b1025606348e540ab877e087405541178c1a5cf408b953500364fb440a88cf10d6107439880dd112254943f4411780364fb47f58815119e21ac306937327e64a4c06b873105c61e3444888592a4a31ac107846b0655043e0508efd021e3bec0c985571b1a058c0de8169022e3c74b3341178036028476a92d51dd622e459b814502aa054c77981871dc2017479087650dae045c3eb4187a38615e43aa94010a1505a6050810f02663bea087c0a11dfa02fc07cc0a51d8d02fe55585571b190296006807507ae52340df81c30c6206a488c80b081434d7485888b92b5a181c1d6962f0ca615ac95b8533014a54e42ab881d01c2051405080b3017e00f43b586191dca2c6477b40bf9b1e150478040b384a23c12050d2b71b0a150476c403d9dba3bbc5398d88805b006c00a82610386054c951402984fe4e6c13b4023801a01d40df81c30c56189431892fb0e6644644e1401bac3a00a4011803d00361144a879588805300f44998b228047008c0878b3a804700f40118ad710862df2011c03d005a008c00d87c100525dca01ec853005a006c059803d01422db405f87c1021e2dbc5b38a73158d028601680a106ca17e401e8023016611540f381dd01f2577caee8865021e2a0c5dc88fb01e60f845c683391765043e00d84510bf60f8cb0640f9803602cc56b948f14c9028601e841b00361144a8780b3156a17ecb0680bf0f820f8c113403d80361144a8781eb153d00b601e8b44804700f45a288b900461f9c00d4029a9e2006a011c03d0d021a14344867b0ce6570c01180f9176622f4add8bbe8047006c059845108aa1a142c9868908a619cc0c3821b10d609f43be8ebb039a543c138401b8036082c3258169021e028401e80b300462e0c53d800f03b62ddc554855f1649008e00d820b021e02840f0864b007a02cc545800f14fe157c0ee8b2514c1006e135801b005a00a4011825a841705a4087826b04a605a4087833b021e09ac126416984d6586a087d61d0462214c135810f014202cc00d820b1cea099c858826f051205a4135810f014200f456e8acb158e2b845688acf16b221a41f096b484cf00f41338a7d11e9082e118826b014202cc1058d4704f209ba105c23110a609ac08780a1007a29f4105826f0512138a135c1a50376155c9d1410f84d6043c050801b005a00a401195df050608c4137825b051300f40b18480850721ac05986450b26115431995df04d6043c00d8023049a0cec564427984f2058c1fd4279807a571c56e426984d23b6a137c03d176e112c56b426b807a291c06c4227807a2aa455b8aad157229cc548410f807a0e22050c0a1117202cca3881870436577c0508187043602cc96a824d021d086e01e8368830f214c00d802d005219cc011800d07ae403498387f4814302845a0867b0d121a1433986812b8602cc45c8187184600f45d088c916ed061e05980150d0219cc00686570abe1d8c092d5fd04c1028645c803d01661a0434286890cf619cc27481252b86005432c870d1e4e42c40c380a1001a1d8c78441878cf61a2434286730d02570c05988b921623c9c01e88c90cd62a2a050c01b0046028401e845117062dec5ba8aa914f61b7c22c8aae824b13a409288b901662ecc5d58659171e1164339867b007a1c345dd88b90166114400d80231e4e42c454380a1156e01dc8528833030e422c75581e71701049645c803d0d021a14344867b0ce6192cae180f91776003445e876329e62efa01ec03d10a60f6410d823104f2006c340802d005219cc01180750ec64c1c8068bd8807b1a2400d821b005a08f4092826b08a254ac0e1812b007a0a2cb36818d274500f610d8279024a1a240e18227016609ac11886810ce61d8cb3b885308a254ac01e8645059609bcb3684192b964e8a135c21b04f208c434086730ec659dc42984512a5600f414186850d1219ec5c08b7d16ee2b2c5b18b7b2b86153cad789f1085219ec3448685050619cc3408279007a2e04ae1821b0166006c22a802d08a6089c11e8b850a620fb443493d2824b049410d826b059a070c0a282892cda) (q (ReplayFast.packedGroup 6 0xf941e8888b111e360420c948b0a661f6c88540959b160cbc58982510af2388c18283d11116223c4ca82df01290cbe1e880151b1a18d42f38d83162635fc6c0842f056a364c40880ab29160c446aa42b5a386094658983d71b0e09446c180151b1a18dc1de802305ee23342a782b51b2217c41ad864d13fa269c21c83d1085d0ad600a8d8d0046153c6c188cd0e7e0bdc9f680bf0eca362c49f87be84a34d446c18d9106b600546c688cb29f621ac6c38637004a2344b33825103da22445f287ef25aa51d451c41059c2a42f408290e4839f0a54308410d85d2142a05ec025056a0694a8d8cd1065a199c0798649037606bc13385cf02ee073c197857f021a2b6405e82d92cde22145cb847310f104363168735162615fc0c98a2500220e14086432f804a0ad40d281bb035e073c098432d81da321a195c0150d823b1a194c223037d0b4640988170482087444b40d18c1a03440fecfd70425039e5898d9d111e20641bb816f1b3a0c4c33482e701ce0d3c1688bd883a3238c0e8407583fa01d2193d27300e908ce1198074804f009c03a4299a62201d2058c29901610ace159807484cb099403a4185830a01d2006c00d00e9043614c810c82f705ec03a43258532208a191c29909910c863928074863f404c03a42a3854601d214fc29f00e90c6e9bd8074826f04dc03a4319ae6601d218ac2991cf90c3e14c8e58861b0a643d8430985325602183c29927a10c1614c8df086070a647f142ff85325b2a17ed3e100e90bee14c911885f30a6424c42f5abee01d2179cfcd00e90bc614c91fe84df09bc03a42ed926e01d2175d56f00e90ba614c8a4885cf0a6448442e5930a01d2170c29925c90b7e14c92dc843b087403a42dd8e9e01d2162c2c500e90a461488074842b0a6410a429785320a5a167c2cf00e90b563af8074859b1d7403a42cb859601d215fc76100e907f64368883057d07469cf85fb002a16bc3ff952b1cda0b040fe8899009a21bc280943103a211a2163c177134904a6094807485830054a8588032c190afe3ae81d08573587c03a412d81e2250c13e856127f6023409640bb82a6053c05d42b7802a490a0fdc29510bd00a614c80288037006c0fd42b5803633620cfc01b033d067600d819c8567006c7a34129803604a2064c01b0191074600d81d0855f006c4f2409180360242057c01b015d060e00d818282f7006c0bd42a980364be2153c01b09d50a9600d84d88547006c38142a1803611b214fc01b06290a7600d8e76818f006c063429b8036137214ac01b1245031600d80c48527006c97b428f80360c8a146c01b2f0d0a2e00d8e2c8513006ca8e4283803634a213ec01b180909e600d94ac84ef006c590427380364e0a138c01b245d09be00d839684d7006c9eb426780365a920b9c01b02e504f600d813c84b7006ca934175803605d2129c01b0e61094600d9330849b006c3c342458036253a120c01b260908f600d90a28463006c1e0422980360b1a113c01b135d088e00d92a2843b006c946421b80361a2a017c01b005d02563288c6f054e0252109c01b179900a63d880288423183442f420fa94a52dcb608c98841718940dd41fd802a224a0e9c01b004a5e220d7c01b0cce06bcb524197803654ac3ff85ff004a17840bb907302821a9c42c838101ba1be4a0a93b681431d5c03a40258142009458f411f99fa01d2012c025023e065a0e6c3cf00e9071e0bb96ba836f59dc03a40bf919e16bc0ab81b7017d065e0f28ac2823f00942ab81eb1539009659b811f11a6009406c416599f601d208fc0a1163e2cdc5a4822101422b0c1d68b43117e058c58e40258d0e19d41d69602804700946c7802304423bea012c023023e3b240b28ceb03c2009461a416582ca047e0cb811f19d5065e011962f1df5047e08f8f0300463bec1d28f01101217e40ed8c3529e24adc0728ef51dae3b8c2c7800f08b222e47938eed154609140e3411f80463bec08f8d8f032e30d4ad68c3c823f065c61a80231df6237c76495ad023d065e0118efb032e0eec6c74197839a3c04add819702c5073601182851df5065e45c80231df64adc07287e71e4e06c476b8ee31dea3bb43b2805c82d300549bf416583ba3b2205fc64710d616440ab87ff2ca213fc39483d908d1008e0118ec9017e008c764855703ca363a011c02319d624cc0ef8d8e8047008c4a4410fa52601d2066c01b06fe025c30693f30322059409540998132232c4648efa8133033404c8d8f1df6155c05fc1eb19d5026606680991bfa363437080bf088e3bfa05fc0bf19d22024b518a3d085258849a28eb6813302642ab810f03d632c2087c827196e026437084470be207ac6778809107a28f421496211c5d02660668187003603346aa836305fa2b0c413841b039a0e0c0b7951d1b1618d404c8d85028620240878d928133006c0668827083607341c18f23029e054c04c8ac302de54746c58635032e3554370836302d2364c11e880904e604b20e6c01b032e01d40668d550dc20d8c5618827083642bc0b48d9311ea02e491190f722d6360438a82a50132504459f91b302a60a4c9eb4197819a065c00d8ac325260f64b4b8153029e11b20cbc0cd030d05a60b480cd1aaa0d8c17e841b030e054c04692750c02182c6c58d850c6a043a0b4c075019a35541b182fd083605a40c3c1eb1931) (ReplayFast.packedGroup 6 0x454085903c817b04440824053a17a049c02940af99e61632053cca703d6376204fc0411b590256012811681231d9401840338c121c142bf815f0de61d443a582a88033006400a80331b1a0f5c763966103ba023e0238ce88067005400c83d71d8e155c674803303ce30ca019c0ed088e005400c83d71d8e00cc2ab8eff1186008c05e811c8067005400c802500660cb405e80f31dc23bcc77580ed097e06b40ae81771d4a111c0488eff050e3b52019cb130046005400c83d71d8e155c1e88eb7088e3ca45068eff07b63a94195949280330f441eb8033013e00547568ecb0be2029c04a855719be048c0578ecd037a006401180f3065a3b0c76081c70a6e274200cc8090aae337c2f8802501ce3b0400c8ec30812150c3b58a5714b2296c4ff899710c6023cad7864d1be63b1430a82832c4a3afa057c09f014e02542ab8cdf088e048a053c09f00663b2c05388c7004622e40578ecd038a009400a82712cce223c2f0881b2e02077c78f8cdf0d4a0a2440240a7813e00cc76581c5002a029a057c1c5002a22f4053c1632e0100ce04f80bf07ae00cc76281df2896337a019c3d7013e02bc05f80c51d9a029c76080c9004618d42c783ed10d2068c0e2863b002a0ef4b8081df19be035c76185372cd613544df861f131e2c4c12381331d7e317c01982ad09e5035e2b680f10261032631a85e70b1e0fb443481a30c763a1446081e30a9e145c4f881df1852522c76189e319be20442698e9b2caa0c4c4ec8ebe814f027c1eb80c51d9a02fc01280a70046078c0ef8c2919be03240968ec2819323042a181c9098d029e1eb80bf038a0054b808025014d03161eb80bf013e00940f18c2903be045c66f40bf87ae032404a80af013e155c66f85f3018a008c05f8ec101ce046205fc09f017e3afc0628023012a23dc06b88c1023102fe0628023013e025406480af017e3b040778119a6b23b32077c09f012a0064761855719be009443488c101ae17dc0c381771d3502fe011855719be17cc0d280bf1d8603bcb5d85d50bbe05dc502814d1d9a039e4608118817f18dc01184d52a423b349f680bf0eca2bcc76240c5813e02542ab8cdf0be603240d288e1017a03cc1968ec51d863b0429b80c51d7e317c9ad89b71f6e05fc07340c5834a15fc38288e1004a057c3ee888f0ea203149a340e789aa260c39c81ee8193025404f83d7028102be515809f813e050a053c9950c5a0a6a04fc025038a1924064809f02ea035c45c88cd081e008c073886b27da41acb4f8aa511221de40578cf70639027e2ab809f014e03240128815051e02fc064406b82b2164413382a500d60a9a064c557032e2314064411d823a04aa0cbc3d10aae069432481c5013e106c012801503d633b406b85ff162616bc18a81592c6606bc0cb888d11022b6416f8bd8830f06940d781ba82eb155c04f80a783d633b204fc1ed0286027c2ab80a703d6111c677409f87a2027a053c557014d027e0f5809f0aae050a04fc8cb0be2209c20d8bcb19ba058c1f09397012a296c43180ed026214cc94495af19c6339c196809e8287079404a409f8046009404f8557002a28340ba801107b6102c20b81eb19ba58cc6778ced10d203b42f88099067204ac04d8ce08283155c66f812383d6074a06bc09507a2155c0a180d707ae337a06bc3d7030e050c2ab80d71d8a3ab4091832d01e63b0476189f90a6e13544f889c9038e3b3499f8141097e034c4a283470c123afa0a0c0250b9e050411e41c788524b6c0e341238c6a163c7568023088e3b3408c8ec100323b0c06f95210a26048c0e3ca0d1d350466434950113e210a408c92db1d86071c74d41d383d230a20c3c14303d20f5c614414383d6039c2ab80d719ce336c66e8635028603b42238cef10d2331c2998130829b4fb44678815004a5aec3c585cf028208a406e81d28287106c00a963281cf106c2ab8015269207acb1940d78bce17cc67340c983d633ba053c1eb1795025604a80151b1a00941eb8d83014e233446288cb1172008c6c98d91029a035c0c340a7812a00546c680251b062c4c1e88d81019232640a18d932c1e029c07382511b221834a2581d7018e09146c58d850fde2a546c393f52e0109466c180e7012a00546c6962114b6218c12883631aaa5c046b280971b1609d409a42519b06588452e89a7002a36342f88869012a0ef47ad84390dae5c0417785271aa9039e04a83bd06aa0ddc1b98d91211a3552053cd8307a2050c6c980c91932360458980950046029c1aa837701723642053c0231b060f446c081431b2621a4b078095019232640b780151b1a5c046b28b3f1b1636142f386350aaa028c6c8860d076e039c039888b014d050e04a80c91932360c00a97012e7a36440a193650131050e7d880948193360c00a81eb1b19025600a8d8d012a32641eb81eb1b05025604a83d7002a36340128d83119a231446580231b26364483582b4812b0f5c6bf80151b1a00946c19701012a09f424d951b1b0e09446c281ab0c6e364c2f785491b0210bc1c940959b0600546c68d8b0bce18d404a80230192364c1288025022e3644a7d835b0132050c04b949f1b09032658982f71afe00546c68025077a20441f283d11b024b6ca458a5d0a8615544d38d891b0a10e41aa80c8812b00546c68d8b0c6a179c6c18b131afe0cbc04a8d931022))) (q (ReplayFast.packedGroup 6 0x32e400f84cd0b0e01c401640b3802a030c03c402d856e4c5c01483552b5a181c9768023075a42c445c8b250a66192c02d80b3005a0c040f08d551b22362c37085eb106e47a4b6d8d8881870afc98b80290c0e4bb401183ad002a192ca83821f185200b661b8be514e630b2014c025216200a44448607002a00b403c8191043100a601683ad01c2054c303801d051a01cc00a81fd25420644bb78b2525da33c40a282b7004606fc01492fb057e030c7008df51bf6597c6fb4137802a541a00fc01f091e00fc2c3405b9b06016c7604133ad560ca2092d4e90e4e08a2091c88900f1046e1108d82822b234ca74410b8cde0a5a075c18f0e450346124825f20a9033600c94e8801b00640df4001819a0eb400680010045003600688c311763192000c001001b00341d280cd800e30cc4608022801b22e444d80070f3a0f5c0068124813b18ac13040598c5216542c886b3100a212c44a404b87fa012c22f8b12809718ac025805580320702025c1f90c52189c2c885970ba2171c025815b00aa13345ab828a80ab165c2c8804b02b618ac04e8309057100361eb805907ae003402a8c40816b08c4306819080b3016400640958d5e012c10a4029837e197c0d4802880b31cb4191400780b20034003809511e64a9c00c8324800f016404a946501a223cc003810300321124088807901d6033405a972b00ad03363968114812b006406680950221033602c800d019a03ee17880d78032070a068d60500b1033604a80ab8032096204ac059001a006406680eb012a54d41868078812b016406680eb0156001c0688095048637f2068c0590e5a045405a80d6812b016400c80950f8e111204ac059019a03ac00682e90e5a025406887cf01f60bfc500818d188503ee16980d7819a025400380192a0e015a068cc8500b10336b5f8058812b0254055c93300b100a601480b0812b001c029c103041d0006957800700023b2c0298ec72e9a3b040558d83001e22e4858820280b3000402c8ec12e9a00040298ec680b3016404a80ab800e040c0008221011e3b1a04ac8b9000e040c0008d832e02078c476805b801e3b2a02cc0070002014c763822121620162029c0070206023a003c0010156001c019c0db1b05001e04a80ab00320094066800704e606f2003c0010156025445c8053003200940038ec30ada39343c287dd09c20a7471e4007815600040198ebf0032014c0038ec1019a3b1c01285bb1d8a050c76681df19be016c74d881102ce1712019c053004a00ca066c0951172031e4c98052812b02ac0298001003202547658163018d025600c865f000202ac00c8095018f1adc6c14095800202ac04a8cdf018e389a04ac00101563ab40668e9b018e3b1c0298019004a155c0cf80d71b063b14761858f0bce18d406880951d9903461f4863b10224b6cb5880fb14b5033600080ab00a64d246c180c71d8e006401280d12c81031e02980ab000216049c38ecb02c607fc6c140ab8326014e00c80530d6e2f92029c001185256ec0008c2900a602ac6194053838a192c1078001185223bc0008c2911d2006401280c70cde19dc02940c782e2000461488e9001a006419182688157006447984a9074a112422283f923dd016e1bb805a800f1d54470853b1fdd000620d8001000e023e32581232e01001e0008007004d016e30688e1018e4eac33780538cfe042a013cc3308362c54b8040078002009cba68017044230e495780b3117242c408d40018032197c06d80250002001c7ee80cd00a636440f28efc80a7036c0138007004a006400080cd08363f740de80532c1e067c0a596491b1a362c31a83110145014e6c9805b1e09001e003802719de036c0ee8d92800f036c00b805301b607ac0f28c988003052c0008103000e02ac0f2814d011d02ae0a6814b0002036c0138019004a364c6aa8c99002e583c0cf8d8d1b1602ac09b81330386361c4ec8d848157006401280ab1afe05646c880d186ee03420acd46f272d053606d802703d607746c980171b19000600c88b9132600041df80a1049e0b920a5c0db004e360475e801703ca3ada06dc0190d6d009e0a580db26a2009c00c84070d6e08d20a5c02701b6006400082f324ee0efc75b40db8296088406d414391ae050a029cce903ba3632013c41b004e014c091c5570c96048cb194053804e192cb3040278032009422381e503d632640a68d8700a6009a0a6c0190c96111c11281e5004a07ac64c819f1b1604cc6c28a950fde09c2029c19f0af208dcad58052828721ac8358892828321ac4678253112504b601281fa8067238401940a3917a028a055c3dd0155049e45d818a823b03a426841198a6a397208bc00d05d503de07b8232822b0c0c006411193860b2a046c08d01020ca2086c2230c650416166817a81df003418f40bf88b203ba00bc0bf117e239c4c990b1255e005a05fc0bf11ce42c411081051931042e1498241112904160f38006817f0784003c8e7000e0774473899304422f92003c993044242c4ba6864b255e001a00bc221002d01e615d82ce80ab096417889c280a7197c26f80b105c20432004c0530012015405f9048800b01e400240bdade20e141404053817a014a079c6f52779015602a8e150011015670a805481df14d493140ed90320842073d0312066178a064c2530831031632482c6817f) (q (ReplayFast.packedGroup 6 0x15ac02d8ec10faa3b0a05ec0a5003e337c61481db023502ee45c80370142068a05cc02b0172036c6c240b982b607940ad80b91daa56b414280bb1192077469740bb81723b5414295ad02b602ec0e281dd1daa064c5e940bb83c2056a05cc0b902b602ec07d80bc817702940ad80b901f602ec6e540fb81f6088476a40fb82b602e40f58d31122605ec63a40bb83ba02ea05ec0fb1da902ee00f8d30817354d475780a503323b540b280e5003e056c9ae802311860eb405d880902c6588452b89ff0252168c56683652d4602e436b87d30572069c13c80cf01a202f2094c0a50176066476a801f02ca4d74011815b036e5ab405c40bb83323b541d68129014a066476a83ad003e02ea0b2cc2b014a056c0cc81651da906660ad81eb035e33842ab8d84832703942d140bb832634ba016c0a502fe00b420c8199017612fa0d7c1e502b5065e00b8022832707740ad417b83da056a0afc8d3035d056e0528ebe8287054c06b412981b6372207dc1e51b9503d69f193c326de03d411840f7804a065a04cc007013103b62fe8142814f02940068319057e043c0c680ef280a5cd447a4037814a22e405380371f3206bc435817501da044417380d681db029445c80a71f3200dc435817b02e21d34012822725620b6499e40a7806e22e418c88b901ee3fac9f680cd05b203ec088403781da03e40c980a51d9622e407b886b02ea033435580f902b64fb43fc8307004a04a401b802b036e029a0adc15b02be064e463802a82bf0294076815f1d95056e052802301da057c7cb80a502b5057e05280ed0326057c7604193814a03b475f415f814a03dc0ab80ed1d8a029407b88b9019a1ce40af80ed27da1d940188ec282bf4fb443580cd02ea1aac3fc8025049902be2c1862f015e14c2092c153064e09aa07bc0a502bd03260a9814f01ee0abcb698230814f22e4066886b02ea1aac01282dd044e4cf414f88c70c8e214409286cd014e0d040c985e2814f21ac45c80cd05ba00940ba86ab044e4cf4a9a80a5004a032476540198032029a00ac0190029048e00c8122824b0064092408d803202320f4c01905f5076600c82e483af006416841d38032084a0e4c0192d2d055e00c8156833f00640cf419d803206720e3c0190531070e00c8e1e8163006405841c180320aca094c0190251061600c8184837f0064a3e41bd80320c8a0ddc019061506be00c8320835b006497d40ef803203ba0d1c0192bf9065e00c85ba832700641fe418d80325dfa0c5c01905f9062600c8a70830f0064216417f803259b208bc019022d05ee00c92c482ef006412d41758032224a0b8c019112905be00c82ca82d7006490641678c121bdc18b40598456342402c4165803e079c670415f8056057c46681d882bf00ac76388c31dfd0576318800c8223006408840038032000a0a0c019004a05020adc8c71d8d04ce00c813282b3180459541518032490a08ac0190229053624995028297006436941438032096c0a8801d08f904de00c889680f3006403c40ed80320892070c0191131034600c82c28187089c2f1407f80fe417c061823f20b1030e12b88a6804f106c047802681671734a0e40a7a966070a04fc2010451027665c904d260101fe82f825501a101f640c952b0bfe5064424407786ee03b203ac09f1b4501b60538dba80b355a46ab4035844606ea016c16b1c1d00ae00380228053190c251402185ae0b6c4d14015913201d444940018f2a3e6401488b9000242c401540018f2a3e64014801500423e7c7c080e5000208840364021802a1e547cc802911863b9c072802c802b1e547cc802900420052016c1e71edd00864618221006900563ca8f99005222e47cf87e70caa3e4403e801518523c9c1d78f88802b22e43f38f9108b24b2c2e784e9002a1954538865702fa1e5408181db00ee161c6e08169004212fc0a2852329a21e7c85340298f2a22e441388bb11923e6401486df0caa3dda014c0290f2a209c7cc8015117200b418d82bf02ca4a640e0834b113100b60148795104e3e6400a88c9117622e4773802d18520ae48048058805b22ec4138ee7119201fc7c987951f3222e48588d230caa00b403e87ef1d2101fe3ca88272f163e62014c795104e3e6446488bb117200a4773873f216208846918dc32d1601663ca88271f32005446488bb11724adc79387e7038601f47c58f93028a0462014c827119222e43ca8f99117600a2016c8bb11921e544138f99117242c469180150caa51f403e814500ee5342014d0b104420394b46401f803e192c023401f84c2007c00a8631035606a40e182fb0161007e014860725da2c94ad680150c860c9c0168059021e054c0a78189004a00bc00f81bf0c56101403f4059802a41340df82bf2efe043c97d80790b524c02016cb25002a01640168265057e5dfa016c0292b5a4c5c01680b306e605bc01283270c0e4bb41d68b250c86030c137813724ea054c118801f013a178a061c059002a01e2059d53500dd01660168025056e4c5c193860725da2c9400a82c3021e030c118801f00b2005416180292b5a4cec32f837300dd01663038029056e00540c483ad00b24bec1304059802a190c02c402d864e02cc15b810f018600b202cd4cb00b20522061c015209a0afc980977e805b07e41188029029e0adc598801505862d5c30392ed164a) (ReplayFast.packedGroup 6 0x422042c05701ca084c2a9921d22ca05ac90f86910dc2081a03fc085004a05da037c9bb02dd018e47c80db1301006e02b82cd0bfa0b7404380250b2209bc037809b0306090c95b80370036070491080c500c608d200dc02500ae4adc050801b017d01be012805704de17f42c8802900dd01d6024805719724c0c03a82c50316022c03f40878ffe04b203fc1f902ed01d603a80798016035a03ad3030d6a551c65c803d03f2545407081370c4621ac120809d00ea205c36587d9017d01d62fe81f900df1c8c0bb405780de01e402b811080df035c0ae81e880db021c0994065927a10a445288a30eca170c2de81cb0a5a278a031c02b0a9e419201bc007006d018630580b880b301d40208d0a80af1cb40de40218ae202e2002c0d7001a18c400280d125724cec09b4005801a025403c82cd02221cb40ec80050176036c01280d700ae0294009802100b203a40bb81d300c203bc05f811b04da01fa030c00500ae004c006809500b203a406b802503a605dc078811100f21cb416680210162029405d80db00c2004c06981d5005637f46fc8e0301be08ac036406182fe017e07d80f903be01aa02cc025000a044400680952a6a076403c872d059a015c009802101ae02c405280bb01b6009c10f805900de08e405f83b7041d00861138020802704ac0094057801a025403c82cd02221cb412481d90c561894002802501ae0114111805f00c201940318057044e1c8c0c780190592056409893f9015d018e00680d7008a088c03280610c4a18ac0e7829501d6006202bc00d004a035c022822300c6025403c81d9000a02ec312862b01de02fc02b826f0e4607dc2d3801880af08a411d8187031100161308095021601e400282cd00ad01fe15e818701a9015e13080d7008a01e40d3801f003235d42fd8209057e048c0898878800b098404a81ab021604440d4801f0442035c00280a50162015c09a812b256e160416d83ad0362046c38a802302fe01fc00080d480af04440138057043e040416d8d472c9a0eb40d889eb00b102c60c282d70025029643a82d30027015c0134005821601e400f8013000a1aac35680b0800b00941308095034e004c067810b0c5606ac31882210352007c06b8d75004e0444321805705ae087c07e82db00f21cb40128215027222dc301864f057e016405c81bb000a107c0524215a95209bc037410b81ae034495c933901a2007c35a80b1ac1a006204ac1ab0352035c05880d1012a085408580aa841b02fc43581368197078c0b2409d84120272061c1db01190076012813310d6191c0a8801d001a0afc17a862b0c5e063406b85072852540c23284ad0972030a00ec01d0026032c088897905f204da065c30f052e50a409b401b841a0c9c00d8176804f032c013824484930afc03c40cb81b6007c0658244848f593405c420f941a083a10bc603017102960528216805302940144075814a01d2036c0a500d9007e052801e800302940004245814a30a2121c0a506c1035605280d480df029403741f3814a07ca02cc0a500b100460528010808702940214039814a00e211fc0a51ead08f605287ea846f029459e4147814a051a119c0a52ae108ae0529532845302941c14225814a0e0210cc0a5154d084e0528ec0842302947be4203814a3e22100c0a51f0907fe0528f8a83fb029468c41fb814a3ce20f7c0a51b7106fe0528f10836f029479d41af814a346a0cec0a51f1906660528f90832702945bc4189814a37ca0bdc0a51a4105960528d1c82c702947a0415b814a3ab20aac0a51e0d052e0528f36829302946814143814a3cf2094c0a516c1046e052838a81f7029466f40e5814a3b2a05fc0a511e902f60528dc0813302946de4091814a365a047c0a51b7502360528da280d702946c1405b814a327a025c0a50831011e0528ecc807f02947cb403d8b22012c980403391f20c9c0354003807a00cc01f805b03ca036c6c39535000636041df8318807f00f4023803f007a00cc0138007006e00ac0f281eb0a9e026404895af13e61bbc0468557011e3392046c02b0a9e13a404c80910c6e32646c481431cea02e47d68a95011a1fbc0df4099804a054404c403f807a00cc0138007006e00ac29c803f08ae016c0f281eb0c6e035c046c025028a023404881550133067464c40919b16155c673408d8bce4e1202dc03d008f00cc0238026807f00f40198027007e011e023803d006633a40ee80db1b1900fe31b803303d6079426a803d004e00fc006802b034a06ac6c095210282364a01fc637005614342748007004a00340d0862b0c4a069c0d481a5035632646c88d81033e050c04680990906362c001826b1b2602441df80cd0c1600fc151814905d900ce052805b0065024601b80b90b06062405f408f8386035c47d81452a5e02e202dc0a5007a3b1c0ef8cdf004a023c0a1800d0352069c150403d814a192c3f38657003e195496580b90b9a181401e8ec519be02f46c181db185215ac76180e5014a00ac760805b000203349588739012102f601e8169028a02f201ec0a5003e00f411080ca807b4b2c30286550172195c3f3864b00560394110856b007a046c094814b01f504a60158d8b14e63bda08dc02b1dca2aac6c340fb82322c643cb8f20807b00f401540bd814a4b2c30286550172195c3f3864b00563b1405e80e50442)))) (q (q (ReplayFast.packedGroup 6 0x6c011805d005a236c0f380c6803700b402e81dd002e010406c87ef11a60174464802d0036036c6d381e70fce00cc0608daa808302d402e401b802e010400d80288083010402ec01702c6027402e80a7011a02cc014800f0036052a053c017267e027202ec0a7036e22e401b9337011a2084016801b2562052c3b292cb0cae085c02e81fb03b60332053c8b90fce00da04ec057016602740b180170052029c10b9435005200b40b180bb0442030a053c023005a05541af880b014e02ec0d981db028a05a404640a780461b7c09488b901b2006c02487ef02961e443c681fb014e0e3c0db409d813a005e0588029002e02ce059802c8163005c0b180b9004600040588221011902c602b80b10177192c06d808d01ae070c00780d5029502e6016822111ce02340ed80c6802f00b405d80370002008c1108017017102ee0168041005202ec0f380db005a015c09080d7038603540a2803301b6005c011802d06ca20240ee89871b4e27fc4ef851d1b5636a40668208817700b406d80b983ba36ca058c1db0059029e46982c1016100b6053802c80ef17bc3258037152a11643f784ab0dae01da016c149005a02e40118149032e027468940b98172052405d8d07044232740f080cf0153070c05440bb81760eb468840bb81be344c0a4864b173202ea06fc64b02920a14110801b1a2232745398d068177088464e40b9829202d60148041814e0102059c0db03be0232053c0db1b02007c01481e502b501ee05d801280eb01d42f1404181b60102016c0db00b100a601480db1b5900a601481e1028500a65b580db000a00a4059802d1a1a04cc0b6801d014d00b60a180db00f500a65b58143006e037c785802d005234341bf800b032a004c05c80b4805b037c06d8dad16d6050c9a88d0b0c1a0dfc01640df81b6050c02c83750c1a002ca0b40dd808a020c017402983ba036c0f58359004636b402b83ad1b62035c0e1814501aa369c01482090ca636ac4ef821680530eb46d8880b0bf2058406680291b5207c45298765036236ca06ac0cf0412194c2838505042e0b540268092815b040c056409582060252013c135004d03460988026810b0214013407f80fe009a067c577004d03362b58026818b03c401340838106009a05dc0e9004d020604080268173038c01340b586fe02d205bc0570249029e02b80a6816700dc15540b180ae0702057c05701dd02ae02b82488153025c28340a1812e05c204ec057023d026e02b81c6812f015c15f40958926162a049c49308e9022e25d80b8811312f405c408788c602e2042c573017101fe2b380b880fb022405c4079812602e203ac48b017101be24480b880c700dc11a4055806e0972028c05703ad012e0cf80268093015c14f80cc806702e495b8026805302e42be80268037015c0af400b812e009a004c00300ae07e402786b5007a32e49818051001221245ab826300161ffc2d781d700fa54d420e80dd0052122436a801b05b6004a00dc26316ae122436a81670ffe01f42d7841d01ee07e40e881570bfa006c0c0803301b6018c025811c80673d64009402980ae0904019401b8926015c2ed85d70c8a08cc08b97810b12405c7f480e70206092c7ff400b8012014465c9303001601e402b80a123de07e448380290c42188c312801a8053015c137832704ed002e0048cb9009e21245ab93030bfa07e4014800b03ea05da014c0e103460122005d303095a0154014800900a247bc0278cb903f201bc11e820d0592002c0bc803480df4c0c256800900a247bc35a884903f21f34079824100f204da02ac6230c4a04dc024c00b00a900ce10e81368053190c004805700a247bc65c930303f200a406b800b2cde0c9c09b826f04ed00a665c93030bfa4b2a008c1e103b600e2004ccb900124c0c00888490d6a07e402b86fb0ff6086c10e8291015500260088205009e1ad49818cb903f2000c02b8849276e1c2437d81c1048204dc16e80090066089c0144033809e21249db93030e121ad465c81f900ae1bec0e082370482241c2fe803d095e02a409d802f016e0432014c09d017d00460288cb90d6a07e400180570022070403c81750c4632e448393030bfa00f40fc884904fe08b4368822f037200cc4c0401180f207e435a8cb9009e4c0c2fe806f00a2000c01480b3002204dc12086d104fe4ce2008c1f900ae0b74050826f044e02fc2be8027002206d2014c003009e32e498186b5120e012443f81f90bfa01bc02b80a1046e00a402b85fd03f20c5c2678105091604fc01781a915b202dc004c00900cf04bc013402980ae028465c804f0d6a241c0fc93030bfa01bc25682c9027601d40338029005d01d600180128093241c0fc81370c46090424482c902761224164801300ce0122037c0570ffe075c42f405199724c0c0fc849a809302ac0288012805304f405b801b82ea08dc56c40038006012402b8b350112006c0a78025064e00ba00dc00300922cd4044802500690056070966f026d000e00180570572043c00581ac8007166c25884bd009226b403a9515002a22240014015803600542fe88f9004a03b200ac02500ae0054137802905920c9c0b940158bfa23e4012859100ae0b3416e91ef044a005404d808b10fe00a40e7813b00de00ba00dc01b00fe009c0158057059a17f416e80870022021418091cd0aa6) (q (ReplayFast.packedGroup 5 0x1fc0324003aa56000c0044035802218dc26a80748057192c1d68038803322e400c8036800f00440be889b0c7e00ac01a8001007a192c06d800d002e035c02681a110d205142c786390126014405e820307da091ca9789d300ca001c06640518022226c01a8001005600f406d804d0c72163c00681a1002e21a40498147101207bc03c8246809b00440cc8147011d00f607c8011113600d4000804b02fa00ac2f6928913e61bbc06d800d01ae02bc0ef81450fde5374047403582fa0eb406d805e805700ac06d81db00d500ae01281c901ae099c0158083000900ae0e4802501ae01ec133400982ba026c00686252a5617fc3ff8051001200aa008c06101b600d4026805900220eb402e4011809a00d402c801f007a00a41b281e70066005c01f801100db045406c8ab103621ce43f785330eca0212008c06f0022013e434808c809b00d40ee804f00ae01b402681e1064e035c1188081810201ea04ac0670025013e00f804e806b079401a406784c2035c00281a9034e0372015c59102ee1184033401992ae0002008c3e1003201ba003c00700210086015800700410006000802a8127145c0154063800e018a02ac00700a9010e00380428073001c01c408d824e00aa00cc007003101a6034802a81171054015408988b600aa043ca73005502162dc802a80fb277c015407997fa00aa03ad521005501c6a98802a80df001c6e9406d800e34ca030c007042501760038dd080b3001c6e6404f800e338a026c0071735012e2a7802a8083154c015403f8dbe00aa01ec007194500d60038d8680532324015402381b6003e04c8007006e0844007803e80431e54056401d871a07ca00cc38d047d005ea9a80168007001c001400980320224004801d014a044200ec00900320224045827b0009006606b804d00321ab40114019801a05340d640158106009a004c009000f02a40558059009e001c00a80870031005602c8015029a035a003c0ab00b2013c00a86b3004a001c042804b0125001e00a80ab0d660164027801d0392001a00ec0610c02024a003c02501560164424801f009e00f400a86b3003a082c01a819b0042021c03880070129008604988050fca00a200ec02501560164424806d003e013c00a86b30b52053405b82310042010400e819080b3025c0c6401d80ae212c05f81cd0039010602080a0802b025c00a4041804a21bc436887d0482201404f806f102e196c495403d812e189c01e8508805b01e4016403b83fe4b6c0df402d80fa00ba014c16d00e9008e280803a803703140684017802e00a401681eb0165005e1d6805d005a036c09080db00ba00b40be8059002e) (ReplayFast.packedGroup 4 0x400d80230aae007c00a96628047006c00a80db020e000200ac0d7003a191400a8004803b0784000400983ba0002003c1ed0003001c0a08000800f001c023400181ae002400e8645000a00040e1815d001a18ac01281e3001e00860628012801f020c0074015804a0034315815d0386009c00a800f808a0432000c009038a0074003800f2dde000200ec01d04420074325800700024c544c48ab10362085c1718021004a0252000c0010085007600e80db0392001402f800b81ae0094118800b00f5007601180db03c601aa004c0db00d5001e003801d0012036c02d80cb003a226c00c8007005500760a880110012010444d8019002e00740e4803903c656bc4f889f5085226e496d8025005e00b406d8090805b00441db831300e6053c03b802c805f004400b889b00320024020801d007256bc4f88429004a00d40f1805710d200bc0f780bd00e21d94006862f0192035a017c011002e226c00c80090082007401c95af13e210a401a802e8073007c07c402f9136006400b81a527c63eac07f803a803b007c00b819d0326078c01a808f01ea0802004c1c9001a035c0d3800902a60094040802e8013004406b8145001a068406d889b0032005c43480070c7e086400e805b0056059431b804b014605ec01a81fd000606bcad793fd13e2))) (q (q (ReplayFast.packedGroup 3 0x29644cb803901a60012009c00d001f0314002400d8056000a005c14101b6018c003c0290007000c06d8c990006036c003801f1b19001e003800a8007009c0014005801a189431581c302ba035c0128005001e004a001c035003a07140298035003a071402a81411a9a2acc01b80170006035c0ae81c3000a00346a0862b0c4a00ec00780211a75007600e800b800a072400540358c9600d400f83ad19d900f601280668023046400840318062004201dc069002100e604580108003022400040358022021c000402f80fa0042016c365000100ae0f38000805307ac000402783ca0002011c3e10001006e0148000802b) (ReplayFast.packedGroup 2 0x5c000802d007e00bc036800515be377c0bb803d00f50016011804e8003001c00683ad01ae0514019800111a6045455887e70e7203346ee80111bad0006003800d075a37ac00383ad002e001400780d31bae00e44cd8000800f036c0018009000d002e0048002800f005c003800b1bca00340098dd50002)) (q (ReplayFast.packedGroup 1 0x5401580cc800b001c00280011172002c00d828515b601243b281150e72375c01882b0800b001c00680328003000c0048003000e003401980d7028a) (ReplayFast.packedGroup 0 0xdb000200640038003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40876 : (runProg 6 (evenMask 217) (s40876,get4 s40876 0) p40876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h70 h78 h87 h88 h90 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2986,(R Z6072 u70 70),(R u1 Z3 1)⟩,⟨Z883,Z3767,Z7695,Z883⟩,⟨(R u87 Z1607 87),Z4790,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u107 Z2272 107),(R (R Z5349 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z172,(R u126 Z3188 126),(R Z6826 u88 88),Z172⟩,⟨(R Z1041 u88 88),Z4030,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u43 Z1801 43),Z4884,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2516 113),Z5489,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z348,Z3322,(R Z7005 u70 70),Z348⟩,⟨Z1221,Z4340,Z1221,Z1221⟩,⟨Z1981,Z5001,Z1981,Z1981⟩,⟨Z2669,(R (R Z5647 u26 26) u90 90),Z2669,Z2669⟩⟩,⟨⟨(R u16 Z577 16),Z3574,Z7492,(R u16 Z577 16)⟩,⟨(R Z1460 u90 90),Z4576,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2095,(R (R Z5236 u26 26) u90 90),Z2095,Z2095⟩,⟨Z2821,Z5765,Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u107 Z3044 107),(R Z6478 u88 88),(R u65 Z26 65)⟩,⟨(R Z958 u23 23),Z3818,Z7758,(R Z958 u23 23)⟩,⟨Z1630,Z4810,Z1630,Z1630⟩,⟨(R u109 Z2319 109),Z5383,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z189,Z3232,Z6859,Z189⟩,⟨Z1099,Z4074,Z1099,Z1099⟩,⟨Z1853,Z4928,Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R (R Z5591 u26 26) u90 90),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z369,Z3375,Z7140,Z369⟩,⟨(R Z1304 u90 90),(R (R Z4431 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2026,Z5018,Z2026,Z2026⟩,⟨(R u49 Z2699 49),Z5687,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z618,Z3615,(R Z7568 u88 88),Z618⟩,⟨Z1490,Z4640,Z1490,Z1490⟩,⟨Z2178,Z5257,Z2178,Z2178⟩,⟨Z2846,Z5789,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3080,(R Z6722 u70 70),(R u1 Z44 1)⟩,⟨Z994,Z3860,Z7788,Z994⟩,⟨(R (R Z1672 u80 80) u88 88),Z4842,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5433 u26 26) u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z260,Z3272,(R (R Z6934 u70 70) u88 88),Z260⟩,⟨Z1115,Z4196,Z1115,Z1115⟩,⟨Z1879,Z4949,Z1879,Z1879⟩,⟨(R u49 Z2591 49),(R (R Z5609 u26 26) u90 90),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3464,Z7410,(R u65 Z446 65)⟩,⟨Z1392,(R (R Z4456 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2056,Z5042,Z2056,Z2056⟩,⟨(R Z2755 u62 62),Z5714,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z3672,Z7608,(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R (R Z1540 u14 14) u26 26),Z4726,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u43 Z2223 43),Z5274,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2865,Z5829,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3103,Z6792,(R u65 Z116 65)⟩,⟨Z1015,Z3976,Z7819,Z1015⟩,⟨Z1756,Z4863,Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z5457,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z328,(R u126 Z3301 126),(R (R Z6973 u70 70) u88 88),Z328⟩,⟨(R u87 Z1193 87),Z4252,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z1930 109),(R (R Z4982 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2646,(R (R Z5627 u26 26) u90 90),Z2646,Z2646⟩⟩,⟨⟨(R u43 Z522 43),Z3512,Z7435,(R u43 Z522 43)⟩,⟨Z1430,Z4514,Z1430,Z1430⟩,⟨Z2079,Z5203,Z2079,Z2079⟩,⟨(R u126 Z2780 126),Z5739,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u16 Z785 16),Z3721,(R Z7657 u88 88),(R u16 Z785 16)⟩,⟨Z1576,Z4768,Z1576,Z1576⟩,⟨(R u107 Z2240 107),Z5303,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2893,Z5863,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u43 Z3005 43),Z6168,(R u1 Z9 1)⟩,⟨Z906,Z3793,Z7733,Z906⟩,⟨Z1611,Z4794,Z1611,Z1611⟩,⟨(R u107 Z2276 107),Z5363,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z176,(R u126 Z3195 126),Z6840,Z176⟩,⟨(R Z1064 u23 23),Z4038,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1818 107),Z4894,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),Z5496,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z356,Z3326,(R Z7012 u70 70),Z356⟩,⟨(R Z1225 u23 23),Z4354,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R (R Z1994 u70 70) u110 110),Z5005,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2673,Z5656,Z2673,Z2673⟩⟩,⟨⟨Z594,Z3581,(R Z7511 u88 88),Z594⟩,⟨Z1464,Z4596,Z1464,Z1464⟩,⟨Z2099,(R (R Z5240 u26 26) u90 90),Z2099,Z2099⟩,⟨(R u87 Z2828 87),Z5771,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3057,Z6597,(R u65 Z30 65)⟩,⟨(R u87 Z968 87),Z3826,Z7770,(R u87 Z968 87)⟩,⟨Z1636,(R (R Z4828 u26 26) u90 90),Z1636,Z1636⟩,⟨(R u109 Z2323 109),Z5392,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z193,Z3237,Z6868,Z193⟩,⟨Z1103,Z4084,Z1103,Z1103⟩,⟨Z1862,Z4932,Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R (R Z5595 u26 26) u90 90),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z386,Z3382,Z7160,Z386⟩,⟨Z1361,(R (R Z4435 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2043,Z5023,Z2043,Z2043⟩,⟨(R u113 Z2712 113),Z5697,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3620,(R Z7574 u88 88),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1497,Z4676,Z1497,Z1497⟩,⟨Z2201,Z5261,Z2201,Z2201⟩,⟨Z2850,Z5799,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3089,(R Z6736 u88 88),(R u65 Z65 65)⟩,⟨Z998,Z3864,Z7793,Z998⟩,⟨(R (R Z1677 u80 80) u88 88),Z4848,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5438 u26 26) u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3282,(R Z6941 u70 70),(R Z269 u14 14)⟩,⟨Z1139,Z4214,Z1139,Z1139⟩,⟨Z1885,Z4955,Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R (R Z5613 u26 26) u90 90),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z474,Z3473,Z7415,Z474⟩,⟨Z1407,(R (R Z4466 u26 26) u90 90),Z1407,Z1407⟩,⟨Z2060,Z5047,Z2060,Z2060⟩,⟨(R Z2760 u62 62),Z5720,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u16 Z732 16),Z3680,(R Z7643 u88 88),(R u16 Z732 16)⟩,⟨Z1547,Z4736,Z1547,Z1547⟩,⟨(R u107 Z2227 107),Z5282,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2869,Z5836,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u45 Z3121 45),Z6800,(R u65 Z126 65)⟩,⟨Z1023,Z3989,Z7836,Z1023⟩,⟨Z1771,Z4868,Z1771,Z1771⟩,⟨(R u49 Z2500 49),Z5473,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u87 Z332 87),(R u126 Z3305 126),(R (R Z6978 u70 70) u88 88),(R u87 Z332 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4296,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1943,(R (R Z4986 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2650,(R (R Z5632 u26 26) u90 90),Z2650,Z2650⟩⟩,⟨⟨(R u107 Z542 107),Z3522,Z7449,(R u107 Z542 107)⟩,⟨(R Z1434 u26 26),Z4532,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2083,(R (R Z5209 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2792,Z5746,Z2792,Z2792⟩⟩,⟨⟨(R u16 Z795 16),Z3735,(R Z7662 u88 88),(R u16 Z795 16)⟩,⟨Z1584,Z4773,Z1584,Z1584⟩,⟨(R u43 Z2244 43),Z5309,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2934 113),Z6000,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u43 Z3018 43),Z6316,(R u1 Z18 1)⟩,⟨(R Z930 u90 90),Z3800,Z7737,(R Z930 u90 90)⟩,⟨(R u87 Z1615 87),(R (R Z4800 u26 26) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2297 45),Z5373,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z180,(R u126 (R Z3205 u110 110) 126),Z6844,Z180⟩,⟨(R u87 Z1072 87),Z4056,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1833,Z4900,Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z5502,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z360,Z3339,(R Z7033 u70 70),Z360⟩,⟨Z1267,Z4366,Z1267,Z1267⟩,⟨Z2006,Z5009,Z2006,Z2006⟩,⟨Z2677,Z5665,Z2677,Z2677⟩⟩,⟨⟨Z607,Z3598,Z7530,Z607⟩,⟨Z1468,Z4612,Z1468,Z1468⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5244 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2833 87),Z5776,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨Z35,Z3067,Z6610,Z35⟩,⟨(R u87 Z979 87),Z3830,Z7775,(R u87 Z979 87)⟩,⟨(R u16 Z1641 16),(R (R Z4832 u26 26) u90 90),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 Z2327 109),Z5408,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3260,Z6872,(R u1 Z206 1)⟩,⟨Z1107,Z4100,Z1107,Z1107⟩,⟨Z1867,(R (R Z4939 u26 26) u90 90),Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R (R Z5600 u26 26) u90 90),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3417,Z7166,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1374,(R (R Z4444 u26 26) u90 90),Z1374,Z1374⟩,⟨Z2048,Z5028,Z2048,Z2048⟩,⟨(R u113 Z2719 113),Z5704,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3641,Z7593,(R u109 Z660 109)⟩,⟨Z1507,Z4694,Z1507,Z1507⟩,⟨Z2205,Z5265,Z2205,Z2205⟩,⟨Z2855,Z5806,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3094,Z6758,(R Z87 u70 70)⟩,⟨Z1002,Z3880,Z7798,Z1002⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4853,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u110 110),Z5443,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨(R Z273 u14 14),(R u126 Z3292 126),(R Z6950 u70 70),(R Z273 u14 14)⟩,⟨(R u87 Z1185 87),Z4224,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1889,Z4960,Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R (R Z5618 u26 26) u90 90),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3493,(R Z7424 u88 88),(R u78 Z492 78)⟩,⟨Z1411,Z4474,Z1411,Z1411⟩,⟨Z2064,Z5053,Z2064,Z2064⟩,⟨(R u126 Z2771 126),Z5727,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z772 u80 80),Z3686,(R Z7648 u88 88),(R Z772 u80 80)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z4741,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u107 Z2232 107),Z5289,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2878,Z5844,Z2878,Z2878⟩⟩⟩,⟨⟨⟨Z139,(R u126 (R u109 Z3141 109) 126),Z6809,Z139⟩,⟨Z1030,(R (R Z3997 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1779,Z4872,Z1779,Z1779⟩,⟨(R u113 Z2508 113),Z5478,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3309,(R Z6992 u70 70),(R u87 Z336 87)⟩,⟨Z1213,(R (R Z4319 u26 26) u90 90),Z1213,Z1213⟩,⟨Z1962,Z4991,Z1962,Z1962⟩,⟨Z2659,(R (R Z5637 u26 26) u90 90),Z2659,Z2659⟩⟩,⟨⟨(R u107 Z551 107),Z3546,Z7455,(R u107 Z551 107)⟩,⟨Z1446,Z4544,Z1446,Z1446⟩,⟨Z2087,Z5214,Z2087,Z2087⟩,⟨(R Z2810 u23 23),Z5756,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3758,(R Z7672 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1594 u23 23),Z4777,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u43 Z2248 43),(R (R Z5341 u26 26) u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2949,Z6008,Z2949,Z2949⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u107 Z3035 107),(R Z6458 u88 88),(R u65 Z22 65)⟩,⟨(R Z934 u90 90),Z3811,Z7744,(R Z934 u90 90)⟩,⟨Z1621,Z4805,Z1621,Z1621⟩,⟨(R u45 Z2306 45),Z5378,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z185,(R u126 (R Z3210 u110 110) 126),Z6851,Z185⟩,⟨Z1095,Z4063,Z1095,Z1095⟩,⟨Z1841,(R (R Z4924 u26 26) u90 90),Z1841,Z1841⟩,⟨(R u49 Z2528 49),(R (R Z5587 u26 26) u90 90),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z365,Z3357,(R Z7112 u88 88),Z365⟩,⟨(R Z1279 u26 26),(R (R Z4426 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2018,Z5014,Z2018,Z2018⟩,⟨Z2681,Z5679,Z2681,Z2681⟩⟩,⟨⟨(R Z614 u80 80),Z3603,Z7534,(R Z614 u80 80)⟩,⟨Z1477,Z4628,Z1477,Z1477⟩,⟨Z2155,Z5250,Z2155,Z2155⟩,⟨Z2842,Z5782,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3075,Z6685,(R u1 Z40 1)⟩,⟨Z990,Z3848,Z7781,Z990⟩,⟨Z1647,(R (R Z4837 u26 26) u90 90),Z1647,Z1647⟩,⟨(R u45 Z2334 45),Z5414,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3264,(R (R Z6889 u70 70) u88 88),(R u65 Z237 65)⟩,⟨Z1111,Z4112,Z1111,Z1111⟩,⟨Z1874,Z4945,Z1874,Z1874⟩,⟨(R u49 Z2576 49),(R (R Z5604 u26 26) u90 90),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3437,(R Z7399 u88 88),(R u1 Z414 1)⟩,⟨Z1385,(R (R Z4451 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2052,Z5035,Z2052,Z2052⟩,⟨Z2734,Z5710,Z2734,Z2734⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z3654,Z7600,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1516,Z4708,Z1516,Z1516⟩,⟨(R u43 Z2213 43),Z5270,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2859,Z5815,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3099,Z6783,(R u1 Z100 1)⟩,⟨Z1006,Z3884,Z7810,Z1006⟩,⟨Z1742,Z4858,Z1742,Z1742⟩,⟨(R Z2486 u80 80),Z5449,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z309,Z3297,(R Z6963 u70 70),Z309⟩,⟨(R u87 Z1189 87),Z4240,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 Z1899 45),Z4965,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2633,(R (R Z5622 u26 26) u90 90),Z2633,Z2633⟩⟩,⟨⟨(R u78 Z503 78),Z3500,(R Z7429 u88 88),(R u78 Z503 78)⟩,⟨Z1419,Z4494,Z1419,Z1419⟩,⟨Z2068,Z5198,Z2068,Z2068⟩,⟨Z2776,Z5732,Z2776,Z2776⟩⟩,⟨⟨Z776,Z3715,(R Z7653 u88 88),Z776⟩,⟨(R u126 (R u78 Z1565 78) 126),Z4746,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u107 Z2236 107),Z5298,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2889 u88 88),Z5854,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨Z160,(R u109 Z3150 109),(R Z6821 u88 88),Z160⟩,⟨(R Z1037 u88 88),Z4008,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1784,Z4879,Z1784,Z1784⟩,⟨(R u113 Z2512 113),Z5483,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3318,(R Z7001 u70 70),(R u87 Z343 87)⟩,⟨Z1217,Z4325,Z1217,Z1217⟩,⟨Z1969,Z4996,Z1969,Z1969⟩,⟨Z2663,(R (R Z5642 u26 26) u90 90),Z2663,Z2663⟩⟩,⟨⟨(R u107 Z558 107),Z3553,Z7460,(R u107 Z558 107)⟩,⟨Z1456,Z4566,Z1456,Z1456⟩,⟨Z2091,Z5218,Z2091,Z2091⟩,⟨Z2815,Z5761,Z2815,Z2815⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3762,(R Z7681 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1603 87),Z4783,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u43 Z2252 43),(R (R Z5345 u26 26) u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z2973 126),(R (R Z6056 u70 70) u88 88),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z2989 126),(R Z6082 u70 70),(R u1 Z4 1)⟩,⟨Z899,Z3769,Z7700,Z899⟩,⟨Z1608,Z4791,Z1608,Z1608⟩,⟨(R u107 Z2273 107),(R (R Z5351 u26 26) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z173,(R u126 Z3189 126),(R Z6828 u88 88),Z173⟩,⟨Z1042,Z4032,Z1042,Z1042⟩,⟨(R u43 Z1802 43),Z4890,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2517 113),Z5490,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z353,Z3323,(R Z7006 u70 70),Z353⟩,⟨(R Z1222 u23 23),Z4342,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R Z1990 u110 110),Z5002,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2670,(R (R Z5649 u26 26) u90 90),Z2670,Z2670⟩⟩,⟨⟨Z579,Z3575,(R Z7502 u88 88),Z579⟩,⟨(R Z1461 u90 90),Z4580,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2096,(R (R Z5237 u26 26) u90 90),Z2096,Z2096⟩,⟨(R u87 Z2822 87),Z5767,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u107 Z3045 107),Z6545,(R u65 Z27 65)⟩,⟨(R Z959 u23 23),Z3820,Z7762,(R Z959 u23 23)⟩,⟨(R u16 Z1631 16),Z4812,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 Z2320 109),Z5384,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z190,Z3234,Z6863,Z190⟩,⟨Z1100,Z4076,Z1100,Z1100⟩,⟨Z1856,Z4929,Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R (R Z5592 u26 26) u90 90),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3376,Z7144,(R u16 Z370 16)⟩,⟨(R Z1305 u90 90),(R (R Z4432 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2032,Z5020,Z2032,Z2032⟩,⟨(R u49 Z2700 49),Z5690,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u45 Z634 45),Z3616,(R Z7569 u88 88),(R u45 Z634 45)⟩,⟨Z1492,Z4648,Z1492,Z1492⟩,⟨Z2179,Z5258,Z2179,Z2179⟩,⟨Z2847,Z5792,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3082,(R Z6723 u70 70),(R u1 Z45 1)⟩,⟨Z995,Z3861,Z7789,Z995⟩,⟨(R Z1673 u88 88),Z4843,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5434 u26 26) u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z263,Z3273,(R Z6936 u70 70),Z263⟩,⟨Z1126,(R (R Z4202 u26 26) u90 90),Z1126,Z1126⟩,⟨Z1880,Z4951,Z1880,Z1880⟩,⟨(R u113 Z2602 113),(R (R Z5610 u26 26) u90 90),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3465,(R Z7411 u88 88),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z4458 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2057,Z5043,Z2057,Z2057⟩,⟨(R Z2756 u62 62),Z5716,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z3675,Z7611,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R (R Z1541 u26 26) u62 62),Z4728,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u43 Z2224 43),Z5276,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2866,Z5831,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3104,(R Z6794 u88 88),(R u65 Z117 65)⟩,⟨Z1017,Z3982,Z7822,Z1017⟩,⟨Z1768,Z4864,Z1768,Z1768⟩,⟨(R u49 Z2496 49),Z5459,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u87 Z329 87),(R u126 Z3302 126),(R (R Z6974 u70 70) u88 88),(R u87 Z329 87)⟩,⟨(R u87 Z1194 87),Z4280,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z1931 109),(R (R Z4983 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2647,(R (R Z5628 u26 26) u90 90),Z2647,Z2647⟩⟩,⟨⟨(R u43 Z525 43),Z3517,Z7444,(R u43 Z525 43)⟩,⟨Z1431,Z4516,Z1431,Z1431⟩,⟨Z2080,Z5204,Z2080,Z2080⟩,⟨Z2783,Z5740,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z786 16),Z3722,(R Z7658 u88 88),(R u16 Z786 16)⟩,⟨Z1578,Z4769,Z1578,Z1578⟩,⟨(R u107 Z2241 107),Z5304,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u49 Z2902 49),Z5865,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u43 Z3009 43),(R Z6302 u88 88),(R u1 Z11 1)⟩,⟨(R Z907 u26 26),Z3794,Z7734,(R Z907 u26 26)⟩,⟨(R u87 Z1612 87),Z4795,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u107 Z2277 107),Z5364,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z177,(R u126 Z3197 126),Z6841,Z177⟩,⟨(R Z1065 u23 23),Z4040,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1819 107),Z4895,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),Z5498,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z357,Z3328,(R Z7015 u70 70),Z357⟩,⟨(R Z1226 u23 23),Z4356,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R (R Z1995 u70 70) u110 110),Z5006,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2674,Z5658,Z2674,Z2674⟩⟩,⟨⟨Z599,Z3589,Z7522,Z599⟩,⟨(R Z1465 u90 90),Z4600,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2100,(R (R Z5241 u26 26) u90 90),Z2100,Z2100⟩,⟨Z2830,Z5773,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3061,Z6598,(R u65 Z31 65)⟩,⟨(R u87 Z969 87),Z3827,Z7771,(R u87 Z969 87)⟩,⟨(R u16 Z1637 16),(R (R Z4829 u26 26) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 Z2324 109),Z5393,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z194,Z3242,Z6869,Z194⟩,⟨Z1104,Z4088,Z1104,Z1104⟩,⟨Z1863,Z4933,Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R (R Z5597 u26 26) u90 90),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3388,Z7162,(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1362,(R (R Z4436 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2044,Z5024,Z2044,Z2044⟩,⟨(R u113 Z2713 113),Z5699,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3632,(R Z7575 u88 88),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1500,Z4680,Z1500,Z1500⟩,⟨(R Z2202 u110 110),Z5262,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2851,Z5802,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3091,Z6739,(R u65 Z69 65)⟩,⟨Z999,Z3866,Z7794,Z999⟩,⟨Z1678,Z4849,Z1678,Z1678⟩,⟨Z2435,(R (R Z5439 u26 26) u90 90),Z2435,Z2435⟩⟩,⟨⟨Z270,Z3283,(R Z6942 u70 70),Z270⟩,⟨(R (R Z1142 u70 70) u88 88),Z4216,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1886,Z4957,Z1886,Z1886⟩,⟨(R u113 Z2612 113),(R (R Z5614 u26 26) u90 90),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3488,Z7417,(R (R Z480 u14 14) u26 26)⟩,⟨Z1408,(R (R Z4467 u26 26) u90 90),Z1408,Z1408⟩,⟨Z2061,Z5048,Z2061,Z2061⟩,⟨(R u126 Z2762 126),Z5721,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z750,Z3682,(R Z7644 u88 88),Z750⟩,⟨(R u78 Z1548 78),(R (R Z4738 u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2228 107),Z5284,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2872,Z5840,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u126 (R u109 Z3134 109) 126),Z6801,(R u65 Z127 65)⟩,⟨Z1024,Z3990,Z7841,Z1024⟩,⟨Z1772,Z4869,Z1772,Z1772⟩,⟨(R u49 Z2505 49),Z5474,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z333,(R u126 Z3306 126),(R (R Z6980 u70 70) u88 88),Z333⟩,⟨(R (R u87 Z1198 87) u88 88),Z4300,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1950,(R (R Z4987 u26 26) u90 90),Z1950,Z1950⟩,⟨Z2651,(R (R Z5633 u26 26) u90 90),Z2651,Z2651⟩⟩,⟨⟨(R u107 Z545 107),Z3524,Z7452,(R u107 Z545 107)⟩,⟨(R Z1435 u26 26),Z4534,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2084,Z5210,Z2084,Z2084⟩,⟨Z2795,Z5749,Z2795,Z2795⟩⟩,⟨⟨(R u16 Z796 16),Z3739,(R Z7663 u88 88),(R u16 Z796 16)⟩,⟨Z1585,Z4774,Z1585,Z1585⟩,⟨(R u43 Z2245 43),Z5311,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2937 113),Z6005,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z3028 107),Z6334,(R u65 Z19 65)⟩,⟨(R Z931 u90 90),Z3803,Z7738,(R Z931 u90 90)⟩,⟨(R u87 Z1616 87),Z4801,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2298 45),Z5374,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z182,(R u126 (R Z3207 u110 110) 126),Z6847,Z182⟩,⟨(R u87 Z1082 87),Z4060,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1837,Z4902,Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z5503,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3351,Z7073,(R u16 Z361 16)⟩,⟨(R Z1275 u26 26),Z4368,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2009,Z5011,Z2009,Z2009⟩,⟨Z2678,Z5671,Z2678,Z2678⟩⟩,⟨⟨Z611,Z3599,Z7531,Z611⟩,⟨Z1471,Z4620,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5246 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,Z5778,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3070,Z6612,(R u1 Z36 1)⟩,⟨(R u87 Z980 87),Z3831,Z7776,(R u87 Z980 87)⟩,⟨(R u16 Z1642 16),(R (R Z4833 u26 26) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R (R u109 Z2328 109) u110 110),Z5409,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R u65 Z231 65),Z3261,Z6873,(R u65 Z231 65)⟩,⟨Z1108,Z4102,Z1108,Z1108⟩,⟨Z1869,Z4941,Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R (R Z5601 u26 26) u90 90),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3418,Z7253,(R (R Z404 u80 80) u88 88)⟩,⟨Z1375,(R (R Z4446 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2049,Z5031,Z2049,Z2049⟩,⟨(R u113 Z2720 113),Z5706,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3644,Z7596,(R u109 Z663 109)⟩,⟨Z1509,Z4696,Z1509,Z1509⟩,⟨(R Z2206 u110 110),Z5267,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2856,Z5807,Z2856,Z2856⟩⟩⟩,⟨⟨⟨Z88,Z3095,Z6760,Z88⟩,⟨Z1003,Z3881,Z7799,Z1003⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4854,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2483 u80 80) u110 110),Z5445,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z300,(R u126 Z3293 126),(R (R Z6959 u70 70) u88 88),Z300⟩,⟨(R u87 Z1186 87),Z4232,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1890,Z4961,Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R (R Z5619 u26 26) u90 90),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3495,(R Z7425 u88 88),(R u78 Z496 78)⟩,⟨Z1412,Z4480,Z1412,Z1412⟩,⟨Z2065,Z5055,Z2065,Z2065⟩,⟨Z2772,Z5728,Z2772,Z2772⟩⟩,⟨⟨(R Z773 u80 80),Z3707,(R Z7650 u88 88),(R Z773 u80 80)⟩,⟨(R u78 Z1559 78),Z4742,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2233 107),Z5291,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2883,Z5849,Z2883,Z2883⟩⟩⟩,⟨⟨⟨Z141,(R u109 Z3143 109),Z6812,Z141⟩,⟨Z1031,(R (R Z3998 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1780,Z4873,Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z5480,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3310,(R Z6993 u70 70),(R u87 Z340 87)⟩,⟨Z1214,(R (R Z4320 u26 26) u90 90),Z1214,Z1214⟩,⟨Z1964,Z4993,Z1964,Z1964⟩,⟨Z2660,(R (R Z5638 u26 26) u90 90),Z2660,Z2660⟩⟩,⟨⟨(R u107 Z554 107),Z3547,Z7456,(R u107 Z554 107)⟩,⟨Z1447,Z4552,Z1447,Z1447⟩,⟨Z2088,Z5215,Z2088,Z2088⟩,⟨(R Z2811 u23 23),Z5757,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3759,(R Z7673 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1600 87),Z4779,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u43 Z2249 43),(R (R Z5342 u26 26) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2960,Z6014,Z2960,Z2960⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u107 Z3037 107),(R Z6460 u88 88),(R u65 Z23 65)⟩,⟨Z936,Z3813,Z7753,Z936⟩,⟨Z1625,Z4806,Z1625,Z1625⟩,⟨(R u45 Z2307 45),Z5379,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z186,Z3211,Z6853,Z186⟩,⟨Z1096,Z4064,Z1096,Z1096⟩,⟨Z1847,Z4925,Z1847,Z1847⟩,⟨(R u49 Z2529 49),(R (R Z5588 u26 26) u90 90),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z366,Z3359,(R Z7113 u88 88),Z366⟩,⟨Z1299,(R (R Z4428 u26 26) u90 90),Z1299,Z1299⟩,⟨Z2020,Z5015,Z2020,Z2020⟩,⟨(R u49 Z2682 49),Z5682,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z615,Z3608,Z7536,Z615⟩,⟨Z1480,Z4630,Z1480,Z1480⟩,⟨Z2175,Z5252,Z2175,Z2175⟩,⟨Z2843,Z5783,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3076,(R Z6713 u70 70),(R u1 Z41 1)⟩,⟨Z991,Z3854,Z7782,Z991⟩,⟨Z1652,Z4838,Z1652,Z1652⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5416,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3269,(R Z6892 u70 70),(R u65 Z239 65)⟩,⟨Z1112,Z4120,Z1112,Z1112⟩,⟨Z1875,Z4946,Z1875,Z1875⟩,⟨(R u49 Z2578 49),(R (R Z5605 u26 26) u90 90),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3439,Z7401,(R u65 Z434 65)⟩,⟨Z1387,(R (R Z4452 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2053,Z5037,Z2053,Z2053⟩,⟨Z2737,Z5711,Z2737,Z2737⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z3656,Z7601,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1517,Z4712,Z1517,Z1517⟩,⟨(R u43 Z2216 43),Z5271,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2860,Z5819,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3100,Z6784,(R u1 Z101 1)⟩,⟨Z1007,Z3885,Z7813,Z1007⟩,⟨Z1745,Z4859,Z1745,Z1745⟩,⟨(R u49 Z2490 49),Z5451,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3298,(R Z6967 u70 70),(R Z321 u23 23)⟩,⟨(R u87 Z1190 87),Z4242,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z1918 109),(R (R Z4979 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2637,(R (R Z5624 u26 26) u90 90),Z2637,Z2637⟩⟩,⟨⟨(R Z509 u90 90),Z3501,(R Z7430 u88 88),(R Z509 u90 90)⟩,⟨Z1420,Z4496,Z1420,Z1420⟩,⟨Z2069,Z5199,Z2069,Z2069⟩,⟨(R u126 Z2777 126),Z5733,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u16 Z782 16),Z3716,(R Z7654 u88 88),(R u16 Z782 16)⟩,⟨Z1572,Z4747,Z1572,Z1572⟩,⟨(R u107 Z2237 107),Z5299,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2890 u88 88),Z5857,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩⟩,⟨⟨⟨Z161,(R u109 Z3151 109),(R Z6823 u88 88),Z161⟩,⟨(R Z1038 u88 88),Z4012,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u43 Z1789 43),Z4880,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),Z5484,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z344,Z3319,(R Z7002 u70 70),Z344⟩,⟨Z1218,Z4326,Z1218,Z1218⟩,⟨Z1970,Z4997,Z1970,Z1970⟩,⟨Z2664,(R (R Z5643 u26 26) u90 90),Z2664,Z2664⟩⟩,⟨⟨Z559,Z3555,Z7464,Z559⟩,⟨Z1457,Z4568,Z1457,Z1457⟩,⟨Z2092,Z5219,Z2092,Z2092⟩,⟨(R u87 Z2817 87),Z5762,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3763,(R Z7684 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,(R (R Z4786 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u107 Z2269 107),(R (R Z5346 u26 26) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z2978 126),(R Z6066 u70 70),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2996 u90 90),(R Z6086 u70 70),(R u1 Z5 1)⟩,⟨(R Z904 u26 26),Z3773,Z7704,(R Z904 u26 26)⟩,⟨(R u87 Z1609 87),Z4792,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u107 Z2274 107),Z5357,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z174,(R u126 Z3191 126),Z6833,Z174⟩,⟨Z1062,Z4034,Z1062,Z1062⟩,⟨Z1807,Z4891,Z1807,Z1807⟩,⟨(R u113 Z2518 113),Z5491,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z354,Z3324,(R Z7007 u70 70),Z354⟩,⟨(R Z1223 u23 23),Z4350,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5003,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2671,(R (R Z5651 u26 26) u90 90),Z2671,Z2671⟩⟩,⟨⟨(R u16 Z582 16),Z3578,(R Z7503 u88 88),(R u16 Z582 16)⟩,⟨(R Z1462 u90 90),Z4588,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨Z2097,(R (R Z5238 u26 26) u90 90),Z2097,Z2097⟩,⟨(R u87 Z2823 87),Z5768,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3047,Z6554,(R u65 Z28 65)⟩,⟨Z960,Z3823,Z7764,Z960⟩,⟨(R u16 Z1633 16),(R (R Z4826 u26 26) u90 90),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 Z2321 109),Z5385,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z191,Z3235,Z6864,Z191⟩,⟨Z1101,Z4080,Z1101,Z1101⟩,⟨Z1858,Z4930,Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R (R Z5593 u26 26) u90 90),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3378,Z7148,(R u16 Z371 16)⟩,⟨Z1306,(R (R Z4433 u26 26) u90 90),Z1306,Z1306⟩,⟨Z2038,Z5021,Z2038,Z2038⟩,⟨Z2705,Z5694,Z2705,Z2705⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3617,(R Z7570 u88 88),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1493,Z4656,Z1493,Z1493⟩,⟨Z2196,Z5259,Z2196,Z2196⟩,⟨Z2848,Z5793,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3083,(R Z6725 u70 70),(R u65 Z63 65)⟩,⟨Z996,Z3862,Z7790,Z996⟩,⟨(R (R Z1675 u80 80) u88 88),Z4844,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5435 u26 26) u90 90),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z266,Z3274,(R Z6937 u70 70),Z266⟩,⟨Z1128,(R (R Z4204 u26 26) u90 90),Z1128,Z1128⟩,⟨Z1882,(R (R Z4953 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u113 Z2603 113),(R (R Z5611 u26 26) u90 90),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3467,Z7413,Z459⟩,⟨Z1394,(R (R Z4460 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2058,Z5044,Z2058,Z2058⟩,⟨Z2757,Z5717,Z2757,Z2757⟩⟩,⟨⟨Z724,Z3677,Z7629,Z724⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z4734,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2225 43),Z5279,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2867,Z5832,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3105,Z6796,(R u65 Z118 65)⟩,⟨Z1018,Z3984,Z7826,Z1018⟩,⟨Z1769,Z4865,Z1769,Z1769⟩,⟨(R u49 Z2497 49),Z5460,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z330,(R u126 Z3303 126),(R (R Z6976 u70 70) u88 88),Z330⟩,⟨(R (R u87 Z1195 87) u88 88),Z4284,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 Z1936 109),(R (R Z4984 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2648,(R (R Z5629 u26 26) u90 90),Z2648,Z2648⟩⟩,⟨⟨(R u43 Z530 43),Z3519,Z7447,(R u43 Z530 43)⟩,⟨Z1432,Z4520,Z1432,Z1432⟩,⟨Z2081,Z5205,Z2081,Z2081⟩,⟨Z2787,Z5743,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z787 16),Z3724,(R Z7659 u88 88),(R u16 Z787 16)⟩,⟨Z1579,(R (R Z4771 u26 26) u90 90),Z1579,Z1579⟩,⟨Z2242,Z5306,Z2242,Z2242⟩,⟨(R u113 Z2921 113),Z5867,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u43 Z3011 43),(R Z6304 u88 88),(R u1 Z12 1)⟩,⟨(R Z908 u26 26),Z3795,Z7735,(R Z908 u26 26)⟩,⟨(R u87 Z1613 87),Z4796,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u107 Z2278 107),Z5368,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z178,(R u126 Z3199 126),Z6842,Z178⟩,⟨(R u87 Z1070 87),Z4048,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1827 107),Z4897,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,Z5499,Z2522,Z2522⟩⟩,⟨⟨(R u16 Z358 16),Z3335,(R Z7018 u70 70),(R u16 Z358 16)⟩,⟨Z1227,Z4358,Z1227,Z1227⟩,⟨Z1996,Z5007,Z1996,Z1996⟩,⟨Z2675,Z5660,Z2675,Z2675⟩⟩,⟨⟨Z605,Z3591,Z7525,Z605⟩,⟨Z1466,Z4604,Z1466,Z1466⟩,⟨Z2101,(R (R Z5242 u26 26) u90 90),Z2101,Z2101⟩,⟨(R u87 Z2831 87),Z5774,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3063,Z6599,(R u65 Z32 65)⟩,⟨Z971,Z3828,Z7772,Z971⟩,⟨(R u16 Z1639 16),(R (R Z4830 u26 26) u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u109 Z2325 109),Z5404,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3246,Z6870,(R u1 Z195 1)⟩,⟨Z1105,Z4092,Z1105,Z1105⟩,⟨Z1864,Z4934,Z1864,Z1864⟩,⟨(R u113 Z2554 113),(R (R Z5598 u26 26) u90 90),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3412,Z7164,(R (R Z401 u70 70) u80 80)⟩,⟨Z1365,(R (R Z4438 u26 26) u90 90),Z1365,Z1365⟩,⟨Z2046,Z5025,Z2046,Z2046⟩,⟨(R u113 Z2714 113),Z5701,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3635,(R Z7577 u88 88),(R u109 Z657 109)⟩,⟨Z1503,Z4684,Z1503,Z1503⟩,⟨(R Z2203 u110 110),Z5263,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2852,Z5803,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3092,Z6742,(R u65 Z70 65)⟩,⟨Z1000,Z3868,Z7795,Z1000⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4850,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2456,(R (R Z5440 u26 26) u90 90),Z2456,Z2456⟩⟩,⟨⟨(R Z271 u14 14),Z3284,(R Z6944 u70 70),(R Z271 u14 14)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4218,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1887,Z4958,Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R (R Z5616 u26 26) u90 90),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3489,Z7419,(R (R Z484 u14 14) u26 26)⟩,⟨Z1409,(R (R Z4468 u26 26) u90 90),Z1409,Z1409⟩,⟨Z2062,Z5050,Z2062,Z2062⟩,⟨(R u126 Z2768 126),Z5722,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z764,Z3683,(R Z7646 u88 88),Z764⟩,⟨(R u126 Z1549 126),Z4739,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2229 107),Z5287,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2874,Z5842,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 (R u109 Z3137 109) 126),Z6805,(R u65 Z128 65)⟩,⟨Z1025,Z3991,Z7845,Z1025⟩,⟨Z1775,Z4870,Z1775,Z1775⟩,⟨(R u113 Z2506 113),Z5476,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3307,(R (R Z6981 u70 70) u88 88),(R u87 Z334 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4310,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1956,(R (R Z4988 u26 26) u90 90),Z1956,Z1956⟩,⟨Z2653,(R (R Z5634 u26 26) u90 90),Z2653,Z2653⟩⟩,⟨⟨(R u107 Z547 107),Z3525,Z7453,(R u107 Z547 107)⟩,⟨Z1444,Z4536,Z1444,Z1444⟩,⟨Z2085,Z5211,Z2085,Z2085⟩,⟨Z2801,Z5751,Z2801,Z2801⟩⟩,⟨⟨(R u16 Z797 16),Z3741,(R Z7665 u88 88),(R u16 Z797 16)⟩,⟨Z1588,Z4775,Z1588,Z1588⟩,⟨(R u43 Z2246 43),(R (R Z5314 u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2942,Z6006,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z3031 107),Z6368,(R u65 Z20 65)⟩,⟨Z932,Z3806,Z7739,Z932⟩,⟨Z1617,Z4802,Z1617,Z1617⟩,⟨(R u45 Z2299 45),Z5375,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z183,(R u126 (R Z3208 u110 110) 126),Z6849,Z183⟩,⟨(R u87 Z1084 87),Z4061,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1838,Z4921,Z1838,Z1838⟩,⟨(R u49 Z2526 49),Z5505,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z363,Z3352,Z7086,Z363⟩,⟨(R Z1276 u26 26),(R (R Z4422 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2015,Z5012,Z2015,Z2015⟩,⟨Z2679,Z5674,Z2679,Z2679⟩⟩,⟨⟨(R Z612 u80 80),Z3601,Z7532,(R Z612 u80 80)⟩,⟨Z1472,Z4624,Z1472,Z1472⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5247,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,Z5779,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3073,Z6634,(R u1 Z38 1)⟩,⟨Z986,Z3845,Z7777,Z986⟩,⟨Z1643,(R (R Z4834 u26 26) u90 90),Z1643,Z1643⟩,⟨(R u45 Z2330 45),Z5411,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3262,Z6877,(R u65 Z232 65)⟩,⟨Z1109,Z4104,Z1109,Z1109⟩,⟨Z1870,Z4943,Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R (R Z5602 u26 26) u90 90),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3432,Z7264,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1383,(R (R Z4448 u26 26) u90 90),Z1383,Z1383⟩,⟨Z2050,Z5032,Z2050,Z2050⟩,⟨(R u113 Z2726 113),Z5708,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z664 109),Z3652,Z7598,(R u109 Z664 109)⟩,⟨Z1513,Z4698,Z1513,Z1513⟩,⟨(R u43 Z2211 43),Z5268,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2857,Z5808,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3096,Z6779,(R u1 Z89 1)⟩,⟨Z1004,Z3882,Z7802,Z1004⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4855,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2484 u80 80) u110 110),Z5446,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z305,(R u126 Z3294 126),(R Z6961 u70 70),Z305⟩,⟨(R u87 Z1187 87),Z4234,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 Z1892 45),Z4962,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R (R Z5620 u26 26) u90 90),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z498 78),Z3496,(R Z7426 u88 88),(R u78 Z498 78)⟩,⟨Z1413,Z4484,Z1413,Z1413⟩,⟨Z2066,(R (R Z5195 u26 26) u90 90),Z2066,Z2066⟩,⟨(R u126 Z2774 126),Z5729,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z774 u80 80),Z3708,(R Z7651 u88 88),(R Z774 u80 80)⟩,⟨(R u126 Z1560 126),Z4743,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u107 Z2234 107),Z5293,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2887,Z5851,Z2887,Z2887⟩⟩⟩,⟨⟨⟨Z158,(R u109 Z3145 109),(R Z6819 u88 88),Z158⟩,⟨Z1035,(R (R Z4000 u26 26) u90 90),Z1035,Z1035⟩,⟨Z1781,Z4875,Z1781,Z1781⟩,⟨(R u113 Z2510 113),Z5481,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z341,Z3315,(R Z6997 u70 70),Z341⟩,⟨Z1215,Z4322,Z1215,Z1215⟩,⟨Z1965,Z4994,Z1965,Z1965⟩,⟨Z2661,(R (R Z5639 u26 26) u90 90),Z2661,Z2661⟩⟩,⟨⟨(R u107 Z556 107),Z3550,Z7457,(R u107 Z556 107)⟩,⟨Z1448,Z4556,Z1448,Z1448⟩,⟨Z2089,Z5216,Z2089,Z2089⟩,⟨(R Z2812 u23 23),Z5758,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3760,(R Z7675 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1601,Z4780,Z1601,Z1601⟩,⟨(R u43 Z2250 43),(R (R Z5343 u26 26) u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6044 u70 70),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z3041 107),(R Z6462 u88 88),(R u65 Z24 65)⟩,⟨Z956,Z3816,Z7754,Z956⟩,⟨Z1627,Z4808,Z1627,Z1627⟩,⟨(R u45 Z2309 45),Z5381,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z187,Z3216,Z6855,Z187⟩,⟨Z1097,(R (R Z4070 u26 26) u90 90),Z1097,Z1097⟩,⟨Z1849,Z4926,Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R (R Z5589 u26 26) u90 90),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3372,Z7138,(R u16 Z367 16)⟩,⟨(R Z1301 u90 90),(R (R Z4429 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2021,Z5016,Z2021,Z2021⟩,⟨(R u49 Z2688 49),Z5684,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3613,Z7538,(R Z616 u80 80)⟩,⟨Z1483,Z4632,Z1483,Z1483⟩,⟨Z2176,Z5253,Z2176,Z2176⟩,⟨Z2844,Z5785,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3077,(R (R Z6719 u70 70) u88 88),(R u1 Z42 1)⟩,⟨Z992,Z3858,Z7784,Z992⟩,⟨Z1658,Z4840,Z1658,Z1658⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5431 u26 26) u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z244 u70 70),Z3270,(R Z6895 u70 70),(R Z244 u70 70)⟩,⟨Z1113,Z4192,Z1113,Z1113⟩,⟨Z1876,Z4947,Z1876,Z1876⟩,⟨(R u49 Z2579 49),(R (R Z5607 u26 26) u90 90),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3460,Z7402,(R u65 Z437 65)⟩,⟨Z1388,(R (R Z4454 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2054,Z5038,Z2054,Z2054⟩,⟨Z2746,Z5712,Z2746,Z2746⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z3658,Z7602,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1519,Z4718,Z1519,Z1519⟩,⟨(R u43 Z2217 43),Z5272,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2861,Z5820,Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3101,Z6787,(R u1 Z104 1)⟩,⟨Z1008,Z3886,Z7814,Z1008⟩,⟨Z1754,Z4860,Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z5453,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3299,(R Z6970 u70 70),(R Z323 u23 23)⟩,⟨(R u87 Z1191 87),Z4244,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z1924 109),(R (R Z4980 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2639,(R (R Z5625 u26 26) u90 90),Z2639,Z2639⟩⟩,⟨⟨Z512,Z3505,(R Z7432 u88 88),Z512⟩,⟨Z1422,Z4504,Z1422,Z1422⟩,⟨Z2076,Z5200,Z2076,Z2076⟩,⟨(R u126 Z2778 126),Z5735,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u16 Z783 16),Z3718,(R Z7655 u88 88),(R u16 Z783 16)⟩,⟨Z1573,Z4748,Z1573,Z1573⟩,⟨(R u107 Z2238 107),Z5300,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2891 u88 88),Z5859,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩,⟨⟨⟨Z162,(R u126 Z3185 126),(R Z6824 u88 88),Z162⟩,⟨Z1039,Z4016,Z1039,Z1039⟩,⟨(R u43 Z1792 43),Z4882,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2514 113),Z5485,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3320,(R Z7003 u70 70),(R u87 Z345 87)⟩,⟨Z1219,Z4327,Z1219,Z1219⟩,⟨Z1972,Z4998,Z1972,Z1972⟩,⟨Z2665,(R (R Z5644 u26 26) u90 90),Z2665,Z2665⟩⟩,⟨⟨Z565,Z3557,Z7466,Z565⟩,⟨Z1458,Z4572,Z1458,Z1458⟩,⟨Z2093,Z5221,Z2093,Z2093⟩,⟨Z2818,Z5763,Z2818,Z2818⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3764,Z7691,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1605,Z4788,Z1605,Z1605⟩,⟨(R u107 Z2270 107),(R (R Z5347 u26 26) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z2983 126),(R Z6068 u70 70),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2999,Z6148,(R u1 Z8 1)⟩,⟨(R Z905 u26 26),Z3774,Z7708,(R Z905 u26 26)⟩,⟨Z1610,Z4793,Z1610,Z1610⟩,⟨(R u107 Z2275 107),Z5358,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z175,(R u126 Z3193 126),Z6839,Z175⟩,⟨(R Z1063 u23 23),Z4036,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1815 107),Z4893,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),Z5495,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3325,(R Z7008 u70 70),(R u16 Z355 16)⟩,⟨(R Z1224 u23 23),Z4352,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R (R Z1993 u70 70) u110 110),Z5004,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2672,Z5653,Z2672,Z2672⟩⟩,⟨⟨Z589,Z3579,(R Z7507 u88 88),Z589⟩,⟨(R Z1463 u90 90),Z4592,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2098,(R (R Z5239 u26 26) u90 90),Z2098,Z2098⟩,⟨Z2827,Z5770,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3052,Z6572,(R u65 Z29 65)⟩,⟨(R u87 Z967 87),Z3825,Z7769,(R u87 Z967 87)⟩,⟨Z1634,(R (R Z4827 u26 26) u90 90),Z1634,Z1634⟩,⟨(R u109 Z2322 109),Z5389,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z192,Z3236,Z6866,Z192⟩,⟨Z1102,Z4082,Z1102,Z1102⟩,⟨Z1859,Z4931,Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R (R Z5594 u26 26) u90 90),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z372,Z3380,Z7158,Z372⟩,⟨Z1360,(R (R Z4434 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2041,Z5022,Z2041,Z2041⟩,⟨(R u113 Z2708 113),Z5695,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3619,(R Z7572 u88 88),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1494,Z4674,Z1494,Z1494⟩,⟨Z2197,Z5260,Z2197,Z2197⟩,⟨Z2849,Z5798,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3087,(R Z6730 u70 70),(R u65 Z64 65)⟩,⟨Z997,Z3863,Z7791,Z997⟩,⟨(R (R Z1676 u80 80) u88 88),Z4846,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5437 u26 26) u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3281,(R Z6938 u70 70),(R Z268 u14 14)⟩,⟨Z1130,Z4212,Z1130,Z1130⟩,⟨Z1884,Z4954,Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R (R Z5612 u26 26) u90 90),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z463,Z3471,Z7414,Z463⟩,⟨Z1395,(R (R Z4465 u26 26) u90 90),Z1395,Z1395⟩,⟨Z2059,Z5046,Z2059,Z2059⟩,⟨(R Z2759 u62 62),Z5719,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u16 Z729 16),Z3679,(R Z7634 u88 88),(R u16 Z729 16)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z4735,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u107 Z2226 107),Z5281,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2868,Z5834,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u45 Z3119 45),Z6797,(R u65 Z125 65)⟩,⟨Z1019,Z3988,Z7834,Z1019⟩,⟨Z1770,Z4867,Z1770,Z1770⟩,⟨(R u49 Z2499 49),Z5461,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z331,(R u126 Z3304 126),(R (R Z6977 u70 70) u88 88),Z331⟩,⟨(R (R u87 Z1196 87) u88 88),Z4294,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1939,(R (R Z4985 u26 26) u90 90),Z1939,Z1939⟩,⟨Z2649,(R (R Z5631 u26 26) u90 90),Z2649,Z2649⟩⟩,⟨⟨(R u43 Z531 43),Z3521,Z7448,(R u43 Z531 43)⟩,⟨Z1433,Z4524,Z1433,Z1433⟩,⟨Z2082,Z5207,Z2082,Z2082⟩,⟨Z2789,Z5744,Z2789,Z2789⟩⟩,⟨⟨(R u16 Z794 16),Z3733,(R Z7661 u88 88),(R u16 Z794 16)⟩,⟨Z1582,Z4772,Z1582,Z1582⟩,⟨(R u43 Z2243 43),Z5307,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2928 113),Z5870,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u43 Z3016 43),Z6314,(R u1 Z14 1)⟩,⟨Z921,Z3799,Z7736,Z921⟩,⟨Z1614,Z4798,Z1614,Z1614⟩,⟨Z2294,Z5372,Z2294,Z2294⟩⟩,⟨⟨Z179,(R u126 Z3202 126),Z6843,Z179⟩,⟨(R u87 Z1071 87),Z4054,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z1828 107),Z4898,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z5500,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z359,Z3337,(R Z7021 u70 70),Z359⟩,⟨Z1254,Z4360,Z1254,Z1254⟩,⟨Z2003,Z5008,Z2003,Z2003⟩,⟨Z2676,Z5662,Z2676,Z2676⟩⟩,⟨⟨Z606,Z3596,Z7526,Z606⟩,⟨Z1467,Z4608,Z1467,Z1467⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5243 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2832 87),Z5775,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3065,Z6600,(R u65 Z34 65)⟩,⟨Z972,Z3829,Z7774,Z972⟩,⟨Z1640,(R (R Z4831 u26 26) u90 90),Z1640,Z1640⟩,⟨(R u109 Z2326 109),Z5407,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3258,Z6871,(R u1 Z200 1)⟩,⟨Z1106,Z4096,Z1106,Z1106⟩,⟨Z1866,Z4936,Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R (R Z5599 u26 26) u90 90),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3415,Z7165,(R (R Z402 u70 70) u88 88)⟩,⟨Z1371,(R (R Z4442 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2047,Z5026,Z2047,Z2047⟩,⟨(R u113 Z2718 113),Z5702,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3639,Z7588,(R u109 Z659 109)⟩,⟨Z1506,Z4692,Z1506,Z1506⟩,⟨(R Z2204 u110 110),Z5264,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2853,Z5804,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3093,Z6743,(R u65 Z71 65)⟩,⟨Z1001,Z3875,Z7796,Z1001⟩,⟨(R u49 (R u1 Z1694 1) 49),Z4851,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2478,(R (R Z5442 u26 26) u90 90),Z2478,Z2478⟩⟩,⟨⟨(R Z272 u14 14),(R u126 Z3291 126),(R Z6945 u70 70),(R Z272 u14 14)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4220,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1888,Z4959,Z1888,Z1888⟩,⟨(R u113 Z2614 113),(R (R Z5617 u26 26) u90 90),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3491,Z7422,(R u78 Z486 78)⟩,⟨Z1410,Z4472,Z1410,Z1410⟩,⟨Z2063,Z5051,Z2063,Z2063⟩,⟨(R u126 Z2769 126),Z5725,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z767,Z3684,(R Z7647 u88 88),Z767⟩,⟨(R u78 Z1553 78),Z4740,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2230 107),Z5288,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2877,Z5843,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 (R u109 Z3139 109) 126),(R Z6806 u88 88),(R u65 Z130 65)⟩,⟨Z1029,Z3992,Z7847,Z1029⟩,⟨Z1778,Z4871,Z1778,Z1778⟩,⟨(R u113 Z2507 113),Z5477,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z335,Z3308,(R Z6983 u70 70),Z335⟩,⟨Z1212,(R (R Z4318 u26 26) u90 90),Z1212,Z1212⟩,⟨Z1959,(R (R Z4990 u26 26) u90 90),Z1959,Z1959⟩,⟨Z2654,(R (R Z5635 u26 26) u90 90),Z2654,Z2654⟩⟩,⟨⟨(R u107 Z548 107),Z3545,Z7454,(R u107 Z548 107)⟩,⟨Z1445,Z4540,Z1445,Z1445⟩,⟨Z2086,Z5213,Z2086,Z2086⟩,⟨(R Z2809 u23 23),Z5753,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z3756,(R Z7666 u88 88),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1591,Z4776,Z1591,Z1591⟩,⟨(R u43 Z2247 43),Z5324,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2946,Z6007,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z3033 107),Z6372,(R u65 Z21 65)⟩,⟨(R Z933 u90 90),Z3810,Z7740,(R Z933 u90 90)⟩,⟨(R u87 Z1618 87),Z4804,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2300 45),Z5377,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z184,(R u126 (R Z3209 u110 110) 126),Z6850,Z184⟩,⟨Z1093,Z4062,Z1093,Z1093⟩,⟨Z1840,Z4922,Z1840,Z1840⟩,⟨(R u49 Z2527 49),Z5507,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3353,(R Z7109 u88 88),(R u16 Z364 16)⟩,⟨(R Z1278 u26 26),(R (R Z4424 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2017,Z5013,Z2017,Z2017⟩,⟨Z2680,Z5677,Z2680,Z2680⟩⟩,⟨⟨(R Z613 u80 80),Z3602,Z7533,(R Z613 u80 80)⟩,⟨Z1473,Z4626,Z1473,Z1473⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5248,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,Z5780,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3074,Z6649,(R u1 Z39 1)⟩,⟨Z989,Z3847,Z7779,Z989⟩,⟨(R u16 Z1645 16),(R (R Z4835 u26 26) u90 90),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u45 Z2331 45),Z5412,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3263,Z6878,(R u65 Z233 65)⟩,⟨Z1110,Z4108,Z1110,Z1110⟩,⟨Z1873,Z4944,Z1873,Z1873⟩,⟨Z2575,(R (R Z5603 u26 26) u90 90),Z2575,Z2575⟩⟩,⟨⟨Z406,Z3434,Z7268,Z406⟩,⟨Z1384,(R (R Z4450 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2051,Z5033,Z2051,Z2051⟩,⟨Z2731,Z5709,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z703 78),Z3653,Z7599,(R u78 Z703 78)⟩,⟨Z1514,Z4700,Z1514,Z1514⟩,⟨(R u43 Z2212 43),Z5269,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2858,Z5813,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3098,(R Z6781 u88 88),(R u1 Z91 1)⟩,⟨Z1005,Z3883,Z7803,Z1005⟩,⟨Z1731,Z4856,Z1731,Z1731⟩,⟨(R (R Z2485 u80 80) u110 110),Z5447,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z307,Z3295,(R Z6962 u70 70),Z307⟩,⟨(R u87 Z1188 87),Z4236,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z1898 45),Z4963,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,(R (R Z5621 u26 26) u90 90),Z2628,Z2628⟩⟩,⟨⟨Z500,Z3498,(R Z7428 u88 88),Z500⟩,⟨Z1418,Z4492,Z1418,Z1418⟩,⟨Z2067,Z5197,Z2067,Z2067⟩,⟨(R u126 Z2775 126),Z5731,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z775 u80 80),Z3712,(R Z7652 u88 88),(R Z775 u80 80)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z4744,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u107 Z2235 107),Z5295,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2888 u88 88),Z5853,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨Z159,(R u109 Z3147 109),(R Z6820 u88 88),Z159⟩,⟨(R Z1036 u88 88),Z4004,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1782,Z4878,Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z5482,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3317,(R Z7000 u70 70),(R u87 Z342 87)⟩,⟨Z1216,Z4324,Z1216,Z1216⟩,⟨Z1967,Z4995,Z1967,Z1967⟩,⟨Z2662,(R (R Z5640 u26 26) u90 90),Z2662,Z2662⟩⟩,⟨⟨(R u107 Z557 107),Z3551,Z7459,(R u107 Z557 107)⟩,⟨Z1449,Z4560,Z1449,Z1449⟩,⟨Z2090,Z5217,Z2090,Z2090⟩,⟨(R Z2813 u23 23),Z5760,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3761,(R Z7677 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1602,Z4781,Z1602,Z1602⟩,⟨(R u43 Z2251 43),(R (R Z5344 u26 26) u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z6054 u70 70) u88 88),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u107 Z3042 107),(R Z6474 u88 88),(R u65 Z25 65)⟩,⟨(R Z957 u23 23),Z3817,Z7757,(R Z957 u23 23)⟩,⟨(R u16 Z1628 16),Z4809,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 Z2312 45),Z5382,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z188,Z3220,Z6857,Z188⟩,⟨Z1098,(R (R Z4072 u26 26) u90 90),Z1098,Z1098⟩,⟨Z1850,Z4927,Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R (R Z5590 u26 26) u90 90),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3373,Z7139,(R u16 Z368 16)⟩,⟨(R Z1302 u90 90),(R (R Z4430 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2023,Z5017,Z2023,Z2023⟩,⟨(R u49 Z2694 49),Z5686,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z617 u80 80),Z3614,Z7542,(R Z617 u80 80)⟩,⟨Z1489,Z4636,Z1489,Z1489⟩,⟨Z2177,Z5255,Z2177,Z2177⟩,⟨Z2845,Z5787,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3078,(R Z6721 u70 70),(R u1 Z43 1)⟩,⟨Z993,Z3859,Z7786,Z993⟩,⟨Z1664,Z4841,Z1664,Z1664⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5432 u26 26) u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z251,Z3271,(R Z6933 u70 70),Z251⟩,⟨Z1114,Z4194,Z1114,Z1114⟩,⟨Z1877,Z4948,Z1877,Z1877⟩,⟨(R u49 Z2588 49),(R (R Z5608 u26 26) u90 90),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3463,Z7406,(R u65 Z440 65)⟩,⟨Z1391,(R (R Z4455 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2055,Z5039,Z2055,Z2055⟩,⟨Z2750,Z5713,Z2750,Z2750⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z3671,Z7604,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1521,Z4720,Z1521,Z1521⟩,⟨(R u43 Z2222 43),Z5273,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2864,Z5828,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3102,Z6788,(R u65 Z115 65)⟩,⟨Z1009,Z3898,Z7818,Z1009⟩,⟨Z1755,Z4861,Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z5455,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3300,(R (R Z6972 u70 70) u88 88),(R Z324 u23 23)⟩,⟨(R u87 Z1192 87),Z4250,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z1925 109),(R (R Z4981 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2645,(R (R Z5626 u26 26) u90 90),Z2645,Z2645⟩⟩,⟨⟨(R u43 Z519 43),Z3506,(R Z7433 u88 88),(R u43 Z519 43)⟩,⟨Z1423,Z4512,Z1423,Z1423⟩,⟨Z2077,Z5201,Z2077,Z2077⟩,⟨Z2779,Z5738,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z784 16),Z3719,(R Z7656 u88 88),(R u16 Z784 16)⟩,⟨Z1575,Z4750,Z1575,Z1575⟩,⟨(R u107 Z2239 107),Z5302,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2892 u88 88),Z5861,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩⟩,⟨⟨⟨Z164,(R u126 Z3186 126),(R Z6825 u88 88),Z164⟩,⟨(R Z1040 u88 88),Z4020,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u43 Z1793 43),Z4883,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2515 113),Z5487,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3321,(R Z7004 u70 70),(R u87 Z346 87)⟩,⟨Z1220,Z4338,Z1220,Z1220⟩,⟨Z1975,Z4999,Z1975,Z1975⟩,⟨Z2667,(R (R Z5646 u26 26) u90 90),Z2667,Z2667⟩⟩,⟨⟨(R u16 Z576 16),Z3572,Z7485,(R u16 Z576 16)⟩,⟨Z1459,Z4574,Z1459,Z1459⟩,⟨Z2094,(R (R Z5235 u26 26) u90 90),Z2094,Z2094⟩,⟨(R u87 Z2820 87),Z5764,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3765,Z7693,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1606 87),Z4789,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u107 Z2271 107),(R (R Z5348 u26 26) u90 90),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z2984 126),(R Z6070 u70 70),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40876 ok40876)
