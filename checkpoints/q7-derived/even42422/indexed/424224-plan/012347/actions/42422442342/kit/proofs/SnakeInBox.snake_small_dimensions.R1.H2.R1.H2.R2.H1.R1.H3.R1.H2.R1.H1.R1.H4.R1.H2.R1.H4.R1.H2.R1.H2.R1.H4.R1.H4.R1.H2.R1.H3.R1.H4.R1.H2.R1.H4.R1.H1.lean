import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33044 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215393) (lf 16791205077034) (lf 3589)) (node (lf 8737020433) (lf 7894100523119632) (lf 8737020433) (lf 8737020433)) (node (lf 27030030985) (lf 16521172658216) (lf 27030030985) (lf 27030030985)) (node (lf 12886153764576302) (lf 17620544847892) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 10884489737) (lf 23393754136) (lf 13081949796402) (lf 10884489737)) (node (lf 8470160935) (lf 7048714587756568) (lf 8470160935) (lf 8470160935)) (node (lf 8389164117101710) (lf 13217510221870) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 33485083321) (lf 17610473229320) (lf 33485083321) (lf 33485083321))) (node (node (lf 16530959) (lf 54041652) (lf 16530959) (lf 16530959)) (node (lf 17205419931290) (lf 16521168463896) (lf 17205419931290) (lf 17205419931290)) (node (lf 126681) (lf 32264720436) (lf 126681) (lf 126681)) (node (lf 67498721) (lf 13076581074964) (lf 67498721) (lf 67498721))) (node (node (lf 31186837673) (lf 8736188997316624) (lf 31186837673) (lf 31186837673)) (node (lf 98881) (lf 7190827272011806) (lf 98881) (lf 98881)) (node (lf 34553049809) (lf 7261750335934528) (lf 34553049809) (lf 34553049809)) (node (lf 197939) (lf 32779559972) (lf 197939) (lf 197939)))) (node (node (node (lf 5509489161) (lf 200045) (lf 15968178829354) (lf 5509489161)) (node (lf 32392960681) (lf 8739487532224528) (lf 32392960681) (lf 32392960681)) (node (lf 8177645701663880) (lf 12804923353132) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32409244369) (lf 28366102570) (lf 32409244369) (lf 32409244369))) (node (node (lf 76309) (lf 25005945886) (lf 8316455798995000) (lf 76309)) (node (lf 8739122741) (lf 8948808133663768) (lf 8739122741) (lf 8739122741)) (node (lf 28105874065) (lf 16517684556846) (lf 28105874065) (lf 28105874065)) (node (lf 128699) (lf 8175436989231112) (lf 128699) (lf 128699))) (node (node (lf 25440785) (lf 25818595386) (lf 25440785) (lf 25440785)) (node (lf 96941) (lf 8948396622106654) (lf 96941) (lf 96941)) (node (lf 25473609) (lf 17070915889204) (lf 25473609) (lf 25473609)) (node (lf 209815) (lf 14313536381972) (lf 209815) (lf 209815))) (node (node (lf 14641550885) (lf 8947707548285968) (lf 14641550885) (lf 14641550885)) (node (lf 25954187953) (lf 16521170036766) (lf 25954187953) (lf 25954187953)) (node (lf 27576869) (lf 8951424842508352) (lf 27576869) (lf 27576869)) (node (lf 212283) (lf 17617452562468) (lf 212283) (lf 212283)))) (node (node (node (lf 26887659657) (lf 219513) (lf 12942899700784) (lf 26887659657)) (node (lf 15450533427) (lf 17486997158928) (lf 15450533427) (lf 15450533427)) (node (lf 11688645605233732) (lf 16517684032556) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 9023792654426288) (lf 15349722413104) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 48050839) (lf 33330098216) (lf 8388199470112828) (lf 48050839)) (node (lf 8739115545) (lf 8949357889481752) (lf 8739115545) (lf 8739115545)) (node (lf 8459670569720008) (lf 16520368921646) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 34423822524) (lf 9021511193108488) (lf 34423822524) (lf 34423822524))) (node (node (lf 10280715588487684) (lf 33336389696) (lf 10280715588487684) (lf 10280715588487684)) (node (lf 17062196783) (lf 6767377853209630) (lf 17062196783) (lf 17062196783)) (node (lf 48733) (lf 16518491963446) (lf 48733) (lf 48733)) (node (lf 210207) (lf 25248680996) (lf 210207) (lf 210207))) (node (node (lf 14911036967) (lf 7259819748120592) (lf 14911036967) (lf 14911036967)) (node (lf 100933) (lf 13766462826536) (lf 100933) (lf 100933)) (node (lf 12674634408839208) (lf 16520376785996) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 201031) (lf 15966568210470) (lf 201031) (lf 201031)))) (node (node (node (lf 27829019279) (lf 23123220496) (lf 8316454725253168) (lf 27829019279)) (node (lf 8202250773) (lf 8947708622027800) (lf 8202250773) (lf 8202250773)) (node (lf 6020685853485732934) (lf 7895478670761004) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 66974455) (lf 6624438387743752) (lf 66974455) (lf 66974455))) (node (node (lf 7612489329617032) (lf 24473267246) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 17068248624296) (lf 8738938850148376) (lf 17068248624296) (lf 17068248624296)) (node (lf 32939281045) (lf 13219120837684) (lf 32939281045) (lf 32939281045)) (node (lf 8989227831901374) (lf 6626775655276558) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 7661178377) (lf 34150087776) (lf 7661178377) (lf 7661178377)) (node (lf 25684700847) (lf 7190140077239326) (lf 25684700847) (lf 25684700847)) (node (lf 128667) (lf 7894518477127738) (lf 128667) (lf 128667)) (node (lf 202023) (lf 12668020744228) (lf 202023) (lf 202023))) (node (node (lf 32128197295) (lf 13763241601040) (lf 32128197295) (lf 32128197295)) (node (lf 54366919) (lf 7472303592996904) (lf 54366919) (lf 54366919)) (node (lf 29152811) (lf 17074701267040) (lf 29152811) (lf 29152811)) (node (lf 211285) (lf 15968178829350) (lf 211285) (lf 211285))))) (node (node (node (node (lf 9735) (lf 221537) (lf 25517646890) (lf 9735)) (node (lf 10700453750263824) (lf 7050087903559696) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 31327621829) (lf 17074686586920) (lf 31327621829) (lf 31327621829)) (node (lf 32409231023) (lf 28366102564) (lf 32409231023) (lf 32409231023))) (node (node (lf 46473871) (lf 25809682456) (lf 16792815695922) (lf 46473871)) (node (lf 5588619561984091174) (lf 7893139524179992) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 10892384785) (lf 15416541866030) (lf 10892384785) (lf 10892384785)) (node (lf 33484559033) (lf 14311925765128) (lf 33484559033) (lf 33484559033))) (node (node (lf 15277104901262) (lf 122932) (lf 15277104901262) (lf 15277104901262)) (node (lf 8740173365) (lf 8741137873420312) (lf 8740173365) (lf 8740173365)) (node (lf 108183) (lf 14595931543604) (lf 108183) (lf 108183)) (node (lf 67486401) (lf 17612083841044) (lf 67486401) (lf 67486401))) (node (node (lf 7931189803) (lf 6132957760207888) (lf 7931189803) (lf 7931189803)) (node (lf 17071673) (lf 16518485671966) (lf 17071673) (lf 17071673)) (node (lf 34418834640) (lf 7473131447949376) (lf 34418834640) (lf 34418834640)) (node (lf 212277) (lf 14318368223268) (lf 212277) (lf 212277)))) (node (node (node (lf 4757210232804084740) (lf 201071) (lf 17617452562474) (lf 4757210232804084740)) (node (lf 25950507665) (lf 8739762410133520) (lf 25950507665) (lf 25950507665)) (node (lf 28088907) (lf 14591636564012) (lf 28088907) (lf 28088907)) (node (lf 34557254377) (lf 28369254442) (lf 34557254377) (lf 34557254377))) (node (node (lf 11422413333) (lf 30106239006) (lf 9023991536740408) (lf 11422413333)) (node (lf 8739122729) (lf 13764315342872) (lf 8739122729) (lf 8739122729)) (node (lf 32405562063) (lf 7472304398303278) (lf 32405562063) (lf 32405562063)) (node (lf 67499709) (lf 8175711867140104) (lf 67499709) (lf 67499709))) (node (node (lf 19804102078480) (lf 28502960186) (lf 19804102078480) (lf 19804102078480)) (node (lf 8740697631) (lf 6556134180149278) (lf 8740697631) (lf 8740697631)) (node (lf 23368217) (lf 17484844941364) (lf 23368217) (lf 23368217)) (node (lf 201993) (lf 6697694961102868) (lf 201993) (lf 201993))) (node (node (lf 14645748269) (lf 7048438636105744) (lf 14645748269) (lf 14645748269)) (node (lf 34544647857) (lf 8741138678726686) (lf 34544647857) (lf 34544647857)) (node (lf 30722597) (lf 17074692878400) (lf 30722597) (lf 30722597)) (node (lf 199997) (lf 16799258171428) (lf 199997) (lf 199997)))) (node (node (node (lf 88721) (lf 213919) (lf 16791205078064) (lf 88721)) (node (lf 10774259677816338) (lf 6132958833949720) (lf 10774259677816338) (lf 10774259677816338)) (node (lf 31863445189) (lf 7472853885685804) (lf 31863445189) (lf 31863445189)) (node (lf 125557) (lf 17620552187952) (lf 125557) (lf 125557))) (node (node (lf 6564361) (lf 24472742956) (lf 9023167439884348) (lf 6564361)) (node (lf 5622748059043647512) (lf 7260782894543896) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 8459670569717904) (lf 8951422426589230) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 6886012574028577854) (lf 19069945870) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 10351222040580135) (lf 28507678796) (lf 10351222040580135) (lf 10351222040580135)) (node (lf 17062194719) (lf 8737702704864286) (lf 17062194719) (lf 17062194719)) (node (lf 42571) (lf 16519565709366) (lf 42571) (lf 42571)) (node (lf 218399) (lf 34393312292) (lf 218399) (lf 218399))) (node (node (lf 14910510631) (lf 8948669620967440) (lf 14910510631) (lf 14910510631)) (node (lf 5840189336935760900) (lf 17065010292776) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 12674634408300584) (lf 8952251086848076) (lf 12674634408300584) (lf 12674634408300584)) (node (lf 214345) (lf 25517646886) (lf 214345) (lf 214345)))) (node (node (node (lf 27694538895) (lf 24465402896) (lf 7331842055243824) (lf 27694538895)) (node (lf 15718443541) (lf 7048439709847576) (lf 15718443541) (lf 15718443541)) (node (lf 6020685853350202382) (lf 7895890987624492) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 127609) (lf 18264639496) (lf 127609) (lf 127609))) (node (node (lf 15482395) (lf 27426068526) (lf 15482395) (lf 15482395)) (node (lf 95803) (lf 7472851201331224) (lf 95803) (lf 95803)) (node (lf 16796195850388) (lf 17479744648244) (lf 16796195850388) (lf 16796195850388)) (node (lf 17347428929) (lf 6697969033705486) (lf 17347428929) (lf 17347428929))) (node (node (lf 6587435529) (lf 5569595485728784) (lf 6587435529) (lf 6587435529)) (node (lf 34275686063) (lf 8738252460682270) (lf 34275686063) (lf 34275686063)) (node (lf 24422989) (lf 16519566757946) (lf 24422989) (lf 24422989)) (node (lf 199979) (lf 14317294477348) (lf 199979) (lf 199979))) (node (node (lf 31993716911) (lf 32250030096) (lf 31993716911) (lf 31993716911)) (node (lf 9816541705) (lf 8950047231737896) (lf 9816541705) (lf 9816541705)) (node (lf 25028547102764) (lf 55361066) (lf 25028547102764) (lf 25028547102764)) (node (lf 221525) (lf 17617720998950) (lf 221525) (lf 221525))))) (node (node (node (node (lf 9710085) (lf 209251) (lf 31972680746) (lf 9710085)) (node (lf 32392961709) (lf 7894512839983120) (lf 32392961709) (lf 32392961709)) (node (lf 31325522569) (lf 6556273498151980) (lf 31325522569) (lf 31325522569)) (node (lf 32275012782) (lf 29979867172) (lf 32275012782) (lf 32275012782))) (node (node (lf 28097979023) (lf 62992408) (lf 16793084132402) (lf 28097979023)) (node (lf 25684176535) (lf 11977603701784) (lf 25684176535) (lf 25684176535)) (node (lf 13040392777) (lf 6556823522405422) (lf 13040392777) (lf 13040392777)) (node (lf 9024343486091480) (lf 7330462296989704) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 7824008685366414) (lf 25817546806) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 21723960603692) (lf 6133646834028574) (lf 21723960603692) (lf 21723960603692)) (node (lf 102039) (lf 17482160576564) (lf 102039) (lf 102039)) (node (lf 34557248193) (lf 12939141600276) (lf 34557248193) (lf 34557248193))) (node (node (lf 10492234943715371) (lf 6766276462525456) (lf 10492234943715371) (lf 10492234943715371)) (node (lf 17070649) (lf 7895064474849310) (lf 17070649) (lf 17070649)) (node (lf 58981) (lf 8950875086690368) (lf 58981) (lf 58981)) (node (lf 210231) (lf 17616915689508) (lf 210231) (lf 210231)))) (node (node (node (lf 4758337233298133510) (lf 218023) (lf 17618526308394) (lf 4758337233298133510)) (node (lf 6767586187497616) (lf 8739899849088016) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 54106315) (lf 17477865596972) (lf 54106315) (lf 54106315)) (node (lf 34557254321) (lf 28374507562) (lf 34557254321) (lf 34557254321))) (node (node (lf 55652501) (lf 23129511976) (lf 8386962519522364) (lf 55652501)) (node (lf 16255315497) (lf 32252127256) (lf 16255315497) (lf 16255315497)) (node (lf 32401365705) (lf 8950048037044270) (lf 32401365705) (lf 32401365705)) (node (lf 67496685) (lf 7331424369671176) (lf 67496685) (lf 67496685))) (node (node (lf 6050564613) (lf 34140126266) (lf 6050564613) (lf 6050564613)) (node (lf 17062723127) (lf 7470927861274654) (lf 17062723127) (lf 17062723127)) (node (lf 65385173) (lf 6768205708162102) (lf 65385173) (lf 65385173)) (node (lf 216337) (lf 6697969839011860) (lf 216337) (lf 216337))) (node (node (lf 62218925) (lf 16515260764176) (lf 62218925) (lf 62218925)) (node (lf 13288409755824) (lf 8953894180286494) (lf 13288409755824) (lf 13288409755824)) (node (lf 27577895) (lf 16520375737416) (lf 27577895) (lf 27577895)) (node (lf 215361) (lf 13128742) (lf 215361) (lf 215361)))) (node (node (node (lf 73231) (lf 215423) (lf 8175442357940272) (lf 73231)) (node (lf 15718443571) (lf 6766277536267288) (lf 15718443571) (lf 15718443571)) (node (lf 62235341) (lf 8950597524426796) (lf 62235341) (lf 62235341)) (node (lf 13096848487663668) (lf 34415116338) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 24870465173) (lf 27425544236) (lf 9023992073611324) (lf 24870465173)) (node (lf 24878338713) (lf 8738526533284888) (lf 24878338713) (lf 24878338713)) (node (lf 109267) (lf 17074688159790) (lf 109267) (lf 109267)) (node (lf 34560925375) (lf 19069946894) (lf 34560925375) (lf 34560925375))) (node (node (lf 86569) (lf 30118821966) (lf 86569) (lf 86569)) (node (lf 25954186911) (lf 13765120649246) (lf 25954186911) (lf 25954186911)) (node (lf 6237280849675981850) (lf 16521176328246) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 198949) (lf 25248683044) (lf 198949) (lf 198949))) (node (node (lf 8468057615) (lf 7048850952969232) (lf 8468057615) (lf 8468057615)) (node (lf 53579973) (lf 7893828866436136) (lf 53579973) (lf 53579973)) (node (lf 33481396905) (lf 16522793238606) (lf 33481396905) (lf 33481396905)) (node (lf 215373) (lf 34393318438) (lf 215373) (lf 215373)))) (node (node (node (lf 4464137) (lf 27686640656) (lf 8601228238968880) (lf 4464137)) (node (lf 15717386773) (lf 7892864646271000) (lf 15717386773) (lf 15717386773)) (node (lf 32132931215) (lf 16522784325676) (lf 32132931215) (lf 32132931215)) (node (lf 6777925770117435480) (lf 15961199495176) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 49102491) (lf 63003694) (lf 49102491) (lf 49102491)) (node (lf 8471209515) (lf 8950594840072216) (lf 8471209515) (lf 8471209515)) (node (lf 45591) (lf 14594320924724) (lf 45591) (lf 45591)) (node (lf 67501793) (lf 8316450161850382) (lf 67501793) (lf 67501793))) (node (node (lf 14103628297) (lf 6554757911556112) (lf 14103628297) (lf 14103628297)) (node (lf 34275683999) (lf 7190414955148318) (lf 34275683999) (lf 34275683999)) (node (lf 48671) (lf 16520372067386) (lf 48671) (lf 48671)) (node (lf 210223) (lf 16791205077028) (lf 210223) (lf 210223))) (node (node (lf 6589012521) (lf 7893825645210640) (lf 6589012521) (lf 6589012521)) (node (lf 14112033289) (lf 16519562039336) (lf 14112033289) (lf 14112033289)) (node (lf 63298253) (lf 14525079779342) (lf 63298253) (lf 63298253)) (node (lf 217431) (lf 12668020744234) (lf 217431) (lf 217431))))) (node (node (node (node (lf 10228231) (lf 204137) (lf 16242520911914) (lf 10228231)) (node (lf 25950510737) (lf 7261743893483536) (lf 25950510737) (lf 25950510737)) (node (lf 8177645701663940) (lf 7471067179277356) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34557255405) (lf 28366102566) (lf 34557255405) (lf 34557255405))) (node (node (lf 28097979017) (lf 23126890526) (lf 17623358165042) (lf 28097979017)) (node (lf 33065889430) (lf 7189589516114968) (lf 33065889430) (lf 33065889430)) (node (lf 11828556983734288) (lf 8949360842271790) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 9024343214502072) (lf 14311925769224) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 17055249) (lf 30112530486) (lf 17055249) (lf 17055249)) (node (lf 96955) (lf 7470652983365662) (lf 96955) (lf 96955)) (node (lf 25473621) (lf 17070110579764) (lf 25473621) (lf 25473621)) (node (lf 203659) (lf 8315626333429780) (lf 203659) (lf 203659))) (node (node (lf 6588487205) (lf 7469963909544976) (lf 6588487205) (lf 6588487205)) (node (lf 33849913) (lf 16520096290846) (lf 33849913) (lf 33849913)) (node (lf 12463115993663554) (lf 8951012525644864) (lf 12463115993663554) (lf 12463115993663554)) (node (lf 219447) (lf 15968178829348) (lf 219447) (lf 219447)))) (node (node (node (lf 27022140041) (lf 213369) (lf 17623895037994) (lf 27022140041)) (node (lf 8457467243090064) (lf 16522776985616) (lf 8457467243090064) (lf 8457467243090064)) (node (lf 5984586550283113540) (lf 7049679344792620) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32407659185) (lf 32804497450) (lf 32407659185) (lf 32407659185))) (node (node (lf 14429715) (lf 25008567336) (lf 8387374836385852) (lf 14429715)) (node (lf 16257413685) (lf 7471614250740760) (lf 16257413685) (lf 16257413685)) (node (lf 32405562057) (lf 7895341500241966) (lf 32405562057) (lf 32405562057)) (node (lf 34425399532) (lf 8177086256685064) (lf 34425399532) (lf 34425399532))) (node (node (lf 10277415978813956) (lf 28504533056) (lf 10277415978813956) (lf 10277415978813956)) (node (lf 8471211567) (lf 8948671500015646) (lf 8471211567) (lf 8471211567)) (node (lf 59093657) (lf 7050093003833398) (lf 59093657) (lf 59093657)) (node (lf 214297) (lf 11029540) (lf 214297) (lf 214297))) (node (node (lf 6589011471) (lf 6415394811697168) (lf 6589011471) (lf 6589011471)) (node (lf 17618139967664) (lf 7893279110618152) (lf 17618139967664) (lf 17618139967664)) (node (lf 119401) (lf 8741144315871304) (lf 119401) (lf 119401)) (node (lf 200005) (lf 23635451942) (lf 200005) (lf 200005)))) (node (node (node (lf 10615537167) (lf 58769475) (lf 6697973597108272) (lf 10615537167)) (node (lf 7126927893) (lf 7469964983286808) (lf 7126927893) (lf 7126927893)) (node (lf 10892383815) (lf 16520099960876) (lf 10892383815) (lf 10892383815)) (node (lf 126583) (lf 17620555333692) (lf 126583) (lf 126583))) (node (node (lf 29173822089) (lf 63002668) (lf 29173822089) (lf 29173822089)) (node (lf 33470902953) (lf 7261195211407384) (lf 33470902953) (lf 33470902953)) (node (lf 6128138514200037396) (lf 15417615608884) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 9024756340350174) (lf 12663457338382) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 14103629349) (lf 63023188) (lf 14103629349) (lf 14103629349)) (node (lf 34276212407) (lf 17063668115486) (lf 34276212407) (lf 34276212407)) (node (lf 128723) (lf 17487007120438) (lf 128723) (lf 128723)) (node (lf 207141) (lf 31972676644) (lf 207141) (lf 207141))) (node (node (lf 5444222897855681550) (lf 8737700825816080) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 20746823) (lf 8949634914874408) (lf 20746823) (lf 20746823)) (node (lf 33347178664) (lf 8741145926484052) (lf 33347178664) (lf 33347178664)) (node (lf 215375) (lf 17616915689510) (lf 215375) (lf 215375)))) (node (node (node (lf 21242383) (lf 33323806736) (lf 14318368223282) (lf 21242383)) (node (lf 5552520258781464596) (lf 6133920906631192) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 8389164252632262) (lf 17487004498988) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6777925770114281528) (lf 12662652029960) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 96917) (lf 48788532) (lf 96917) (lf 96917)) (node (lf 5660817894048289818) (lf 8950869717981208) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 6165082517612825622) (lf 17480549957684) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34560926433) (lf 12114504730644) (lf 34560926433) (lf 34560926433))) (node (node (lf 31321318057) (lf 7258445358575632) (lf 31321318057) (lf 31321318057)) (node (lf 8950050334534814) (lf 16517680362526) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 114335) (lf 8741142436823098) (lf 114335) (lf 114335)) (node (lf 219439) (lf 25517646884) (lf 219439) (lf 219439))) (node (node (lf 6589010449) (lf 6768200607888400) (lf 6589010449) (lf 6589010449)) (node (lf 5912387943877872648) (lf 8950871865464872) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 122479) (lf 14523470733332) (lf 122479) (lf 122479)) (node (lf 218459) (lf 14317294477354) (lf 218459) (lf 218459)))))) (node (node (node (node (node (lf 5637) (lf 217441) (lf 17615841943594) (lf 5637)) (node (lf 8737018385) (lf 16517676692496) (lf 8737018385) (lf 8737018385)) (node (lf 31327621831) (lf 16522783277096) (lf 31327621831) (lf 31327621831)) (node (lf 12886153763527726) (lf 55331876) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 21258769) (lf 39872536) (lf 15968178829362) (lf 21258769)) (node (lf 7395364375) (lf 7189452077160472) (lf 7395364375) (lf 7395364375)) (node (lf 107089) (lf 13767268132910) (lf 107089) (lf 107089)) (node (lf 34559355625) (lf 12112894120968) (lf 34559355625) (lf 34559355625))) (node (node (lf 5155429569463331854) (lf 55617588) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33603810970) (lf 8740313239693336) (lf 33603810970) (lf 33603810970)) (node (lf 111255) (lf 17069305270324) (lf 111255) (lf 111255)) (node (lf 67498689) (lf 14313536374804) (lf 67498689) (lf 67498689))) (node (node (lf 31184736904) (lf 8947295231422480) (lf 31184736904) (lf 31184736904)) (node (lf 8740698673) (lf 7261196016713758) (lf 8740698673) (lf 8740698673)) (node (lf 17622443339984) (lf 7895069038252096) (lf 17622443339984) (lf 17622443339984)) (node (lf 202035) (lf 34393318436) (lf 202035) (lf 202035)))) (node (node (node (lf 9804456457) (lf 203117) (lf 16243057784874) (lf 9804456457)) (node (lf 25950509713) (lf 8950593766330384) (lf 25950509713) (lf 25950509713)) (node (lf 8177645701662856) (lf 13766999697452) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32409244337) (lf 29976715306) (lf 32409244337) (lf 32409244337))) (node (node (lf 11415071251) (lf 25811255326) (lf 8597930777802808) (lf 11415071251)) (node (lf 7664855593) (lf 12527360043032) (lf 7664855593) (lf 7664855593)) (node (lf 30253883081) (lf 8738529486074926) (lf 30253883081) (lf 30253883081)) (node (lf 66975419) (lf 9019861925654536) (lf 66975419) (lf 66975419))) (node (node (lf 25461273) (lf 26892341306) (lf 25461273) (lf 25461273)) (node (lf 97855) (lf 6133921711937566) (lf 97855) (lf 97855)) (node (lf 31769177) (lf 17483234322484) (lf 31769177) (lf 31769177)) (node (lf 218023) (lf 16787446981652) (lf 218023) (lf 218023))) (node (node (lf 14645746219) (lf 6415119933788176) (lf 14645746219) (lf 14645746219)) (node (lf 34544647869) (lf 8740314044999710) (lf 34544647869) (lf 34544647869)) (node (lf 28625477) (lf 16522789568576) (lf 28625477) (lf 28625477)) (node (lf 215355) (lf 16243326221348) (lf 215355) (lf 215355)))) (node (node (node (lf 26887663753) (lf 221561) (lf 13080339178544) (lf 26887663753)) (node (lf 10770410850248210) (lf 8953892301238288) (lf 10770410850248210) (lf 10770410850248210)) (node (lf 11688645606021700) (lf 8738529217639468) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 9023792653377712) (lf 14525357128752) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 48053911) (lf 34135407656) (lf 9021518172430396) (lf 48053911)) (node (lf 16257413673) (lf 6768201681630232) (lf 16257413673) (lf 16257413673)) (node (lf 7895689420968080) (lf 8951010109725742) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 130687) (lf 9023160460562440) (lf 130687) (lf 130687))) (node (node (lf 7394316839) (lf 34141699136) (lf 7394316839) (lf 7394316839)) (node (lf 17062196767) (lf 7048852832017438) (lf 17062196767) (lf 17062196767)) (node (lf 47699) (lf 8738942876680246) (lf 47699) (lf 47699)) (node (lf 213279) (lf 27938278436) (lf 213279) (lf 213279))) (node (node (lf 14911036943) (lf 7893138450438160) (lf 14911036943) (lf 14911036943)) (node (lf 11428729413) (lf 14041341782056) (lf 11428729413) (lf 11428729413)) (node (lf 12673603213496360) (lf 7895895282591820) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 202055) (lf 17615841943590) (lf 202055) (lf 202055)))) (node (node (node (lf 27829026447) (lf 11839094937616) (lf 8386823469955120) (lf 27829026447)) (node (lf 15719494197) (lf 6133646028722200) (lf 15719494197) (lf 15719494197)) (node (lf 6020121941324106766) (lf 16520368397356) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 65400503) (lf 7328125834763272) (lf 65400503) (lf 65400503))) (node (node (lf 14868143221896) (lf 25010140206) (lf 14868143221896) (lf 14868143221896)) (node (lf 17068248624280) (lf 8950045084254232) (lf 17068248624280) (lf 17068248624280)) (node (lf 16796599297220) (lf 14181197182004) (lf 16796599297220) (lf 16796599297220)) (node (lf 131713) (lf 12663457342478) (lf 131713) (lf 131713))) (node (node (lf 14107824679) (lf 65134712) (lf 14107824679) (lf 14107824679)) (node (lf 25684700831) (lf 7471615056047134) (lf 25684700831) (lf 25684700831)) (node (lf 17209720673434) (lf 16518493012026) (lf 17209720673434) (lf 17209720673434)) (node (lf 204071) (lf 12942899699748) (lf 204071) (lf 204071))) (node (node (lf 32124526223) (lf 14038120556560) (lf 32124526223) (lf 32124526223)) (node (lf 54104263) (lf 7894516061208616) (lf 54104263) (lf 54104263)) (node (lf 28087851) (lf 17487018130528) (lf 28087851) (lf 28087851)) (node (lf 212309) (lf 16243057784870) (lf 212309) (lf 212309))))) (node (node (node (node (lf 9082105902926852) (lf 200035) (lf 27938284586) (lf 9082105902926852)) (node (lf 10700453749739536) (lf 7190825392963600) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 28104297097) (lf 17487003450408) (lf 28104297097) (lf 28104297097)) (node (lf 34288279215) (lf 29976715300) (lf 34288279215) (lf 34288279215))) (node (node (lf 54862479) (lf 26883428376) (lf 17617452562482) (lf 54862479)) (node (lf 5588619561984091158) (lf 16515799734296) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 13040393801) (lf 32257894446) (lf 13040393801) (lf 13040393801)) (node (lf 33484550841) (lf 17610473231368) (lf 33484550841) (lf 33484550841))) (node (node (lf 15281266963606) (lf 65073204) (lf 15281266963606) (lf 15281266963606)) (node (lf 8740173357) (lf 8952244107526168) (lf 8740173357) (lf 8740173357)) (node (lf 114375) (lf 15420568410164) (lf 114375) (lf 114375)) (node (lf 34559353569) (lf 19877350420) (lf 34559353569) (lf 34559353569))) (node (node (lf 7930664459) (lf 10877018323984) (lf 7930664459) (lf 7930664459)) (node (lf 17331158585) (lf 8738939655454750) (lf 17331158585) (lf 17331158585)) (node (lf 17622443339984) (lf 7895343916161088) (lf 17622443339984) (lf 17622443339984)) (node (lf 214325) (lf 15967641956388) (lf 214325) (lf 214325)))) (node (node (node (lf 4758336132710927364) (lf 203119) (lf 15968447265834) (lf 4758336132710927364)) (node (lf 32397157033) (lf 8950868644239376) (lf 32397157033) (lf 32397157033)) (node (lf 20223499) (lf 15416273430572) (lf 20223499) (lf 20223499)) (node (lf 32408720081) (lf 29979867178) (lf 32408720081) (lf 32408720081))) (node (node (lf 9716666117399556) (lf 62995486) (lf 7331431348993084) (lf 9716666117399556)) (node (lf 8739122713) (lf 14039194298392) (lf 8739122713) (lf 8739122713)) (node (lf 30253883025) (lf 7894516866514990) (lf 30253883025) (lf 30253883025)) (node (lf 65923821) (lf 8316449356544008) (lf 65923821) (lf 65923821))) (node (node (lf 19804110994456) (lf 30113579066) (lf 19804110994456) (lf 19804110994456)) (node (lf 17062723131) (lf 7048715393062942) (lf 17062723131) (lf 17062723131)) (node (lf 31765017) (lf 33348972596) (lf 31765017) (lf 31765017)) (node (lf 206089) (lf 7331013663420436) (lf 206089) (lf 206089))) (node (node (lf 14645746213) (lf 7259544870211600) (lf 14645746213) (lf 14645746213)) (node (lf 25953661617) (lf 8952244912832542) (lf 25953661617) (lf 25953661617)) (node (lf 26511909) (lf 17487009741888) (lf 26511909) (lf 26511909)) (node (lf 209815) (lf 17623895037988) (lf 209815) (lf 209815)))) (node (node (node (lf 105105) (lf 210303) (lf 17615841944624) (lf 105105)) (node (lf 8202250803) (lf 10878092065816) (lf 8202250803) (lf 8202250803)) (node (lf 53843653) (lf 7895066353897516) (lf 53843653) (lf 53843653)) (node (lf 16271074901) (lf 17622162800688) (lf 16271074901) (lf 16271074901))) (node (node (lf 14955029) (lf 25009615916) (lf 8390123615475772) (lf 14955029)) (node (lf 25952612009) (lf 7471889128649752) (lf 25952612009) (lf 25952612009)) (node (lf 8459670569193616) (lf 16522784849966) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 6886012574026480702) (lf 12113699424270) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 10351220965264902) (lf 30118297676) (lf 10351220965264902) (lf 10351220965264902)) (node (lf 17062190623) (lf 8948808938970142) (lf 17062190623) (lf 17062190623)) (node (lf 63059) (lf 7895342573983798) (lf 63059) (lf 63059)) (node (lf 198945) (lf 23634924580) (lf 198945) (lf 198945))) (node (node (lf 8468059663) (lf 11976529959952) (lf 8468059663) (lf 8468059663)) (node (lf 28642218693) (lf 17477328726056) (lf 28642218693) (lf 28642218693)) (node (lf 33483510473) (lf 17074696024140) (lf 33483510473) (lf 33483510473)) (node (lf 216393) (lf 27938284582) (lf 216393) (lf 216393)))) (node (node (node (lf 14179607584911) (lf 25002275856) (lf 8317004481071152) (lf 14179607584911)) (node (lf 8201194005) (lf 7189177199251480) (lf 8201194005) (lf 8201194005)) (node (lf 32132931275) (lf 16521173706796) (lf 32132931275) (lf 32132931275)) (node (lf 17345867369) (lf 12112894117896) (lf 17345867369) (lf 17345867369))) (node (node (lf 15480331) (lf 27694505006) (lf 15480331) (lf 15480331)) (node (lf 8471737907) (lf 7895063669542936) (lf 8471737907) (lf 8471737907)) (node (lf 48729) (lf 13769684058164) (lf 48729) (lf 48729)) (node (lf 17345856065) (lf 6909075267811342) (lf 17345856065) (lf 17345856065))) (node (node (lf 14105727525) (lf 5921439209238544) (lf 14105727525) (lf 14105727525)) (node (lf 34275686047) (lf 8949358694788126) (lf 34275686047) (lf 34275686047)) (node (lf 49759) (lf 7895343110854714) (lf 49759) (lf 49759)) (node (lf 203051) (lf 15966568210468) (lf 203051) (lf 203051))) (node (node (lf 31990046350) (lf 17061789067280) (lf 31990046350) (lf 31990046350)) (node (lf 14112034313) (lf 7191378370007080) (lf 14112034313) (lf 14112034313)) (node (lf 12814616116631596) (lf 28355613704) (lf 12814616116631596) (lf 12814616116631596)) (node (lf 210263) (lf 15970863194150) (lf 210263) (lf 210263))))) (node (node (node (node (lf 18098693) (lf 199017) (lf 32779559978) (lf 18098693)) (node (lf 25950510761) (lf 16518482001936) (lf 25950510761) (lf 25950510761)) (node (lf 31329723081) (lf 7048854711065644) (lf 31329723081) (lf 31329723081)) (node (lf 17487022103726) (lf 32804497444) (lf 17487022103726) (lf 17487022103726))) (node (node (lf 46473865) (lf 33325903896) (lf 17617720998962) (lf 46473865)) (node (lf 33201943223) (lf 6415533324393496) (lf 33201943223) (lf 33201943223)) (node (lf 10891858449) (lf 6767929756511278) (lf 10891858449) (lf 10891858449)) (node (lf 9024343486091448) (lf 8174887233413128) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 8139281) (lf 26891292726) (lf 8139281) (lf 8139281)) (node (lf 50690747) (lf 11566092144670) (lf 50690747) (lf 50690747)) (node (lf 126615) (lf 14596199980084) (lf 126615) (lf 126615)) (node (lf 9059871722946752) (lf 16237689066516) (lf 9059871722946752) (lf 9059871722946752))) (node (node (lf 10492233332577802) (lf 7047751441333264) (lf 10492233332577802) (lf 10492233332577802)) (node (lf 17070641) (lf 16519559417886) (lf 17070641) (lf 17070641)) (node (lf 54887) (lf 7473268886903872) (lf 54887) (lf 54887)) (node (lf 213303) (lf 13081949796388) (lf 213303) (lf 213303)))) (node (node (node (lf 4758337233298133508) (lf 205173) (lf 16795500060714) (lf 4758337233298133508)) (node (lf 8457467243092136) (lf 8951006083193872) (lf 8457467243092136) (lf 8457467243092136)) (node (lf 105037) (lf 6556823253969964) (lf 105037) (lf 105037)) (node (lf 32408707761) (lf 31193878570) (lf 32408707761) (lf 32408707761))) (node (node (lf 77335) (lf 23397948456) (lf 9020281221839932) (lf 77335)) (node (lf 16255315481) (lf 17062862809112) (lf 16255315481) (lf 16255315481)) (node (lf 32405562061) (lf 7895066622332974) (lf 32405562061) (lf 32405562061)) (node (lf 67496637) (lf 7331836686534664) (lf 67496637) (lf 67496637))) (node (node (lf 13567808037) (lf 26893914176) (lf 13567808037) (lf 13567808037)) (node (lf 8740691487) (lf 7893140329486366) (lf 8740691487) (lf 8740691487)) (node (lf 56994457) (lf 7894105623393334) (lf 56994457) (lf 56994457)) (node (lf 205077) (lf 8597925945964564) (lf 205077) (lf 205077))) (node (node (lf 31724757165) (lf 8948394743058448) (lf 31724757165) (lf 31724757165)) (node (lf 9020487664496816) (lf 6415535471877160) (lf 9020487664496816) (lf 9020487664496816)) (node (lf 29150759) (lf 7895894745720904) (lf 29150759) (lf 29150759)) (node (lf 219457) (lf 24710763558) (lf 219457) (lf 219457)))) (node (node (node (lf 6316368399) (lf 217471) (lf 8316179847344176) (lf 6316368399)) (node (lf 8201201189) (lf 7047752515075096) (lf 8201201189) (lf 8201201189)) (node (lf 62233285) (lf 7262022529488940) (lf 62233285) (lf 62233285)) (node (lf 13096641922902068) (lf 14527776202812) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 24870465161) (lf 27693980716) (lf 9023168513626180) (lf 24870465161)) (node (lf 33468804777) (lf 8949632767390744) (lf 33468804777) (lf 33468804777)) (node (lf 109141) (lf 17487005023278) (lf 109141) (lf 109141)) (node (lf 34291445439) (lf 12113699425294) (lf 34291445439) (lf 34291445439))) (node (node (lf 6587436581) (lf 63020110) (lf 6587436581) (lf 6587436581)) (node (lf 34276212411) (lf 14039999604766) (lf 34276212411) (lf 34276212411)) (node (lf 128735) (lf 16522786947126) (lf 128735) (lf 128735)) (node (lf 199973) (lf 27938280484) (lf 199973) (lf 199973))) (node (node (lf 14914706983) (lf 7189588442373136) (lf 14914706983) (lf 14914706983)) (node (lf 55677125) (lf 8949360036965416) (lf 55677125) (lf 55677125)) (node (lf 33349030600) (lf 17074696548430) (lf 33349030600) (lf 33349030600)) (node (lf 216397) (lf 12943973445670) (lf 216397) (lf 216397)))) (node (node (node (lf 6581132809) (lf 28491950096) (lf 9023990462998576) (lf 6581132809)) (node (lf 5550549658663143444) (lf 16515262861336) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 27836386959) (lf 8741140557774892) (lf 27836386959) (lf 27836386959)) (node (lf 6777925770117435448) (lf 17610473228296) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 79509) (lf 33331671086) (lf 79509) (lf 79509)) (node (lf 5658706694147429402) (lf 7895338547451928) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 60999) (lf 15418957791284) (lf 60999) (lf 60999)) (node (lf 67501761) (lf 8386818906552334) (lf 67501761) (lf 67501761))) (node (node (lf 14107828777) (lf 6765864145661968) (lf 14107828777) (lf 14107828777)) (node (lf 34275679903) (lf 7260783699850270) (lf 34275679903) (lf 34275679903)) (node (lf 115423) (lf 7895892866672698) (lf 115423) (lf 115423)) (node (lf 213295) (lf 17615841943588) (lf 213295) (lf 213295))) (node (node (lf 8737021485) (lf 16517139819536) (lf 8737021485) (lf 8737021485)) (node (lf 14114132489) (lf 8950596987555880) (lf 14114132489) (lf 14114132489)) (node (lf 63298221) (lf 15349713500174) (lf 63298221) (lf 63298221)) (node (lf 218455) (lf 12942899699754) (lf 218455) (lf 218455))))) (node (node (node (node (lf 10231303) (lf 207209) (lf 13081949796394) (lf 10231303)) (node (lf 32397157039) (lf 7472850127589392) (lf 32397157039) (lf 32397157039)) (node (lf 7614145052117128) (lf 7893279647489068) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32409246417) (lf 28369254438) (lf 32409246417) (lf 32409246417))) (node (node (lf 14317311564936) (lf 23395327006) (lf 17624968783922) (lf 14317311564936)) (node (lf 16930540973718) (lf 7893276963134488) (lf 16930540973718) (lf 16930540973718)) (node (lf 28105874121) (lf 6768204634420270) (lf 28105874121) (lf 28105874121)) (node (lf 128635) (lf 15961199502344) (lf 128635) (lf 128635))) (node (node (lf 25443857) (lf 63007798) (lf 25443857) (lf 25443857)) (node (lf 50690733) (lf 7892865451577374) (lf 50690733) (lf 50690733)) (node (lf 23374409) (lf 17482429013044) (lf 23374409) (lf 23374409)) (node (lf 206083) (lf 12664262648852) (lf 206083) (lf 206083))) (node (node (lf 8200149547) (lf 7892176377756688) (lf 8200149547) (lf 8200149547)) (node (lf 33849905) (lf 7895476791712798) (lf 33849905) (lf 33849905)) (node (lf 28627557) (lf 7895893671979072) (lf 28627557) (lf 28627557)) (node (lf 220471) (lf 16243057784868) (lf 220471) (lf 220471)))) (node (node (node (lf 27022144137) (lf 214393) (lf 17624163474474) (lf 27022144137)) (node (lf 8457467242565776) (lf 8741136799678480) (lf 8457467242565776) (lf 8457467242565776)) (node (lf 11687544482993220) (lf 7190416834196524) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 34557239985) (lf 34415116330) (lf 34557239985) (lf 34557239985))) (node (node (lf 14433815) (lf 25813876776) (lf 9020693538703420) (lf 14433815)) (node (lf 7664325145) (lf 7893826718952472) (lf 7664325145) (lf 7664325145)) (node (lf 30253879953) (lf 16520100485166) (lf 30253879953) (lf 30253879953)) (node (lf 34425399484) (lf 8317823746088968) (lf 34425399484) (lf 34425399484))) (node (node (lf 10280715588489253) (lf 30115151936) (lf 10280715588489253) (lf 10280715588489253)) (node (lf 8471211551) (lf 11978409008158) (lf 8471211551) (lf 8471211551)) (node (lf 65385161) (lf 7190830493237302) (lf 65385161) (lf 65385161)) (node (lf 217369) (lf 23634922532) (lf 217369) (lf 217369))) (node (node (lf 14911036971) (lf 6556132301101072) (lf 14911036971) (lf 14911036971)) (node (lf 17618139443376) (lf 16516072365096) (lf 17618139443376) (lf 17618139443376)) (node (lf 16267922985) (lf 8952250549977160) (lf 16267922985) (lf 16267922985)) (node (lf 202053) (lf 12668020744230) (lf 202053) (lf 202053)))) (node (node (node (lf 4866635141830415366) (lf 20438855696) (lf 6909079831214128) (lf 4866635141830415366)) (node (lf 15717393957) (lf 7892177451498520) (lf 15717393957) (lf 15717393957)) (node (lf 14919441991) (lf 8739766168229932) (lf 14919441991) (lf 14919441991)) (node (lf 33354359) (lf 17617452580412) (lf 33354359) (lf 33354359))) (node (node (lf 12664958429320) (lf 33331146796) (lf 12664958429320) (lf 12664958429320)) (node (lf 33470902937) (lf 7472301445513240) (lf 33470902937) (lf 33470902937)) (node (lf 6128983214411523092) (lf 32259992628) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 9024756340341950) (lf 12938336293902) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 7663276583) (lf 34146942036) (lf 7663276583) (lf 7663276583)) (node (lf 25954180767) (lf 17475986548766) (lf 25954180767) (lf 25954180767)) (node (lf 108187) (lf 8953897401511990) (lf 108187) (lf 108187)) (node (lf 208165) (lf 32779555876) (lf 208165) (lf 208165))) (node (node (lf 5444222897855679502) (lf 8948807059921936) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 27038279) (lf 7050091124785192) (lf 27038279) (lf 27038279)) (node (lf 17074703667368) (lf 8952252160589908) (lf 17074703667368) (lf 17074703667368)) (node (lf 216399) (lf 13081949796390) (lf 216399) (lf 216399)))) (node (node (node (lf 10884489743) (lf 34129116176) (lf 16242520911922) (lf 10884489743)) (node (lf 93751) (lf 11840164747288) (lf 93751) (lf 93751)) (node (lf 7825252091006094) (lf 8953896059334700) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 6777925769845846072) (lf 12937530985480) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 49362068) (lf 50364468) (lf 49362068) (lf 49362068)) (node (lf 25550747290) (lf 7895475986406424) (lf 25550747290) (lf 25550747290)) (node (lf 111315) (lf 14045636759604) (lf 111315) (lf 111315)) (node (lf 34560926401) (lf 19877349396) (lf 34560926401) (lf 34560926401))) (node (node (lf 31319216777) (lf 7469551592681488) (lf 31319216777) (lf 31319216777)) (node (lf 8950050334530718) (lf 8738527338591262) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 115297) (lf 8952248670928954) (lf 115297) (lf 115297)) (node (lf 198961) (lf 27938284580) (lf 198961) (lf 198961))) (node (node (lf 8737021457) (lf 7049675586696208) (lf 8737021457) (lf 8737021457)) (node (lf 5912387943877871624) (lf 7895478133890088) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 17074789935) (lf 28358763540) (lf 17074789935) (lf 17074789935)) (node (lf 207763) (lf 15966568210474) (lf 207763) (lf 207763)))))) (node (node (node (node (node (lf 34309) (lf 218465) (lf 24710767658) (lf 34309)) (node (lf 5478632320136138768) (lf 8738525459543056) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 28104298121) (lf 8741140020903976) (lf 28104298121) (lf 28104298121)) (node (lf 34288819919) (lf 55333924) (lf 34288819919) (lf 34288819919))) (node (node (lf 9575653213215752) (lf 24467500056) (lf 16243057784882) (lf 9575653213215752)) (node (lf 15986353703) (lf 7259820821862424) (lf 15986353703) (lf 15986353703)) (node (lf 10892384841) (lf 14042147088430) (lf 10892384841) (lf 10892384841)) (node (lf 34559355577) (lf 18266739720) (lf 34559355577) (lf 34559355577))) (node (node (lf 25677346447) (lf 58769460) (lf 25677346447) (lf 25677346447)) (node (lf 33604335258) (lf 8951419473799192) (lf 33604335258) (lf 33604335258)) (node (lf 108231) (lf 17481623703604) (lf 108231) (lf 108231)) (node (lf 67494625) (lf 16237689063444) (lf 67494625) (lf 67494625))) (node (node (lf 31186834056) (lf 5921851526102032) (lf 31186834056) (lf 31186834056)) (node (lf 17071677) (lf 7472302250819614) (lf 17071677) (lf 17071677)) (node (lf 30257295568) (lf 16519568330816) (lf 30257295568) (lf 30257295568)) (node (lf 205107) (lf 12943973445668) (lf 205107) (lf 205107)))) (node (node (node (lf 9808650761) (lf 209261) (lf 16380497262634) (lf 9808650761)) (node (lf 32397157037) (lf 7895337473710096) (lf 32397157037) (lf 32397157037)) (node (lf 104011) (lf 14041878652972) (lf 104011) (lf 104011)) (node (lf 34557255345) (lf 55338026) (lf 34557255345) (lf 34557255345))) (node (node (lf 11422411283) (lf 26885001246) (lf 9020143246014520) (lf 11422411283)) (node (lf 7664855577) (lf 12802238998552) (lf 7664855577) (lf 7664855577)) (node (lf 32401366729) (lf 8949635720180782) (lf 32401366729) (lf 32401366729)) (node (lf 67499765) (lf 6909074462504968) (lf 67499765) (lf 67499765))) (node (node (lf 25461265) (lf 27429214266) (lf 25461265) (lf 25461265)) (node (lf 8740697655) (lf 11840970053662) (lf 8740697655) (lf 8740697655)) (node (lf 25473561) (lf 32271024180) (lf 25473561) (lf 25473561)) (node (lf 220075) (lf 17612083848212) (lf 220075) (lf 220075))) (node (node (lf 8200149541) (lf 6555857423192080) (lf 8200149541) (lf 8200149541)) (node (lf 25954185905) (lf 8951420279105566) (lf 25954185905) (lf 25954185905)) (node (lf 28625445) (lf 8741143242129472) (lf 28625445) (lf 28625445)) (node (lf 217403) (lf 15970863194148) (lf 217403) (lf 217403)))) (node (node (node (lf 13766483845257) (lf 199555) (lf 15966568211504) (lf 13766483845257)) (node (lf 10774259678341171) (lf 5921852599843864) (lf 10774259678341171) (lf 10774259678341171)) (node (lf 28105348805) (lf 7191378906877996) (lf 28105348805) (lf 28105348805)) (node (lf 9023792384942256) (lf 15971284734000) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 24469123223) (lf 23398997036) (lf 8319479992864828) (lf 24469123223)) (node (lf 16257413657) (lf 7049676660438040) (lf 16257413657) (lf 16257413657)) (node (lf 8458639374389392) (lf 7895891256059950) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 17347436095) (lf 10189554591758) (lf 17347436095) (lf 17347436095))) (node (node (lf 7392742919) (lf 30117249096) (lf 7392742919) (lf 7392742919)) (node (lf 8470158879) (lf 7893277768440862) (lf 8470158879) (lf 8470158879)) (node (lf 47691) (lf 8950049110786102) (lf 47691) (lf 47691)) (node (lf 215327) (lf 31165795364) (lf 215327) (lf 215327))) (node (node (lf 8468059687) (lf 16515797637136) (lf 8468059687) (lf 8468059687)) (node (lf 5840188786643076100) (lf 15415736559656) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 6489412817325690920) (lf 16522792714316) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 211273) (lf 24710767654) (lf 211273) (lf 211273)))) (node (node (node (lf 23395377295) (lf 23391656976) (lf 8597929704060976) (lf 23395377295)) (node (lf 7664323093) (lf 11565286838296) (lf 7664323093) (lf 7664323093)) (node (lf 6020685853485732878) (lf 8739903607184428) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 66973367) (lf 7328538151626760) (lf 66973367) (lf 66973367))) (node (node (lf 14868143220872) (lf 25815449646) (lf 14868143220872) (lf 14868143220872)) (node (lf 17067308306584) (lf 7191376222523416) (lf 17067308306584) (lf 17067308306584)) (node (lf 14872050501780) (lf 15418152481844) (lf 14872050501780) (lf 14872050501780)) (node (lf 17347441249) (lf 13075775775758) (lf 17347441249) (lf 17347441249))) (node (node (lf 14103629321) (lf 66707582) (lf 14103629321) (lf 14103629321)) (node (lf 34275686071) (lf 7893827524258846) (lf 34275686071) (lf 34275686071)) (node (lf 25475669) (lf 8950049647657018) (lf 25475669) (lf 25475669)) (node (lf 208167) (lf 13080339177508) (lf 208167) (lf 208167))) (node (node (lf 32128196239) (lf 14175560034320) (lf 32128196239) (lf 32128196239)) (node (lf 102985) (lf 16518488293416) (lf 102985) (lf 102985)) (node (lf 121453) (lf 8953903038656608) (lf 121453) (lf 121453)) (node (lf 217429) (lf 16380497262630) (lf 217429) (lf 217429))))) (node (node (node (node (lf 9703941) (lf 202083) (lf 31165801514) (lf 9703941)) (node (lf 23802501801) (lf 7261194137665552) (lf 23802501801) (lf 23802501801)) (node (lf 31329718981) (lf 11980288056364) (lf 31329718981) (lf 31329718981)) (node (lf 34154340046) (lf 55338020) (lf 34154340046) (lf 34154340046))) (node (node (lf 23794622089) (lf 27688737816) (lf 15968447265842) (lf 23794622089)) (node (lf 5588619561984085014) (lf 8737564460603416) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 10892382737) (lf 17065815599150) (lf 10892382737) (lf 10892382737)) (node (lf 34559349433) (lf 12112894648328) (lf 34559349433) (lf 34559349433))) (node (node (lf 15281266963598) (lf 66649140) (lf 15281266963598) (lf 15281266963598)) (node (lf 8202775085) (lf 17074682392600) (lf 8202775085) (lf 8202775085)) (node (lf 114327) (lf 32265771060) (lf 114327) (lf 114327)) (node (lf 34559353537) (lf 12114504733716) (lf 34559353537) (lf 34559353537))) (node (node (lf 14376786475) (lf 6414432739015696) (lf 14376786475) (lf 14376786475)) (node (lf 17071665) (lf 8950045889560606) (lf 17071665) (lf 17071665)) (node (lf 52837) (lf 16520105203776) (lf 52837) (lf 52837)) (node (lf 219445) (lf 16242520911908) (lf 219445) (lf 219445)))) (node (node (node (lf 4758337232222555140) (lf 205711) (lf 16243326221354) (lf 4758337232222555140)) (node (lf 32392958609) (lf 7895474912664592) (lf 32392958609) (lf 32392958609)) (node (lf 20747787) (lf 32257370156) (lf 20747787) (lf 20747787)) (node (lf 32408720049) (lf 28369779754) (lf 32408720049) (lf 32408720049))) (node (node (lf 9716666118187524) (lf 33327476766) (lf 8175856285416508) (lf 9716666118187524)) (node (lf 16257413687) (lf 14588952209432) (lf 16257413687) (lf 16257413687)) (node (lf 32401366673) (lf 16518489866286) (lf 32401366673) (lf 32401366673)) (node (lf 65923773) (lf 8386818101245960) (lf 65923773) (lf 65923773))) (node (node (lf 19804110994448) (lf 63009850) (lf 19804110994448) (lf 19804110994448)) (node (lf 8740695599) (lf 7189452882466846) (lf 8740695599) (lf 8740695599)) (node (lf 59093717) (lf 34154282036) (lf 59093717) (lf 59093717)) (node (lf 208137) (lf 8597651068055572) (lf 208137) (lf 208137))) (node (node (lf 49636013) (lf 7470651104317456) (lf 49636013) (lf 49636013)) (node (lf 34544646833) (lf 17074683965470) (lf 34544646833) (lf 34544646833)) (node (lf 29151847) (lf 16520107300936) (lf 29151847) (lf 29151847)) (node (lf 211265) (lf 17624968783908) (lf 211265) (lf 211265)))) (node (node (node (lf 105133) (lf 211867) (lf 6627329974497328) (lf 105133)) (node (lf 7664330277) (lf 6414433812757528) (lf 7664330277) (lf 7664330277)) (node (lf 62233291) (lf 16519563087916) (lf 62233291) (lf 62233291)) (node (lf 16271067733) (lf 28374507570) (lf 16271067733) (lf 16271067733))) (node (node (lf 14955017) (lf 25814925356) (lf 9023442317793340) (lf 14955017)) (node (lf 25952611993) (lf 7894101596861464) (lf 25952611993) (lf 25952611993)) (node (lf 108115) (lf 8741140826210350) (lf 108115) (lf 108115)) (node (lf 6886012573489609790) (lf 12938336290830) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 10351222039006726) (lf 63019084) (lf 10351222039006726) (lf 10351222039006726)) (node (lf 25954186935) (lf 12803044304926) (lf 25954186935) (lf 25954186935)) (node (lf 63051) (lf 16520102582326) (lf 63051) (lf 63051)) (node (lf 203041) (lf 13128740) (lf 203041) (lf 203041))) (node (node (lf 14914706987) (lf 6415532250651664) (lf 14914706987) (lf 14914706987)) (node (lf 28507738309) (lf 6556822717099048) (lf 28507738309) (lf 28507738309)) (node (lf 33483510441) (lf 17487012887628) (lf 33483510441) (lf 33483510441)) (node (lf 211277) (lf 31165801510) (lf 211277) (lf 211277)))) (node (node (node (lf 27694546063) (lf 25807585296) (lf 9020691928090672) (lf 27694546063)) (node (lf 15719492133) (lf 7259545943953432) (lf 15719492133) (lf 15719492133)) (node (lf 28105873039) (lf 8740315924047916) (lf 28105873039) (lf 28105873039)) (node (lf 17345866345) (lf 12937530984456) (lf 17345866345) (lf 17345866345))) (node (node (lf 81563) (lf 28499814446) (lf 81563) (lf 81563)) (node (lf 8471737899) (lf 16519557845016) (lf 8471737899) (lf 8471737899)) (node (lf 45639) (lf 14044563013684) (lf 45639) (lf 45639)) (node (lf 67501817) (lf 7331287736023054) (lf 67501817) (lf 67501817))) (node (node (lf 7661177353) (lf 6062176698642448) (lf 7661177353) (lf 7661177353)) (node (lf 25683648159) (lf 6768202486936606) (lf 25683648159) (lf 25683648159)) (node (lf 48719) (lf 16520103630906) (lf 48719) (lf 48719)) (node (lf 204075) (lf 16241447165988) (lf 204075) (lf 204075))) (node (node (lf 31993716366) (lf 17474107500560) (lf 31993716366) (lf 31993716366)) (node (lf 14114132549) (lf 7261747114709032) (lf 14114132549) (lf 14114132549)) (node (lf 12814616116631596) (lf 14527762571272) (lf 12814616116631596) (lf 12814616116631596)) (node (lf 213335) (lf 17623358165030) (lf 213335) (lf 213335))))) (node (node (node (node (lf 18106885) (lf 201065) (lf 34393318442) (lf 18106885)) (node (lf 23802499729) (lf 8738937776406544) (lf 23802499729) (lf 23802499729)) (node (lf 31327621769) (lf 7189592200469548) (lf 31327621769) (lf 31327621769)) (node (lf 34154060974) (lf 34418262052) (lf 34154060974) (lf 34154060974))) (node (node (lf 54862473) (lf 34131213336) (lf 17618526308402) (lf 54862473)) (node (lf 25549696662) (lf 6556270813797400) (lf 25549696662) (lf 25549696662)) (node (lf 13040392721) (lf 7893829671742510) (lf 13040392721) (lf 13040392721)) (node (lf 9024343486083256) (lf 8315624722817032) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 17055257) (lf 27696602166) (lf 17055257) (lf 17055257)) (node (lf 50690747) (lf 6555859302240286) (lf 50690747) (lf 50690747)) (node (lf 8670640303869078) (lf 15420836846644) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 201607) (lf 12114505261076) (lf 201607) (lf 201607))) (node (node (lf 10492234943714826) (lf 7188488930737168) (lf 10492234943714826) (lf 10492234943714826)) (node (lf 33849917) (lf 8950595645378590) (lf 33849917) (lf 33849917)) (node (lf 58983) (lf 7895481355115584) (lf 58983) (lf 58983)) (node (lf 214327) (lf 13494268229668) (lf 214327) (lf 214327)))) (node (node (node (lf 22722978441) (lf 203659) (lf 17620136927274) (lf 22722978441)) (node (lf 8456436047761552) (lf 16521166366736) (lf 8456436047761552) (lf 8456436047761552)) (node (lf 10891859525) (lf 7893829403307052) (lf 10891859525) (lf 10891859525)) (node (lf 34557252305) (lf 31730751530) (lf 34557252305) (lf 34557252305))) (node (node (lf 8139287) (lf 44066856) (lf 7331843665856572) (lf 8139287)) (node (lf 8739121705) (lf 17475181242392) (lf 8739121705) (lf 8739121705)) (node (lf 30253882001) (lf 16519563612206) (lf 30253882001) (lf 30253882001)) (node (lf 67492541) (lf 8176261622958088) (lf 67492541) (lf 67492541))) (node (node (lf 7124306437) (lf 27430787136) (lf 7124306437) (lf 7124306437)) (node (lf 17062723119) (lf 16515801307166) (lf 17062723119) (lf 17062723119)) (node (lf 59093705) (lf 8738530559816758) (lf 59093705) (lf 59093705)) (node (lf 206101) (lf 9020138414176276) (lf 206101) (lf 206101))) (node (node (lf 89647) (lf 6133919832889360) (lf 89647) (lf 89647)) (node (lf 17618139969720) (lf 6556272961281064) (lf 17618139969720) (lf 17618139969720)) (node (lf 31247911) (lf 16521181046856) (lf 31247911) (lf 31247911)) (node (lf 220481) (lf 25248683046) (lf 220481) (lf 220481)))) (node (node (node (lf 10611335695) (lf 219519) (lf 8386548592046128) (lf 10611335695)) (node (lf 8201201173) (lf 7188490004479000) (lf 8201201173) (lf 8201201173)) (node (lf 16245767640260) (lf 7473128763594796) (lf 16245767640260) (lf 16245767640260)) (node (lf 65399509) (lf 16383604743228) (lf 65399509) (lf 65399509))) (node (node (lf 24870464137) (lf 28499290156) (lf 24870464137) (lf 24870464137)) (node (lf 33468804761) (lf 7050088977301528) (lf 33468804761) (lf 33468804761)) (node (lf 15725791765) (lf 8953896327770158) (lf 15725791765) (lf 15725791765)) (node (lf 34291441343) (lf 12938336291854) (lf 34291441343) (lf 34291441343))) (node (node (lf 7661178405) (lf 33340059726) (lf 7661178405) (lf 7661178405)) (node (lf 25954184879) (lf 15414394382366) (lf 25954184879) (lf 25954184879)) (node (lf 114331) (lf 8741141899952182) (lf 114331) (lf 114331)) (node (lf 202021) (lf 31165797412) (lf 202021) (lf 202021))) (node (node (lf 14910508559) (lf 7893275889392656) (lf 14910508559) (lf 14910508559)) (node (lf 55679173) (lf 7471891276133416) (lf 55679173) (lf 55679173)) (node (lf 33349030568) (lf 17487013411918) (lf 33349030568) (lf 33349030568)) (node (lf 210255) (lf 13081412923430) (lf 210255) (lf 210255)))) (node (node (node (lf 10876100105) (lf 30102568976) (lf 12943973445682) (lf 10876100105)) (node (lf 5552520258781471764) (lf 8737289582694424) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32132404879) (lf 8952246791880748) (lf 32132404879) (lf 32132404879)) (node (lf 6777925770117427256) (lf 12112894118920) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 49624725) (lf 34136980526) (lf 49624725) (lf 49624725)) (node (lf 5660817894048293930) (lf 16520094717976) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 36375) (lf 32262619188) (lf 36375) (lf 36375)) (node (lf 34560930545) (lf 9020137608869902) (lf 34560930545) (lf 34560930545))) (node (node (lf 14105727497) (lf 7047339124469776) (lf 14105727497) (lf 14105727497)) (node (lf 6768549873409182) (lf 7471889933956126) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 114383) (lf 16521177376826) (lf 114383) (lf 114383)) (node (lf 215343) (lf 24710767652) (lf 215343) (lf 215343))) (node (node (lf 6589012497) (lf 8738250581634064) (lf 6589012497) (lf 6589012497)) (node (lf 5912387943877872708) (lf 7895340694935592) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62233261) (lf 28358756372) (lf 62233261) (lf 62233261)) (node (lf 221527) (lf 13080339177514) (lf 221527) (lf 221527))))) (node (node (node (node (lf 18619911) (lf 209257) (lf 13494268229674) (lf 18619911)) (node (lf 32392961681) (lf 7895062595801104) (lf 32392961681) (lf 32392961681)) (node (lf 8177095005538440) (lf 16516073413676) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32409246385) (lf 29979867174) (lf 32409246385) (lf 32409246385))) (node (node (lf 13380115) (lf 41445406) (lf 6697974670850104) (lf 13380115)) (node (lf 33067462294) (lf 16516068170776) (lf 33067462294) (lf 33067462294)) (node (lf 30253883085) (lf 7471892081439790) (lf 30253883085) (lf 30253883085)) (node (lf 33355323) (lf 6627324605788168) (lf 33355323) (lf 33355323))) (node (node (lf 25461279) (lf 33333768246) (lf 25461279) (lf 25461279)) (node (lf 50690733) (lf 16515264434206) (lf 50690733) (lf 50690733)) (node (lf 31765077) (lf 15421642156084) (lf 31765077) (lf 31765077)) (node (lf 207763) (lf 12939141604372) (lf 207763) (lf 207763))) (node (node (lf 14642600491) (lf 16513918581776) (lf 14642600491) (lf 14642600491)) (node (lf 5769115597764849712) (lf 16520364727326) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 30724709) (lf 16521178949696) (lf 30724709) (lf 30724709)) (node (lf 205113) (lf 16380497262628) (lf 205113) (lf 205113)))) (node (node (node (lf 22588498057) (lf 215971) (lf 17624968783914) (lf 22588498057)) (node (lf 7933291059) (lf 8952243033784336) (lf 7933291059) (lf 7933291059)) (node (lf 11688643994620996) (lf 7260785578898476) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 9023792654438608) (lf 28366103600) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 14429703) (lf 30108860456) (lf 8177093236006972) (lf 14429703)) (node (lf 16255314473) (lf 16517141916696) (lf 16255314473) (lf 16255314473)) (node (lf 32401363601) (lf 8950872670771246) (lf 32401363601) (lf 32401363601)) (node (lf 34425395388) (lf 8388192490790920) (lf 34425395388) (lf 34425395388))) (node (node (lf 10280714513697284) (lf 63012928) (lf 10280714513697284) (lf 10280714513697284)) (node (lf 17062196791) (lf 6415534129699870) (lf 17062196791) (lf 17062196791)) (node (lf 56988313) (lf 7472305472045110) (lf 56988313) (lf 56988313)) (node (lf 218393) (lf 13126692) (lf 218393) (lf 218393))) (node (node (lf 8468586023) (lf 7048713514014736) (lf 8468586023) (lf 8468586023)) (node (lf 35395) (lf 8948810281147432) (lf 35395) (lf 35395)) (node (lf 16267907625) (lf 17074694975560) (lf 16267907625) (lf 16267907625)) (node (lf 206149) (lf 12942899699750) (lf 206149) (lf 206149)))) (node (node (node (lf 23529857679) (lf 21244165136) (lf 7331292299425840) (lf 23529857679)) (node (lf 15717393941) (lf 16513920678936) (lf 15717393941) (lf 15717393941)) (node (lf 10892381711) (lf 8950872402335788) (lf 10892381711) (lf 10892381711)) (node (lf 31780407) (lf 17622165946428) (lf 31780407) (lf 31780407))) (node (node (lf 14863981684872) (lf 34136456236) (lf 14863981684872) (lf 14863981684872)) (node (lf 33468797593) (lf 7894513913724952) (lf 33468797593) (lf 33468797593)) (node (lf 6128982939130169364) (lf 17066889342004) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 9024756338244798) (lf 13075775771662) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 6587436553) (lf 63029344) (lf 6587436553) (lf 6587436553)) (node (lf 34276212399) (lf 6556821374921758) (lf 34276212399) (lf 34276212399)) (node (lf 128715) (lf 7190831030108218) (lf 128715) (lf 128715)) (node (lf 197927) (lf 34393314340) (lf 197927) (lf 197927))) (node (node (lf 5444222897720151054) (lf 12801165256720) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 19172871) (lf 7190828614189096) (lf 19172871) (lf 19172871)) (node (lf 29153899) (lf 17074698121300) (lf 29153899) (lf 29153899)) (node (lf 218447) (lf 13494268229670) (lf 218447) (lf 218447)))) (node (node (node (lf 12853769) (lf 21246262296) (lf 16792278822962) (lf 12853769)) (node (lf 7664854567) (lf 6415395885439000) (lf 7664854567) (lf 7664854567)) (node (lf 8389164252632206) (lf 12530312833070) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 33485089513) (lf 14311925763080) (lf 33485089513) (lf 33485089513))) (node (node (lf 81439) (lf 52465716) (lf 81439) (lf 81439)) (node (lf 33604335803) (lf 16520363154456) (lf 33604335803) (lf 33604335803)) (node (lf 114393) (lf 14183076237364) (lf 114393) (lf 114393)) (node (lf 34560918209) (lf 12664262641684) (lf 34560918209) (lf 34560918209))) (node (node (lf 31321313929) (lf 7891764060893200) (lf 31321313929) (lf 31321313929)) (node (lf 8950050333482142) (lf 8949633572697118) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 33866321) (lf 17074691305530) (lf 33866321) (lf 33866321)) (node (lf 201009) (lf 31165801508) (lf 201009) (lf 201009))) (node (node (lf 8737020457) (lf 7190413076100112) (lf 8737020457) (lf 8737020457)) (node (lf 28104298181) (lf 16520367348776) (lf 28104298181) (lf 28104298181)) (node (lf 12886153764588590) (lf 19889153044) (lf 12886153764588590) (lf 12886153764588590)) (node (lf 211297) (lf 16241447165994) (lf 211297) (lf 211297)))))) (node (node (node (node (node (lf 5639) (lf 220075) (lf 25248687146) (lf 5639)) (node (lf 10699422554935312) (lf 8949631693648912) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 31325523593) (lf 8952246255009832) (lf 31325523593) (lf 31325523593)) (node (lf 34288819887) (lf 58479652) (lf 34288819887) (lf 34288819887))) (node (node (lf 38084233) (lf 25004373016) (lf 16380497262642) (lf 38084233)) (node (lf 5586648824694721558) (lf 7470927055968280) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 13040393805) (lf 14591904999470) (lf 13040393805) (lf 13040393805)) (node (lf 33484559065) (lf 12937530987528) (lf 33484559065) (lf 33484559065))) (node (node (lf 25677344399) (lf 30089971252) (lf 25677344399) (lf 25677344399)) (node (lf 96829) (lf 16522779082776) (lf 96829) (lf 96829)) (node (lf 126675) (lf 14183613110324) (lf 126675) (lf 126675)) (node (lf 67494593) (lf 16787446974484) (lf 67494593) (lf 67494593))) (node (node (lf 15967660888712) (lf 6062589015505936) (lf 15967660888712) (lf 15967660888712)) (node (lf 8740696625) (lf 7894514719031326) (lf 8740696625) (lf 8740696625)) (node (lf 34418834648) (lf 8739493974675520) (lf 34418834648) (lf 34418834648)) (node (lf 211253) (lf 13081412923428) (lf 211253) (lf 211253)))) (node (node (node (lf 9808654857) (lf 197999) (lf 16792815695914) (lf 9808654857)) (node (lf 32392960657) (lf 16520092620816) (lf 32392960657) (lf 32392960657)) (node (lf 20748875) (lf 14179318130732) (lf 20748875) (lf 20748875)) (node (lf 32409232049) (lf 28368203818) (lf 32409232049) (lf 32409232049))) (node (node (lf 11415071237) (lf 28495620126) (lf 9020693001832504) (lf 11415071237)) (node (lf 16255315509) (lf 13214557431832) (lf 16255315509) (lf 16255315509)) (node (lf 28105872017) (lf 7050091930091566) (lf 28105872017) (lf 28105872017)) (node (lf 67499757) (lf 7331286930716680) (lf 67499757) (lf 67499757))) (node (node (lf 19799807111184) (lf 27697650746) (lf 19799807111184) (lf 19799807111184)) (node (lf 8740697647) (lf 6415396690745374) (lf 8740697647) (lf 8740697647)) (node (lf 31765065) (lf 17072526508084) (lf 31765065) (lf 31765065)) (node (lf 222127) (lf 6627326216400916) (lf 222127) (lf 222127))) (node (node (lf 14642600485) (lf 6766963657297936) (lf 14642600485) (lf 14642600485)) (node (lf 34544647865) (lf 16522780655646) (lf 34544647865) (lf 34544647865)) (node (lf 30722629) (lf 8952249476235328) (lf 30722629) (lf 30722629)) (node (lf 220475) (lf 17623358165028) (lf 220475) (lf 220475)))) (node (node (node (lf 11279883) (lf 201607) (lf 16241447167024) (lf 11279883)) (node (lf 10774259140945426) (lf 6062590089247768) (lf 10774259140945426) (lf 10774259140945426)) (node (lf 54893259) (lf 7261747651579948) (lf 54893259) (lf 54893259)) (node (lf 30729779) (lf 16795918460976) (lf 30729779) (lf 30729779))) (node (node (lf 78361) (lf 45115436) (lf 8389848737566780) (lf 78361)) (node (lf 16255308313) (lf 7190414149841944) (lf 16255308313) (lf 16255308313)) (node (lf 8459670569719952) (lf 16521174231086) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 6886012574028586078) (lf 19068897294) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 10347922430381574) (lf 63017032) (lf 10347922430381574) (lf 10347922430381574)) (node (lf 17062194735) (lf 16516069743646) (lf 17062194735) (lf 17062194735)) (node (lf 63069) (lf 7895067696074806) (lf 63069) (lf 63069)) (node (lf 217375) (lf 31703714852) (lf 217375) (lf 217375))) (node (node (lf 6319525391) (lf 8737563386861584) (lf 6319525391) (lf 6319525391)) (node (lf 5840189336398889988) (lf 32256321576) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 12674634408824872) (lf 8741144852742220) (lf 12674634408824872) (lf 12674634408824872)) (node (lf 213321) (lf 25248687142) (lf 213321) (lf 213321)))) (node (node (node (lf 27690344591) (lf 37775376) (lf 9020142172272688) (lf 27690344591)) (node (lf 15718443557) (lf 6555858496933912) (lf 15718443557) (lf 15718443557)) (node (lf 6020685853485730830) (lf 8951009841290284) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34156441270) (lf 18263590920) (lf 34156441270) (lf 34156441270))) (node (node (lf 79387) (lf 26889195566) (lf 79387) (lf 79387)) (node (lf 17068248617112) (lf 7261744967225368) (lf 17068248617112) (lf 17068248617112)) (node (lf 16796599297172) (lf 32261043252) (lf 16796599297172) (lf 16796599297172)) (node (lf 17347441217) (lf 6627325411094542) (lf 17347441217) (lf 17347441217))) (node (node (lf 7663276581) (lf 34156379256) (lf 7663276581) (lf 7663276581)) (node (lf 25684696735) (lf 16517143489566) (lf 25684696735) (lf 25684696735)) (node (lf 25475661) (lf 7895068232945722) (lf 25475661) (lf 25475661)) (node (lf 197931) (lf 13492657610788) (lf 197931) (lf 197931))) (node (node (lf 25547595406) (lf 15412515334160) (lf 25547595406) (lf 25547595406)) (node (lf 14112034373) (lf 8738940997632040) (lf 14112034373) (lf 14112034373)) (node (lf 25028547102796) (lf 17488096066680) (lf 25028547102796) (lf 25028547102796)) (node (lf 218453) (lf 17617452562470) (lf 218453) (lf 218453))))) (node (node (node (node (lf 18092549) (lf 207203) (lf 31703721002) (lf 18092549)) (node (lf 25950510765) (lf 7472300371771408) (lf 25950510765) (lf 25950510765)) (node (lf 29178038921) (lf 6415536008748076) (lf 29178038921) (lf 29178038921)) (node (lf 34154340014) (lf 28369254436) (lf 34154340014) (lf 34154340014))) (node (node (lf 28089589385) (lf 30104666136) (lf 16243326221362) (lf 28089589385)) (node (lf 5588619561848556566) (lf 8948670694709272) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 13040393745) (lf 17478134032430) (lf 13040393745) (lf 13040393745)) (node (lf 33481405113) (lf 6626774849970184) (lf 33481405113) (lf 33481405113))) (node (node (lf 15281266961550) (lf 25012237366) (lf 15281266961550) (lf 15281266961550)) (node (lf 8740170285) (lf 17486999256088) (lf 8740170285) (lf 8740170285)) (node (lf 126663) (lf 17069842143284) (lf 126663) (lf 126663)) (node (lf 34559345345) (lf 19877352468) (lf 34559345345) (lf 34559345345))) (node (node (lf 10488934797694474) (lf 6555170228419600) (lf 10488934797694474) (lf 10488934797694474)) (node (lf 33849919) (lf 7472852006637598) (lf 33849919) (lf 33849919)) (node (lf 54885) (lf 8739768852584512) (lf 54885) (lf 54885)) (node (lf 220469) (lf 16792278822948) (lf 220469) (lf 220469)))) (node (node (node (lf 4758337233296296964) (lf 209263) (lf 16793889441834) (lf 4758337233296296964)) (node (lf 32397157009) (lf 16520361057296) (lf 32397157009) (lf 32397157009)) (node (lf 54368971) (lf 17065547163692) (lf 54368971) (lf 54368971)) (node (lf 34557254353) (lf 28371355690) (lf 34557254353) (lf 34557254353))) (node (node (lf 55915157) (lf 34132786206) (lf 8316593774820412) (lf 55915157)) (node (lf 7664849433) (lf 15413589075992) (lf 7664849433) (lf 7664849433)) (node (lf 30253882057) (lf 8738941802938414) (lf 30253882057) (lf 30253882057)) (node (lf 65919677) (lf 9020136803563528) (lf 65919677) (lf 65919677))) (node (node (lf 7125357093) (lf 33334816826) (lf 7125357093) (lf 7125357093)) (node (lf 8740695583) (lf 7259821627168798) (lf 8740695583) (lf 8740695583)) (node (lf 56994505) (lf 17488066179124) (lf 56994505) (lf 56994505)) (node (lf 208143) (lf 9019863536267284) (lf 208143) (lf 208143))) (node (node (lf 31859237549) (lf 7892863572529168) (lf 31859237549) (lf 31859237549)) (node (lf 34544644785) (lf 17487000828958) (lf 34544644785) (lf 34544644785)) (node (lf 27577927) (lf 7895482428857416) (lf 27577927) (lf 27577927)) (node (lf 213313) (lf 23634924582) (lf 213313) (lf 213313)))) (node (node (node (lf 53565584) (lf 213375) (lf 6697698719199280) (lf 53565584)) (node (lf 7664330261) (lf 6555171302161432) (lf 7664330261) (lf 7664330261)) (node (lf 54893253) (lf 8739491290320940) (lf 54893253) (lf 54893253)) (node (lf 16271059509) (lf 34393335346) (lf 16271059509) (lf 16271059509))) (node (node (lf 5047131659050690568) (lf 26888671276) (lf 9023579756747836) (lf 5047131659050690568)) (node (lf 33470902967) (lf 16517678789656) (lf 33470902967) (lf 33470902967)) (node (lf 43603) (lf 8952247060316206) (lf 43603) (lf 43603)) (node (lf 6885977045520137278) (lf 13075775768590) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 10351222040579590) (lf 34144844876) (lf 10351222040579590) (lf 10351222040579590)) (node (lf 25954186927) (lf 13215362738206) (lf 25954186927) (lf 25954186927)) (node (lf 63003) (lf 7895892329801782) (lf 63003) (lf 63003)) (node (lf 206113) (lf 24710763556) (lf 206113) (lf 206113))) (node (node (lf 14910510607) (lf 6556269740055568) (lf 14910510607) (lf 14910510607)) (node (lf 28507738309) (lf 7049403930012712) (lf 28507738309) (lf 28507738309)) (node (lf 32407655081) (lf 16521182619726) (lf 32407655081) (lf 32407655081)) (node (lf 212301) (lf 31703720998) (lf 212301) (lf 212301)))) (node (node (node (lf 74257) (lf 27418204176) (lf 9023165829271600) (lf 74257)) (node (lf 15719492117) (lf 7470652178059288) (lf 15719492117) (lf 15719492117)) (node (lf 28105870991) (lf 8951422158153772) (lf 28105870991) (lf 28105870991)) (node (lf 17345860153) (lf 14311925762056) (lf 17345860153) (lf 17345860153))) (node (node (lf 95899) (lf 30110433326) (lf 95899) (lf 95899)) (node (lf 8202774059) (lf 8739488605966360) (lf 8202774059) (lf 8202774059)) (node (lf 61017) (lf 14182002491444) (lf 61017) (lf 61017)) (node (lf 67501809) (lf 8175712672446478) (lf 67501809) (lf 67501809))) (node (node (lf 14107824677) (lf 10464701460496) (lf 14107824677) (lf 14107824677)) (node (lf 34275684015) (lf 7049677465744414) (lf 34275684015) (lf 34275684015)) (node (lf 65119) (lf 8950874281383994) (lf 65119) (lf 65119)) (node (lf 208171) (lf 16378886643748) (lf 208171) (lf 208171))) (node (node (lf 90673) (lf 6556819495873552) (lf 90673) (lf 90673)) (node (lf 10890807817) (lf 7895065817026600) (lf 10890807817) (lf 10890807817)) (node (lf 25028545517612) (lf 28357186574) (lf 25028545517612) (lf 25028545517612)) (node (lf 214359) (lf 23635451946) (lf 214359) (lf 214359))))) (node (node (node (node (lf 3936775) (lf 202089) (lf 12943973445674) (lf 3936775)) (node (lf 32392961705) (lf 8950044010512400) (lf 32392961705) (lf 32392961705)) (node (lf 31329718921) (lf 7259960945171500) (lf 31329718921) (lf 31329718921)) (node (lf 32409246441) (lf 55333926) (lf 32409246441) (lf 32409246441))) (node (node (lf 54878865) (lf 22590017566) (lf 16795500060722) (lf 54878865)) (node (lf 33067462839) (lf 7048852026711064) (lf 33067462839) (lf 33067462839)) (node (lf 13040390673) (lf 8738254608165934) (lf 13040390673) (lf 13040390673)) (node (lf 9024343482937528) (lf 9019312169836552) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 25443865) (lf 28501911606) (lf 25443865) (lf 25443865)) (node (lf 49641133) (lf 7048440515153950) (lf 49641133) (lf 49641133)) (node (lf 111193) (lf 32266296372) (lf 111193) (lf 111193)) (node (lf 201987) (lf 6626776460582932) (lf 201987) (lf 201987))) (node (node (lf 88621) (lf 7258857675439120) (lf 88621) (lf 88621)) (node (lf 17068593) (lf 7895339352758302) (lf 17068593) (lf 17068593)) (node (lf 58987) (lf 16520373640256) (lf 58987) (lf 58987)) (node (lf 217399) (lf 14318905096228) (lf 217399) (lf 217399)))) (node (node (node (lf 27017945737) (lf 211321) (lf 16799258171434) (lf 27017945737)) (node (lf 8457467243092112) (lf 8951418400057360) (lf 8457467243092112) (lf 8457467243092112)) (node (lf 14651005509) (lf 8738254339730476) (lf 14651005509) (lf 14651005509)) (node (lf 34557252273) (lf 31999188010) (lf 34557252273) (lf 34557252273))) (node (node (lf 14430743) (lf 24471694376) (lf 8317006091683900) (lf 14430743)) (node (lf 8739121689) (lf 6556820569615384) (lf 8739121689) (lf 8739121689)) (node (lf 32401365649) (lf 8950597792862254) (lf 32401365649) (lf 32401365649)) (node (lf 64346813) (lf 9020686559381512) (lf 64346813) (lf 64346813))) (node (node (lf 13569905189) (lf 27699223616) (lf 13569905189) (lf 13569905189)) (node (lf 17062723103) (lf 8737565265909790) (lf 17062723103) (lf 17062723103)) (node (lf 65389273) (lf 8949636793922614) (lf 65389273) (lf 65389273)) (node (lf 211225) (lf 9023986704902164) (lf 211225) (lf 211225))) (node (node (lf 6589011495) (lf 11839091005456) (lf 6589011495) (lf 6589011495)) (node (lf 17618139969712) (lf 6767379195386920) (lf 17618139969712) (lf 17618139969712)) (node (lf 27037223) (lf 16522791665736) (lf 27037223) (lf 27037223)) (node (lf 222127) (lf 32779555878) (lf 222127) (lf 222127)))) (node (node (node (lf 10615529999) (lf 221567) (lf 9019867294363696) (lf 10615529999)) (node (lf 15719492147) (lf 7258858749180952) (lf 15719492147) (lf 15719492147)) (node (lf 106063) (lf 7895341231806508) (lf 106063) (lf 106063)) (node (lf 65137364) (lf 17617452574268) (lf 65137364) (lf 65137364))) (node (node (lf 29173822101) (lf 30109909036) (lf 29173822101) (lf 29173822101)) (node (lf 25952604825) (lf 7190826466705432) (lf 25952604825) (lf 25952604825)) (node (lf 6128983214411523140) (lf 13218583964724) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34290392767) (lf 12113699427342) (lf 34290392767) (lf 34290392767))) (node (node (lf 5513169417) (lf 30120394836) (lf 5513169417) (lf 5513169417)) (node (lf 25954184863) (lf 32253700126) (lf 25954184863) (lf 25954184863)) (node (lf 108235) (lf 8952248134058038) (lf 108235) (lf 108235)) (node (lf 204069) (lf 31703716900) (lf 204069) (lf 204069))) (node (node (lf 5442533085787212814) (lf 16516066073616) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 101959) (lf 7894103744345128) (lf 101959) (lf 101959)) (node (lf 32273436840) (lf 16522794811476) (lf 32273436840) (lf 32273436840)) (node (lf 213327) (lf 15967641956390) (lf 213327) (lf 213327)))) (node (node (node (lf 12853775) (lf 62988304) (lf 13081412923442) (lf 12853775)) (node (lf 5552519983500118036) (lf 8948395816800280) (lf 5552519983500118036) (lf 5552519983500118036)) (node (lf 32132402831) (lf 17074687635500) (lf 32132402831) (lf 32132402831)) (node (lf 6777679273082794040) (lf 18266737672) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 96923) (lf 47737908) (lf 96923) (lf 96923)) (node (lf 5660817894048293914) (lf 8739763483875352) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 60951) (lf 17068231524404) (lf 60951) (lf 60951)) (node (lf 34560930497) (lf 19875252244) (lf 34560930497) (lf 34560930497))) (node (node (lf 24876765833) (lf 7188076613873680) (lf 24876765833) (lf 24876765833)) (node (lf 8950050334534830) (lf 7894102402167838) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 130783) (lf 16522787995706) (lf 130783) (lf 130783)) (node (lf 216367) (lf 25248687140) (lf 216367) (lf 216367))) (node (node (lf 8737021481) (lf 8949356815739920) (lf 8737021481) (lf 8737021481)) (node (lf 5911824443228325896) (lf 16520098912296) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32274487468) (lf 28358759444) (lf 32274487468) (lf 32274487468)) (node (lf 212315) (lf 13492657610794) (lf 212315) (lf 212315))))) (node (node (node (node (lf 70153) (lf 199021) (lf 14318905096234) (lf 70153)) (node (lf 25950509737) (lf 16519555747856) (lf 25950509737) (lf 25950509737)) (node (lf 8177644761352328) (lf 8737704583912492) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 34557255401) (lf 34418262054) (lf 34557255401) (lf 34557255401))) (node (node (lf 13381139) (lf 24469072926) (lf 8175718309591096) (lf 13381139)) (node (lf 94777) (lf 8737701899557912) (lf 94777) (lf 94777)) (node (lf 32401366733) (lf 7894104549651502) (lf 32401366733) (lf 32401366733)) (node (lf 130811) (lf 7331012052807688) (lf 130811) (lf 130811))) (node (node (lf 17052177) (lf 34139077686) (lf 17052177) (lf 17052177)) (node (lf 99005) (lf 8737290388000798) (lf 99005) (lf 99005)) (node (lf 23374361) (lf 32267872308) (lf 23374361) (lf 23374361)) (node (lf 208131) (lf 13076581082132) (lf 208131) (lf 208131))) (node (node (lf 8199099941) (lf 8736601314180112) (lf 8199099941) (lf 8199099941)) (node (lf 25954187961) (lf 7895889108576286) (lf 25954187961) (lf 25954187961)) (node (lf 27576901) (lf 8740318608402496) (lf 27576901) (lf 27576901)) (node (lf 210235) (lf 16792815695908) (lf 210235) (lf 210235)))) (node (node (node (lf 26883465353) (lf 217465) (lf 12668020745264) (lf 26883465353)) (node (lf 7933290003) (lf 17074680295440) (lf 7933290003) (lf 7933290003)) (node (lf 11688645606021706) (lf 7894104281216044) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 9023792654438576) (lf 14525088692272) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 41759383) (lf 63000616) (lf 8317830725410876) (lf 41759383)) (node (lf 16255314457) (lf 8738251655375896) (lf 16255314457) (lf 16255314457)) (node (lf 32405562001) (lf 7895478939196462) (lf 32405562001) (lf 32405562001)) (node (lf 33618516156) (lf 8599298724896776) (lf 33618516156) (lf 33618516156))) (node (node (lf 10280715587439108) (lf 32262620736) (lf 10280715587439108) (lf 10280715587439108)) (node (lf 8471207455) (lf 6556271619103774) (lf 8471207455) (lf 8471207455)) (node (lf 65385113) (lf 7894517940256822) (lf 65385113) (lf 65385113)) (node (lf 220441) (lf 24710761508) (lf 220441) (lf 220441))) (node (node (lf 6589009423) (lf 7189451003418640) (lf 6589009423) (lf 6589009423)) (node (lf 36419) (lf 13216704915496) (lf 36419) (lf 36419)) (node (lf 12674634408839240) (lf 17487011839048) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 209221) (lf 14317294477350) (lf 209221) (lf 209221)))) (node (node (node (lf 27824824975) (lf 22586347536) (lf 8175717235849264) (lf 27824824975)) (node (lf 8202250789) (lf 8736602387921944) (lf 8202250789) (lf 8202250789)) (node (lf 14919441935) (lf 7473266202549292) (lf 14919441935) (lf 14919441935)) (node (lf 33353271) (lf 17618526316100) (lf 33353271) (lf 33353271))) (node (node (lf 14868143221908) (lf 45639726) (lf 14868143221908) (lf 14868143221908)) (node (lf 13219017609368) (lf 16518484099096) (lf 13219017609368) (lf 13219017609368)) (node (lf 32940337813) (lf 17479207775284) (lf 32940337813) (lf 32940337813)) (node (lf 9024755801373886) (lf 17611278537742) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 14105727527) (lf 33344778336) (lf 14105727527) (lf 14105727527)) (node (lf 34276212383) (lf 6767927609027614) (lf 34276212383) (lf 34276212383)) (node (lf 104091) (lf 7472306008916026) (lf 104091) (lf 104091)) (node (lf 200999) (lf 23635451940) (lf 200999) (lf 200999))) (node (node (lf 25682075279) (lf 13213483690000) (lf 25682075279) (lf 25682075279)) (node (lf 5876288089845695494) (lf 7261197358891048) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 28628523) (lf 17487014984788) (lf 28628523) (lf 28628523)) (node (lf 206161) (lf 14318905096230) (lf 206161) (lf 206161)))) (node (node (node (lf 21242377) (lf 23125317656) (lf 17616915689522) (lf 21242377)) (node (lf 8470687271) (lf 6556133374842904) (lf 8470687271) (lf 8470687271)) (node (lf 8389164252630158) (lf 12805191788590) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 33485089465) (lf 15961199496200) (lf 33485089465) (lf 33485089465))) (node (node (lf 8138255) (lf 53516340) (lf 8138255) (lf 8138255)) (node (lf 17205419931290) (lf 7895888303269912) (lf 17205419931290) (lf 17205419931290)) (node (lf 111303) (lf 15420031537204) (lf 111303) (lf 111303)) (node (lf 67498737) (lf 12939141597204) (lf 67498737) (lf 67498737))) (node (node (lf 24742285960) (lf 16513113272336) (lf 24742285960) (lf 24742285960)) (node (lf 8949980942916766) (lf 7050089782607902) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 6345578553394901072) (lf 17487008169018) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 203057) (lf 31703720996) (lf 203057) (lf 203057))) (node (node (lf 6588486161) (lf 7471888054907920) (lf 6588486161) (lf 6588486161)) (node (lf 31325523653) (lf 7895890450753576) (lf 31325523653) (lf 31325523653)) (node (lf 12885122300288046) (lf 16795911120916) (lf 12885122300288046) (lf 12885122300288046)) (node (lf 213345) (lf 16378886643754) (lf 213345) (lf 213345)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c426f0029d6274c826e0c7c5e2744426f73e9d1274c826e75f8c8e73784b60029d620da85021228f0a4168ec63b6831e73183c675e8bc22d984910c7c08e00da2ca0ca426f20683220029d620da9d327379d121789cfa0c785023b5906a09b431f0029d6274c85e2737881a0c88b4a75d836a0c7426f2c88b1a3b08f060a4826e122481b0029d620da9d322c99cfa140881a75e83c62c79d127319d7617880360a78ebe4238ed20c7c31e894481b2f09d110c8c00a7589d320c8881a1409cf9206c00a758836a74c9cde2069d7a0f19d1273e9cc61788b6200d808e75c832a3118ed641a8ec20a382a20aaa2922ea481b2d99cf90c8c81a75d8b1e0c89d792c7c00a758836a74c9cde0f19d1273e9cc62c7850200d8ed638c829d0c8c81a75d800a758836a74c9cde0c8908e3b49d122c7c5e20d08ef50c8c00a758836a41483227608d8a2fe43233af800a7589cde0c89d722c79d3e86a9cf92c7cd0631b82f22ea432340a9cde2c78d66753832200a80227599cca2708cad2c7dcde3348d0a2e082de74f43230c89cdd206e2a67378d6e75383230c8833e744432374c9cde129800a75885d60da82823a8908a3b3832274444930a7800e0ca400b0da9cde2c782a2744800a0cc83420cf82667489d7675383be0f0874273e9cc675e82aa0ac80360238bc22d99d3e75c881a0ca8ed641a8ec2406829e13da2a274c9d7e1248c8e2cc481b7379d12002834275d83327488b1e73e82b275c83c275e8b662f083be731808e00d833e7538266098836a74c8d6e75f8c8e1248b324088f563b28e3e0a7847e00544936f6877a75988a61e887aa20681f2273400b2c79cde002906a3b5a27a896400b2c782a20da9d327378eaa3b0901a124a28e0ef83c273e9cc675e82aa0ac80362f08b6674f9d720a7874a13d800a8a89d7d002c4b6323800a0a062a334485c18a3cb1e737a25b74882a673e44933c18b1e74c9cde2c88b4a2d4826e75d9d7e8969cca04e8492177a251896dcde2d49d7e2d29d762d5a2a27594b1f73e9d327379d122c79d4e8969d760d0a28d896cb1e8969d4d2c7dd1274c9cde129833e2c7625b74c9cde896a28f2c7a25f12ca25d2c7dd1273782722c78ea2731908a0f2a28e75e625b7449d32737833274883be0f09cc675e8bc22d9a2363ae8ebe422908e3a890168968d6e75f8b52323827e002c00a2cc625b74c9cde12da259899e2663a961ab13f8b6686a627b0f0a27a0da83be0c9808e7314273737a2c609ca2aa753628f2f0a28d8b4cbc20e7808e0c962c78b49cdd2c7c0360e38b1e0a58b1a2c982768b1a2cd2c7ceba3af908a4238ea23b482762c7a2cd8b4c2768a782722d29d7e8a99d758b3c08e0e383258a3c3922d9a28d86ac2aa0e982910c7dcde0cfa1aa0c79d7a02383c673162cb2c9829d8b1e24e3a84f7b3fd8f798b0e2623a862bf2268ac58aec2b273e62b72258ac58acc74a0ef84718abc77a26a878d86acbc286a62ab737802289762a7737802a0089d66732a2a3270a2698a7cb5213682758a6cbba2f462972978a298a4cd1274f4d3330b8bad349cd262808d3140bd06a40b628f3ae8ece8a2c29600383258a1d09a41b62833b58e3288d627f350860589ecbc275e627713e848989cc20e032626f41a904538ace2a104626b22987a9224c8922b14e7f4228f01393ce4e39f50674169065899d08e3be504b2f78e433909049898d08a3ae625f07c9cc938cce323b0625b35b9d7d3d4c8ee1f14ef72ef832138aceba4228ef5188cefa38a8f5218862574238ed1894cd6e7534e6b3688e2538ece3a39a624f4228ecd892ca5e273624741a8f75890d06a3aa623f3b3908a40f623b2968b0988dc0360e382953a0d09a3a0545f88ea236513890a517623b50f9b5a2449b6188dc9262469b8188cc0322d88295888d07641e8f6141fc3361779821392e2225c94e4741f90823918e4a3e58e7a1fc89ea067622f41fa22b4188f95889cae629a89762c2622358e8b7a5d64c6b31a8bb5887cc7611c5ce30af82a67384e172b98a6e3858b0d87ec1da08448472baa1f91ffc81a1ff8a2920ec84627f8839886c9c21ea621729e81c5884cffe2e4d0923f14b8f2e48b1a2e3620f2138875369caee28a8da62b14fbb3928fb9882c6ce1b19929881caea1f0885e24d88f5880cd4287fc62e18061fb1f088fd87dcae62578b0587ccd4235f61ef21788a917ec5aa29f81c5072ce9240390a906dc1ca28181b517dc5fa2b085f587acbbe2f461e72d68bc22ff61e3025a1df0248bed876c1e208561d7150864a874c47a14561cf05b815206761cb01d883d871c47a18484e9870ca561598ce986fc15e86ec1ba06f806a17061b386ca1ba5d4823251d61bb08e824a4cf61b35c59b4a08d94292a0ca825c59b4a08b95c12a0e1b25d4822a58449d726789d62a089b586dc1da0855a8786ea1b66a1854a67b61bb570957e150956586dc56e15599b986cc24608e94bd86bcace2b5892a2928afd86ac39a1768321) (ReplayFast.packedGroup 6 0x873504f2529d7d410c3fa8d9503b2baa2a5407c3fa8ce44932d58491405cb368a6500f0ae9ce13dbc2ca88c478b1de87891e3c77a1e347931de879126ec99e26e48c72b688c526dc99e26d49af26789ad2bfcad62bf4d932b78d91081cae20814d972b78d95363cade3634d9f2b78d9d234cada23448cf2b688cd230cada23048cb2b688c93d3cf6e3d34f1f3db8f1d2a8d00e2a84f874038f851efd06a1ef401741a8015394d06a3944fe74238fe53dcd08e3dc4ea74238ea53fdd08e4104fa74188fa5398d0623984fdb41e8fd93fcd07a41d4f1741e8f153f8d0923f84f9f4248f9d3c4d0923c44f3f4268f3d3b8d09a3b84f573d5905d3fbcf5640e4f7f3d58f7d3efcff63ef4e9f3fd8e9d395cff63954f3b4168f39399d05a3994feb422904d2ccd01e2cc4fe74058b312a8cff22a84fe33fb8aa127ccfe227c4fdf3fa89f13f6cfde27c4f873f989f13e0cfda27c47bf3e187bd38bcf821ef401738b8015908cb620a6641f076a3cf05f8215366cade36661c332ea1c1897cae689763af29fa3ad8d4ca7a8f3633f34fa35139ec5aa39e432326883218b5caee8b562db2b9a2d987ecaf287e4b132b98b112c2cae62c249d326889d1272c9a227248f72ba88f52c5cae62c548fb2ba88f923ccaea23c48ff2ba88fd240caea2404dc32bb8dc136ccaee36c4dbb2bb8db917ec18217e421f2bc821d084caf208442172bc821536dcaee36d4dbf2bb8dbd89bca6a89b631f34fa33d1acc6b28c761f729aa1f52c3cae629a8b0d906cdc68aa64172b9897e3828b11904c1da06186da088caf208861b72bca1b5903c7c225388418e6e39a1fb640b29d8dfe2e58d21901c0ba07886ce086caf208664038bc8ce98ffcaee06186e286d63fb34f826d8fdca2606f63f32ba87c228a4e873d08e858f9c80e28a626f2b9a3e53dde26e3dd4ec31eca20e1fb8ec23e763ef0a19fcd3e5d0622798f961fc63eb8c28ced8f9c95e2c263e325e806e06e8a2221063df1588cba33a622388887398f6cb1e1ce63d72de8cf13e4d07a3e463d301393798f3c17e01b81b98f2c90a62b63c734f86e68d463c33108c4e7e063bf2b98e0a2c363bb33c906e425d09a2b7909636463b72f88d818eccd3a2b7867a32f8d918ebccc616a8d2d8b7cae68b763ab2bb8c0a36c8dba2878cca1ba80c28a963a7158a3a332e8cf109bcaf21b8826d8e7caf230280be36c8a1e8a9639b3ea8f8926cc99e26c636b2bca369271c9c62fb63972b98b0d8e4cb7a626638f1ec87f13bbd0623bb83b5273ca62273638b3308d2938dc0163fd8e358e0cd428e0638701b897a04d63831b4a35109ccaee09c637f06da37b06e81821705d7f1f09d7d8ddca2206e637388a8e753f3d00e3f3636f2b9a36b29c8b0d3ead09a3ea636710193898d8c04201295018d7ce0a2c1635b1a3a3358d4caee8d449cf26889cd271c9a227163572de8a4e01287b224687f18d4cdde3038db98d3ca062898d298d2cbe235c63472b18d722f888618d0ca2a3488b961f1633f2bb8dda3308db5206c6d62bb8819273ccaa273633b0fb98398cdc286146633325288458cbd0a68cad0623bb63278c28ce98c8ce0e10d876514bcc92360452b14a8a2614b62a38a88ce18c7ccca744631b057818229981bd744caee3799d111b1caf21b142731b282718c5c8e2035631301ba2158c3cae6388a2dd8c2cb9241c6307383a30311787758bfcc9e33a62fb074a2f9892c9a289262fb14585ee3c98f434248f413c8d09a3c862f733aa2878a18f218bcd02241b4fd74268fd627c62ef2fb8d792c1cae625c8a6a2c14f6b3db8f698bad0a63edd0623ed62e732e854e87462e318a876d8b7c97e2c462db3848b0d876caf21b5a1d98b5cde22c362cb1a686261d862c70769bd98aacae629b8b0d8a9c95a23f62a327987f18a4ccc634a5d8318a9d818a3caf21a8a1d989ec0c2881625f25a8b09896cac235d62531369f0588ec5163cad07a3ca4e7341e8e7186acd4218c8d75760cd4235d4d0729f8ae63414b1f2c7909575fcc0a23c5d7b2bb86be86d5d7726889cd271c7962715d6326889c5402d00e4025d3f30b8bed3aacaee3aa5d3311ea115748ccc22bb8dee1af9d1334f8db573ec47a8405ccb29f81bd731c54a1455bdb2bc86ae061821539eca7e39e4f373db8f353f1ca762e58d2d3aeceba3f14e1f2b98a6e38750533fe90234269095406cd423e3cbe235e4f0b2b78cbe1988d913c1c15e07d4f0319ca1253bdcae63aa4edb1f088413b4c47a13a4e1f3878b0d3b3c7f63b1cfc63b0d0923e346c71b181868764ebb424909d3aaca6e3414e9305f81bd39ec18206f4e3f4038e91341ce022c34b23402900e4204b1f4268f59206c17e87645032b9a239124c02a09e432329789c909ccd4609bccca36d400b09b9d22737800a0cc9d11002c2720029cf90c7d00e39e427374c9cde129a25e753400b09b9d2273782a674c800a75885020c7836a09c8ea24228eba3c0828e00484850c7c00a758831e)) (q (ReplayFast.packedGroup 6 0x78e44ef98792ae962a2a6327a68a054a68e165a61e16ba5e618fa69696284ee96889ba1869dfe78883321149e2d13bc15211e84ee78749bb9a4a5a113bc53e32e8152327816e11e9bfa1f49e3a0a885da8b9a64a3c98f323c89e2a3c48b920c7906e13ba5e226ea46e9388b42006a5b69a6e4ee1e2669716ba61e979859614f96ee699a59e2b8816a32e84521f480966b39ad601c8ad28fa8b720c1669302498699a3e58a99d668b16ba61e4476687803a6830cca08199fc67605da61a0748f3238f820599ee58a8a9667718f8f1b07681f53b4c9b63c68ed199cc4521db666f2e1805a99ace5640d6667238898d998c84e232665f115876d996cbe635e665702e8219994c43e1db664f2558b11992c74a7809e621299e3d991ca3a29395d198ecd3e98e66431ad80ba08764cf9338cf198fca6a25d8b1588acada1eca2298faca3a8fa89b598ecd761cf9d1198dc96a2c466330318219986c176986662f324a4f9913c0b2913662b3848b11913e44e081662718f876d988c1de18981f5987e58a16c863e384a61d935cad21e1a4d5987c1f62b08cae35d661b19da2e513ac9b63c684e9985c6720c4a011984c84e3ea88c9983cb9e25e8839652d93e3729949830c3320d3834a8115ab70cf83428305a6b69a86961a096b969ad67a1a1992164be60e19e869259f56935a49a6a6ad868264b5693983994619d9691983c68a19c868e5be660b58597560899479981ccae93e6573552822e5a6574b95c9749979ca4697947d326787d23f08fd22e48fd6393907206787d633b66036bd822e5be65ff2f9836597dc36602765d30308135941e5d26aa49d7366a2f233c47d326789d626e87d20678e6e3938fd6421a5051f4c7d21f8a5f597ec03e0c165f73f5a5f341b8ced97bcf2a428a3b197acd9a4148afd979ca3a29595fd978cad226d4807209880628a65df30683d5976caca26d4ed31868ed1966d60e966974d90bcad221fa42e26d65d7587822e5d765d35b4822e55f65cf59ba5cb08b9519971e59669565c311e93e196fcdca96365bb08d822e4b765b70cc8491954c33e0d2a005868e1a2894e552894a115954c4ae12d9f41868df5a954a1a196ccc9e96365af2f8a5ab2f9809d425d0962bf65a701c8305968d5765b282264f8659f5bb959a0899401966c22651c65976928dca696659332d8cba4fb658f2b2a471958c16e8b9655f958a55d962c5ae058655b559a55a5ac658728ea583327a57f2b4a47195ecad23278cba91c65771e189b195cc22e582546f089946d5d1d6066ec822e5d156c79008d9155cd57208b96c595bccea2c88afd95accb632e9581959ccb632e9aad958e56252f8236584656309082265d4655f4c0933e08b9475956c2264f565572548b11954c4a684d654f3cd90ad3c6cfce3c6654b2598b11951c67a8b965432b081f588ee23a42862578958ef994fc7c2252884194ec076168818288565373038dbd94cc59e331a501425d0963fe63d3010a3d194bc5665936293167a29194acc662c5644f91388cd949cd3a1a08d91944e512360652312785ed947cf2239b651b304a51724f88f9944cc5a349650f24a892e62246a718f8d3e07786a6180650b16584561d965071f38ced940ce1a3f164ff1e1a169088ca260884fe732d8ce938bcfe600e8e2d93ecde634f863e35d64f7109876593ccba234b64ef3df8eb593acdc68e564e72e68d25938ccba1538ced937c7c628a64db02aa435935c9ae90b8885934cad2883a42e26b64cf3e19081932ccbe3f690a18d9c15e299a365931c54e33a64c31f088f192fc18207164bb01b81b592dcc0a36c64b32808a2606e64af2f8896e32250931ec909192aca7e2e685ba34b64272b28a32248878690963a72dea3a5929c93e87b62a30128b7a8a864a301a81b5042c03e042649f3768d3e926ccc236c6497116830d924c17e87e648f28981c5401cfb6401648b05f81c5921c0b208164831b8821591fc9a22b189ca225809d91ec78221d647775d8d6607d4ecf1e18ad23b389b191ce32626d646f05b854a067646b4278b9226d643b252a439919c18687e646332489ad917ccca1b88dc1916c632350a2ed915c6d6914cd4636d644f3ed8e8d912ca4a054a299911ca1e34b64432a68d8d88ac9f288a87f190fc7f63b1cec626b48eb23a88618e8c5668e8643b1f088f590dc7b2231621388489ad903c07229d8ba290364338ba88c190bcfa63f2629b2b28c9e8a6642b1b9a31d88ce23287e642726c8b923ff8afd2a8caa242a63e3296a2d58eaca5a1e889c98e7ca0687e636727280961e8630b8c289ad8d6c85e23c626709ea266105633b21388c58a9c1de18c81f58a6cafe88489b588cc0a22314e3734f8db92ccce362cc61cf34e8d9186fcde286f61c7324a1c186fccca75fcd3e36d5ce3302909b34f8db1424c84e230508f2e88839422c7c220c487321c88c23ea8f9941eca6686f50778e7a3a9391ca52391506b29ea3e1418ccbe8d6505f150a1c5416ca3e) (ReplayFast.packedGroup 6 0x9b3c4d67856393458a39263b5d3774d82e20ac9ced74ddf9a0ab9d359b2def21769e999b1c45e1db66c30ac82be7b166bf30b8ba99aecd3e35e66b72ea8c461db66b30a191619abd4e608b96397fac8a22635ecb7fa9eca0cfa0b19aadfb60e59da9856e6aa463605781585e2175a041815e15a177a055744cde634f863e35e9d129ab918e2f992119abc6b23798d3e18f9d1217d8d7a9aa8be648d8de618f8d3e35e86b274485f69aa8be611e92599aad19211e91959a8e6a2111876d9a8cde634f8dba18f8d7a9a88c3a9a9c0962fb66a3379a625744c63e7448a1e3798d3e36e832e35ea69e1db8c3a10c8bee3088942217811223d669f9a5a68d967e59e938e4e2090822e4c76697379863e34f8d7a8c7a6067448a0e2808aee229a2be9a4c1e6272668f0cb809d9a2d3ba5a68236672667b13b85c9987c20e1724f1f3f48f1e13c5f530c4a61d7b8deb67d4833a7b85e6f12d9e6d99cd9120c499c9992c2ca79d661f0f89e9596fc1d2986867696f608f987a64a82383327bf664b0ce83427af661f8079fde0d39e99983c5467ba6603980a60e7c084d277d660f13384ca791660383e9e361389ee996fcf263d085e5962ca5a8e561cf4bf892a57a5cbf20c82fa20d420f16b910696f913a16ca58a482820e3719216372921248684561afa6255a9cb9e94f420f962920a090820e02590cd083c20e5a987ca1e856a7962920a090820e43396a61e88b9e48456a7114830601c91f9083e58a48282420834a9332da1cd083d0ce13b8a9275889ca050a58a48289a216c85ae165853e11496a618f92160838189286cace2bf420f28681663248a4a076809672f8cea41b9082408900a0c7819e00fa60219186be08381362418afe2a38ace3649a21980c76e08680be2188d4a2b15cbf32e91ed5a9c59613ba5be47b8a927588c92962920a29285b2485a1c241b9082408900a72f96a65a8a42e5ab5cbf75ea28e486a3b247c4a9316c921616584ee96f8a0647b8a5e962920a2928ad614f8a924c593c286d81da75ea28e1cf874e07d93da4ee81428ec9cbe4284a9332e84ee281a58a4828a4a96f8ad614fa602983863e2a481de5a696a63fe90024088ff28eca1c25ad8c925ab89d237d814272f56a702596a62b389222bf5cbf32e816e3fc8e728e8819e1f887d672f8fd92a4ccba05b8a4a2b581f605080965a98ace2488afe3ff90023e78ff239ca3a206787e21f588762a48fd9983e1b675ea28e87ea64219180be025921a46f91f247f920234e892269a660329791f9979c9622f88c8996fe58a48285ae08b91053a3c5f647c4e8b3a38fb63a28ae202a87b23f68a92231658b13ba547296a2d9941c21e2af8a2224064d725e8b9e2104d8f33aa2f236364331a39a6b2fd87b2213a43236749f32318fb627c574b2528c0a321555b01c81353e8c7861ec8aca934a20e3e88f9e3e48ffe1fa8cda2bf49bb2e78c8513bc5ae98785b213b89ba559a5e6556955e962863e99d94965588e0e96e81f60258ac25558d7635e8c922f2a26a90b9552248a4d55b0cd3a42549bb13ba61e26e9209560c2264f3557340b8b8555bca06288883d26ec4ee962822e99d913913bd56e13b957214f89ba3278152090859696285ae987a5e65b09582371822e5d185b218fa60699da6724d055833278aca05489b62e490725d1a1c29638cb208b9d125d2556f13b957226e8c9e16ba61e979a58a165853e99e9a6a3718de6383959e941956e560a6761a1949969ae67a5b084ee55c89ba32785ae987a5e696285b2165853e18fa60699da6721db8426951a4e2941956e69a9581938d49e08d92e15b0e67a1d2874e1cf864613b957226e8c9e16ba61e979a58a165853e5b0a4e295a956e9518cea941906e5698e824088d9a3648bf22a7a6761bf949e05d820602883d5951cdca2be961e99d81f65308ac208d8f8e35e930657c8bca935a26a90b95e1941e56a3278cea41b8f22408a61a8eca676530556f95a958255b8dca5b1cd3a5b164e316ca60590bc07298356c3191822e94186be1ae824208b815293896ba4c6967a5b09e6a186809259356c33278aca26d8fc23cf8afa5b38d3e07d8d7a3e381ce0248bca5b0964e90b861a0c48a9a17c64e33278aca05489b62e490723f48e4e3f08f222b58cba05b905a93887d28b9803e2dc96de4c796f225e883a89a8c89941cc9e05497462b289b63f08f225d2816e8b9a676980574b99d96d55d1ccb696f557326e84ee96285b216b85968a9a67698195725d28dca5d194b25659bfb05d957d5d1cdca08b816e55f96e9568ce0e3e3557f8eca54e95149bb16c89ba16ba58a987a6765d149bb962a2a613ba61e96285b216b859626e85b216ba58a99da61e957859618f85b216b957e568847a1148092546861a8209eee0cca00d26ec9ba99da50526ee67618f815226e9e3a08b847a5bd49bb08b96f6186966e024a55d13be61e96285b216b859613b9aaa5849bb2054a6768a99af211ea55e18f8092639861a))) (q (q (ReplayFast.packedGroup 6 0x838ca022898cca86e606f27d8a1206e5ee37b8a0e20d3833281b60e383883428004f1f3c7a5e1835e0b67b38356835682f27d8a1206f63f7280a3f58deca7a01ba37a92e556f01b87aa2ea956d8ddcab693761a710e895a97460af1e18b7a869609f5f7978a6038cb68c9472f27fa3751c4c7121c8872e833471382b8726852470b1c287221c4872e82c470b1c2a09e1c9a1391c2c71a1c2a0999c6c6529c6682b1ea8835a09cd3e3038dde36c682329e81ba06f807617062ff28ea2fda07e81e08c824a5aa681f4f3823a4c5681b29e89ca057881606e68179ef8d3a184847a3b1d09e3d085ed33dc99e2b48fe107fcec61fa406732d8faa07f8a95018c0620008065339cce62778cf5a04cc12930630b8c28cf58bdccba8bda619a03db7e6ac9bbe32ea325a02c18201a85a20716807194865e4f763272938ad21e18c9e8c9680308c94059ffc7a227267fb29c812a2c267f751a82325d067f30579d759fbe3962808d3e1b98db59fac8622b141ff07f88c5251ca6a2518b099f9ca56054a5819f8ca062c267df06186da86d67db4b68232523555b25e95599f5c4029f4c6161ce4a972b790223f58a969ee67cf2558b0a27f8a0623d8abe08467cb2b4a5759c6c64a19596d5969cb9e9696653994823208e92f9994d4b609292d15d1ca465d165bf11ea5bd98ecde698e629b291a2993b3ca363b363a31a5a719134c4d29945ab70cc9ab564bcd8664b47bf295a3a11dfc77e1ef505b15290599efcdce9ef508b2b29089991ca569916483061a481413caee41367c705fa28d9f0ca728b667bf34e86569eeccb63646297268a2958c9e32626b67b724587b223048eb23a8ac521cc84e21c67b32139e41995c1da99562ef076a2ed9ebca0214c67ab2969d6137bc5b63308dee99767a732d96c1796e602796849a78367a39628cad749e5ae35e5cff2b08d79403dcce749900e7a282d273f679f0d887759e6c63a11187759e5cac218f81f59e4cc5604a9cce9b46033829a0320d39fe1829c3320d0a0a59e3ccce28a678b1aa876d9e1cd4235e66839a09eed9e0c4561dd677f11287759dec5b21dd67770778d422b15dd782d9dd60dca039272ca6627264ff242a4fd749dcce7499ed60ab9f819dcc17e28a676f07b8ac5983c47a983469f1a7876d9dade2a77d82a6785676718f87759d8c34280b649b37aa499422ca322bf4a9f25290891b0c6c214d45eb27087a5179c5ea2a785e59d7ca728b55053414a3b19d6d5120899385720c22e715c2364b65c47090930d708c6921a19865703dc467089c560d29c0d708c3367085c477209c160cf9c459d5c2364b9540f08d822e4c153ef50386764fb675309094c19d3c24252e5feb2ba8ae67fa674b0bd84699d1d9a6665996337299a1657d9566588dca6575c976328bf663d5c3f08a94e170adc3e72582a670a5c230cc9c219d0e73e5238246599673f08a823a5444fa32938fa13facfea409673b016a7373958eb19cccc5a11d672f20a80819cad70a1e196fd9c9c68669867232ef832588fe23e8b4671f66582365a34bbb2ee8bd59c6c66e1a4992570edc2272082a670e562300b8059531d6225dc822e53167178b0a6f5328cb523238ca19c4c66e19886565ae670f00ca6e56b2c6766b2670b3be840d9c1c0320a667031f98b859a5e6964c266ff2f083259becb5a2e166f700d83aa9b966f35da977a1a196219bbcaea2bb8c2e30666eb06680519b9cb660a566e3023a2559b7c91e5fe66db5f197be24397b99b5c05a3948efd9b3c2969adcb869a8cfee3b2669f9a5963652282424c266979a5822e08d92d59a5d4e2089935d997ca7e34b665313084ca7cf45131a08696594450f14489ee143664b0068279895cbc20dd840e8958325975e5d678d84d67ba65d712a84a677e62ef1ada6557c4ca728975e572fd8d95790c7b224588c5781c4321d85b837819e567c484b283c5b636d89b5a2459b81781de0679084ca7bd5e07126849e7815b6324389226d8611b23c89020478995821ca6232a9d617eac8221e95f9b29089162bf5d1342990aa3ed900a23089da2bf5ceb20887a15e4e5d66f15567559854615294e9559d56615797913a3c2861a39fa9363ccb636349cb05789c936ec63e379a6a218f8de634f8dba8c78e8e9ada08673a4e8f3a39f9a744a08718f8de69945f9b18f8de69975d1318f8d3e379a6968bb4e8f9a78e8d73ae6960274e8f18f9d1273a8e8e0f79f9a458836696b917d7e6c2d60af9e793a3c63e74485f67e68e8e7af9e9a7bb9ef279e838a9b291c610791957e6c63e17d9d121ac916e45c916282186727e69166107a081821dd12821a08b112917d7e6c67217691661079fdd3a3dcea0ac9d360b79f627e49f8e01e9f8a17681aa9b38e8d73ac5f67be9f9a841a11a806833e176838a465917247182a6107a0893e8c9223e85ccf73a82d60af82ea7335ceb99282e20ac9ce9992e64a73566d37fda0427cc833282f5ff77fd83360d29ea97fdded60cf9ff5) (ReplayFast.packedGroup 6 0x2688a5e0c886b24c4845e25e87fd4c4d33289286b23248a46a13957a15f863ea188cb633a906e42090224028a1a86b890e938932e07da5262af928e4c4557b2918ace4c596b65a6863e24aa1ae32d8d3a425900219186823fc957a59d533329193321ac96c65be8e0e18f8092a13a89659896ea165861aa2a96315bec57e9f9815232d8e0e18f8092a139e6a59c861a5be56c711796b6383863e9e5a84ea258cb61db8d765a6853e1918c925b153331ac9d2615f82424d0933232da7e5749c2424c55593749a89e08b95911ffce0e18fa8961db81f614985221aa8aaa8fc87fea29cc2a321559325e845e291a6221aca8a6a2b8cb6383863e9e5a89607d876e35d853e2af86463248cea41b9082408900a9ee8d9a2868d3a2fc890e9309591a2bd5a6383863e024a896547859618694eea2ac25e7d068a7552956a383863e9e5a8961a18cb634e8d76a28c53e9ee8c92900689f08b910992dcdf692d689b99ea89718fa305a24c152327a5e1749ce0e18f81f62b09d25a23c53e33a688b1a09095a21ccb608da8532b392eaa1492e1a20c2424cc686f6a89319a18c2424d068131a18a918bbd4fa08b964d87cc4361db5aa308d8242526557b33a853e8c852a7383a1a94a3c94aa0447b71ed928e49e817e8b1a7c675ea28632ea676050815e4a99a4aa1a9bad4a9c15e0508cba907864605fa1fa2b38a4655e9aa224a890ea1b80be4a95aa32918afe4258ffe34e8b92a18557b696854e6a8528f1ed927a8bb92ba18fa2864a38c9287c528f8b1a28632e8a4655e8cea420900a28689224a35ab332d9ab1a1fe7e668062ef4aea2ee324a28618fa1f3219a83e87c816e44861f393e90ee48492ca024957e2fba1f2496687b55f9405a1cc1da87f683f09091218bbca468b181da55ea28632e8cea420900a286890624a890e43ba2ee4a980be08688461af8c1d931c0be87e62878b19235872c63e87f47b71ed9b468a1a1ca9318c92a1e87b66d1a286872a872931ca462b39b0a21990529ff9b39872e2861ed9b465c4a1ca334a4c61ed9b465c4a2868729b3a29e8866334823694e942667a806e8de81428a68906243a82a1f09b2d8fde53a8de61cb6a0a1ca6c2a3f6324a83ea1ee8566ce683f6a0a1ca9fcdb0a32ea83e67a63f72918ace8fd61cb29ea1ca324a7f26cea87332799e9872c17632e8a46872815e67a854e33a906e3c8a61a8a99ac5872ca7a2918ace2b588666cea1ca286890624a890e5099b2e01b87c2a0a61cb2678a7a32e8ffa3ff90023f58b923fc87ae26ba3de338878287264c7057823694ea37a50963f72488afe4008ff232e8cea8bdc54e67a61cb5f28b7287262871ed9b465c4822e56f621332ea4c5414c9221e1a2122bf4c9723e89021f089951edc7b6414859a06086b28c68c965d3975e5d08ace5aba84e5bc8d3a8a1892224a97268c493398a1ccb62918182166a29a4258142191a3f614d4c97166a31a1ac8c966f19bae32d8a3aa139a4a6bb8c9e074868634e8d9242790a23d08b923fca5e28bf84c29484c97166a31a1ac818218f8ace2918236a13a2f6050a872325a312a1ea87e6ef9aea8a19b69a1fca462b38c9e90989b66b49b7e65a8fc232d9022949687b68fa42668068734f49406520946a91ac68632d8d3a327a46a36462f7060a3f614c62871a18cb634e9b832489095414d15618f90526a99a4a32e8176153a2866bb957e99f9bc636e86ba66580a68bd9471414ca4608da85a414a4fa324a2f66e0657b0578cad8bdcd3e18f8de68788d796e0d3d24f9940655bc54e8bd5053a168a46a1c9b8214f85ae4148142057956e6a8dab26efa57a696556f2918cb6484a5826a89bfa6ba50532199052299a7fe01b81ba484925a4b29236059957d414c866334956ea039052a1d680fa039a59414ca462b38cb66a489228c98afe673905266d556f29e806e55b81b96e0c8663349b82050815e92ea87a6dfa4266ef687b6a4a426a1ddaa26ba9bfa68f5a936a49ad26fe9a0192eca7a8c4806e288a82a55b812e0bf5b8306da4ba04a928e48489226e068734f493e65019bfa520686f4f493e651aa592a1ac54e9616867248943da18d9ce7819ae9a17cc92a15ca669fc6287077a6223c181429619bad781cc9e26d47b71ed9155325c6aa78149c78a1a2e51eec6ba36e47b7a159121053ca5e271414726c814e0518cf63f689ae21488561ee87b63268c962cc61c793e906e871685b18fa84555ed57a159857e66d557b558854e55e685708b92b9a14c9221a196c1a13c63e1a685f59c6c84a2138ac62ba95f969bc65e1949a6d9c4e7129c696f9a12d0421009161a11c1de89f68431b7a1bda0fe3261539a8175fcde275f61ff05881f5847deda6ad9ff9816c6d2351a059842ccba32d9a89816c1de87f601f807a05a84785de857601f842a046175a01d842c5e2176a109a0ed5be5c6d7120899425561d5865b682264fc55c75c695c6089942d8c2ca3a8c2683746ba83308e913144bd12e08e9179)) (q (ReplayFast.packedGroup 6 0x3c88f368459c9e825900a41b8fde18684162868cf200e8efe248890e2d7877d4b5ccd213d822e5a8863e569847a3838092845861a547430f0c3911d1efc1de181430fa168e720c395821ef817655fa59d1efd52e495430f1ed8e7213d8cd25a887b639c863e0c3817605087be4b5957e49547bf11780de1598a5605d8cba13d8ae23348df61dd85ca0a89256986847a3cc8f223cda116727a0960c7906e1868fde105819e1efa1c23bf8b3a2d787d655c52d76bd847a3838092845861a63a4e7339c822e44287b60c38e72a13822e2918ace050863e4b5853e165933232d949296ea586383956a1a18d3a55282364258522149a8524bd890e29789a28fc92f155ad2d6524a4e1552c68608da1661db861a11292d9524c5964cc853e18f845e38380929b186461aa9492552952a53396b653f54933838cb62918d3a9ee90a23fc8cea324a1a2441533318f86b255a95a653b940e383845e024a6c654786aa186959255052d718fa89696e8e0e08da4e21dd92d6112857a4b6861a85252d711784564b54e731ed8e7255d93321ac96154ccd332a1395994ccd55e34e86869ee90aa38f90a23fc909e3d081d24cc92fa32d8e0e18f9632544844a2f98d82324876e1aa95360298206278a88e1dd5333524933256654935578d3a1a1a7ba4278f420748e0e18f809258c951139cc7b60c3a85a39c5333189869a4cc4e7339c86b248c4e7339ca59e39c96fa10d94925b156fb274a59e5b1ca56383863e9828cb634e82269ee93ce428857e3fca25233a4e7339c96c669986aa5b9ce0e18fa6c55b1ca5618fa89614f96c65be8cb634ea7ba4288ff233a8c925b999b2383a1a15bedaae5b9c6aa4cc56c71919333383a6c539cc45e39c9a66672993e383a896024859661f96b65eb4e73274845e05a8a560508e0e18fa8969b1853e1bf85960248e724cc9a5139cccb634ea7ba4288ff239c8cea33c819e3248b7200fa1a240397894ccd99e4c498e9274c9d21a1869664f49d36bd867e667430f0c39152274830e1eda2a64cc5687814a0060d29eb94ccd11e4cc925554bc67605da2e63c8a1c6982533313d8cd24cca61ea2595814ccc67618f81768b98f2241b952e87049d30c387b64cc96ca52d89d298896ed274d6aa15f8a56219863e1ac975632d8d3a9f9973e5a186469ee90a23fc8cea324a24a2745687383a50a58d9686112876d5a1d6aa599861aa2a53330c387b64cc95765a1a622566568755786b2585863e38381d234e86869ee909e3d096325448be69508d7958cc61a85985f21aa949f0c495354ccc30e1ed92321aca2a64cc958218f933215f949e9678cb62959631527e60a4ccc6b28a9863e29593326729a52a25949e1a18d3a32da8a14ccc63e295857e4cc9686024845e61f8e0ea25876e16586aa5eb993e5adc25e0f89ee55a1ccb658cc68634ea7ba4288ff233a952f324949d4ccc0926bd98ea383a8961868596a2a980d452dace2de97ad445caea1f0a295420c57e9f943232de8ad21e1a3090c3c7b60c8830e43e8a462b390824458afe4008ff25a1a1c1445c922452508305b84f633491168a9908258ca1c1420ccd213d96a21178a4641b90823c8900a286890e383863ea25876e172a67a1918b9e01c8a5e8b9a53e5b951171598cba74991168928c9254ba1c1445e7e6a20430f0c884f629187b6334822e0c393325a896b6286892244556b71538cba4008ff233a9687324863e527430f13d8a46334933211796860c3906e3c896a2986a2a644356a3987a8955a1ccd258ccc92892a8990c3ccba33aa3de338853e15394ca2dc80720c35333291933255eca1a24a90b54cce2a632e8a463fe90024cc8ff296e854e98b8ce954bd082402a1ae42e549f383a79635d5333408a4e28ec940d4a9cdf632e8a464008ff233aa3de14f82369e092d50c8ca462b387b60c8952e4cc949a52986b224894c232d92a6117a6225278d3a4259493383863e191876d4a9ca462b394a62488afe4008f923fc8ffa40886b25308cb64b48e0e18f92a65278d3a949909652486468c8a50a14fa3d652252a718f8e0e1a692a69428c928a894894ccd52e1ed83222918ace55e845e44f933215f96322488afe4008ff21ac8e0e18fa8969e5859635d8c9233a8ce632d8b7a5905633024845e383863ea25a2a61db85961aa96314ccca462b396a22488e0e18f86b28a9876e5ad93325a6557b2918ace219a86e749857e5a189222bf90023fc86b255e8cea3248e0e18fa5aa360568715f8a4621993261ac892a86b972a912900232d971e3fc8cea32489d31e889d158cd6de5a1965658b83120f8a00555eccb6a18552f1ed83222918ace08b910a55ea62254b89222bf90023fc8e0e18f86b2a25a79614f859635d8c9233a8ce632d8b7a53b552f11795525628e0e18fa896024876e16595021aa94d2186952e564c3e2833557b9888a46a2186b25035333191a7a5414ca462b38c9e4144323564832243e531318687ff0c4a0510c8d59244f9332) (ReplayFast.packedGroup 6 0x561c926213a4d9507ca5a75d487b1e0887949fc1428a94e633518605051c146a118632051c22a05181fa561a4166b14147051857e08993be90599e9051c14649fa3e234f8de207e8226a0ea3be9558b124ef941e280941a2418db22fc8e6149fcd3e3789e4e993a3969628b12280890636c8bf267a9b3a3989b2d051c14607e822657193be32da7e65078a5a8efa839051e22690581452a1c03e552414705a8a562b8927e6c29b560518cb634e86866cea7ba296850242790a242a89062558f9e3fc9b2e33a884e1ec8c923e19d622a1a479370ccca1b78dc13e5ccca1b7a535051c7862b4899e074816a2958ae232d814539dcf9639d4df337ca555871ccca36c61af255850182bc3327d05e4f37ca2dd75bccba1568ce9749c0722e95c9f19b865e6ab4c9b1948c996acc7821e1a42e6a3572b5dc83e6458571f19b866666756a3377a1a9578c6661979929574c6ca18055a73778271565c22a49d48472538845539cd3e377a6592a8cd3a2a8a7bd524c6de8cf546f483943708a911d483c03a49d4e7301c8841398c84e295a7e63278152279a5e22308e2f3ed8fc933dccf66b0866e6bd4cf719486866d34c9b1979a652dddac208a9599214d14a2de86526c1410b9759f0a83a84b2793403b00ea7c218fa8461c087b600e8e620578142042943618f8cd29818ae207ea5665248e72569853e16b959653981d234ea7ba42790a242a8ff23ca8e3e51b87ca5749a3a48399b22678a3a33d8176145a3de33c884e2148f8608184823268b7638b55d3961a61a6a7546f9598df633a8cf251b8b7a67f55a71da877610d86fd398c7021ed863e50d803a07d8ac235e8abe21995a607e8be63988dba1ae874a574904e036a38602755d3219803a50d863e07d8ac235d8cd2573c7a255cc9ca32b4e638a9810a21ad2c248292566fe9231042c7021ed803a50d95ce219859a569814218f87760f7876a1aaa84e8c686b20608ae2a25957268e9a525e299ca4f399122b48cb60748d3a029a5265748a3a42790a667f8b9233d8e6288589b221a8109574c04a2498b7a3b35573050957215ea14a7c884a683f55cf166863e1dd870211587b5569c63e1dd81b607d81262b0809e0d88d79565d9ca9619ae539cce72694557360397fe5eb8a3a2b4a469539d7ae5e881765e2980e55f97a151bcc9e56981766a7543738387021ed53f75e2856266c53df28ea4714d2c17688e4e739599bb6a1a9aad00ed57239c80394b8c4ee11496f93f7c4ee4f74e732198cd23f78e724d2a2da3848a6a1e6943658095da1e193f610f8426545a45a54e92e256754372199433112809d4d2c866334845e889845258095da5398bb6384879a82b4e733f7886618fa2da3848a6a1e6943250d808a39c822651a943e727936139cc8661e68b12295a5563198d8235e8c922b08d3e35081f651b814232d8e72163822695f934950dce1204b8b1150cc8661e68456114843e109a45a50c822650f5433089946a50193ae4e293ff1e192e30c4a0613f7c8663348fde4ff863e8b68e125be876e2808a2e29a853e13b96b6191879a4b896024fd95d94b8c8661e68b1295592e234f8d7a4d5cc3636c52e30228ae250c94364b8959656295d24d595cd565cb7a01296c675b94db1e195954b8d2e26ac92e950dd3064bc95e20129d6d50ccae253794ce53694ee4d5c99e2b493554ffc866334a30e88996025768e125be879a13b93f75398bb682b4fdf2198cd25be84ee5c7863e8b68e125ad8a6a1db808a1e686465a884ee14f8cd251b93f69558bb63f782265ca943d4fdccb62958ae239c82264d2899e2b49c9e4fd94324d5c1d234e884e2a8a7b94d2d3fe6ac943539cc16a39c82262678ae24d493564d2884e1ec81d234e8cf63e0546f749946e72782265115d270899365727c7860139d6d5cacb7a0139d855c7d6fa13b853e2198cd28c3a22638496b61e696a25c78cb63348bb6295972a727a0aea1f5c9f6ba9b6a6accb7a5b1572b5e3a7e6600571f3348bb66059b7e82b9bbd051cd3a1a1a7ba42790a22e481455bec63e38487755b1ccb634e86868ee56b718995915a8c6b299e563310f809d585c82a2ed560b253a5d1569cc9e6ed9ae655f9a9d564c1de87f5583029953555ed11e08990e955ce54600e556b20587a100ec70207e8039552ca5605a819d54bca5e75848873798d7921ec87a2a28885524d4921a186766ab54936bd8692699540f379a6b9204c8121e8494725188614fbc8da2b153df10f87754d6ca069eb533304b93894bdd3ee1a186924f752f3582878657852d728e8a5658052a732e9ab13f7c2264d84f3708994e527ec9fa2b14e73089935937dca3a2939b652d7c84e2438bf67448d990c3c74a852403ba1687b639c830e00e81762d7940e938957e96e4b5f08b863e291a4fa32492a655e477f2438a1900ec22e05d84f633496a200e92d655f910d00eccd213d822e5a8845e0378df618f877617282a2443854e291817632e8ae2986a67e11e8f32)))) (q (q (q (ReplayFast.packedGroup 6 0x421803a0c89279326ce2e326497708c94810c8c322156857225d8066139a36e38299b525dc0661398a722c28322161857225da80a25f978d25dc06613983228db8e0a21cc57241c432301984e629c8b0a0c8914a25d895625f94e633a8c9e21c49b38a999c521cc66e32d8ad228e899e68099b668b817621387b221c8a966738fc226ca2a533ac0661398f1e29c8b0a452897e25d832233a54e701984e63c78a722c2914a25f89760c889a6a03507308c93d133acad228e89a6a0392a691c8cea05090728a98b926a4920f1e18c990c8cf1e01984e629c8b0a241914a25d8956a02897e0c88c9e28e9a026969a2e5e3878632d87b22de87ea88b8cf10c8c0661398f1e29c8b0a452897e25da80a2b48a3a0c88cb691c8cea050906e41ca2a64088b929ef8c9a1e19ad10c8db7e0c89815452cf1e4218ad228e823252093d232d8c9e91c8cea050906e8a990229ef9405421c066139906b382a36d3f3e7f26a04f1f139a75e0194f138bd9a81139c4e608c920d37dcfce3bc4c9b28e8ad226b49ef27b8c0a303997d27bdba23059995271c0765a9486b10198051b4c61211ea0ea359a0fd139c4e643a41c306085a207044e7139886917fcc2e35c44f3057a379139d20a01984e601b8a7a00e886633485fe8de815e13c85c28c48a22a0a897a92e44f30198cd200e84e617fa37a0578142483857201b8d3e21984f228e8ad232789b62e490723398b7282786d26bb8853077863218146d32b489b63f48f6a19486123c7873a0b5980513cccca01984e6334803a17fa37a05781424838d3e02484f26b981de18c95d113cc6125ff857263483fa0979b763d78f1289484f117fd20e15c8066139803a94e85fe1b481424ab8a3a9608cba48c46d300e806648384e694e85fe15c806e29e8cd2024a2a606ea4b241aa1ae32681661b48cba8bf906e3c8a2e66bb46d394e923117fccd2057906a4ae44e74828066271815e37d8142483857217f86d21398c9e9608cba6a383225e846d317f920e15c8066271815e37d814200e86d22b48c9e26d8fd22e48f6a41c8ce627b95a62148aa319094e527bd8060c89b6d214cc9e15ca2a24528322214861262583fa1ce46d317f920e01989c605780926d997fe2de8cca33498d28a5861e09786325698bb67cc45ff48385722198066271815e1e78df6050803a07e89ee139a58232c8cba6a98dde6ac845a892a0da18c872685d44e737d9a9e139809263444e71978cba15c8d3e18784e66b981de18c85fe33a8c925a89bad17fd0863da873a0f985fe1b49989139c61e05d865e15ca2e611ea5be3c98f223c48f5a13983321ce49ef019818233285a214c49c748380662718aa2334886607e803a019a7fe37d89c68a980924838d3e67fa0e261599ca68e878627b946e5e28b7a0fe9b763d88ff23e48cf227987ea2429a4a68a9acf377907527be24a69249c7019a2a6024920e34f803a2198cd215ca0e29ff8df6271946e8a58c9e8a883226259ace0fe81d21949b763d68f623a08ff28bf89ee6db8206377949241d996602c9b5d8a8cc9e2b4857234f97de5eb87868c981d219489ae27b98063f08dde52490763a0977292197f58a5c5726d998d26b997fe0978b7a0fe9b763d88ff2339a2533249bae34f8dde36c9ee630e8d71271c57207e8c9a86ba24a6a98cba05da3268bf89c66b3624b34f8dde88ee8261ba8db586bd8d26b99a9e186a5be0c4998aa099bad827c97a1ea88393f2cf223f25b77194a7d121ac86a4824e531f0894ea0a4aa314f8586928978921ad20e43a8572019803a2198e522a892c232d9b76334a2a621a5b77050a5864ab506b8de8b9e41a4aa3219803a0198e5215c8aa232d9b766d9a2fe961906e05090228a9a7be6b35b77019886600e8e522a88cb615ca3264ab546f168a4a12a8c5726ed9b762b48c9e1e1a3262a8a30a9599bc601a8b72168a495394ccd2057a2a69ff886b8fd8869018c0623948e992a8c7ca2b487868278b7a8c2406700e946e2a88065835e32e0ec5d773fca2fd3f2d06e8bf4aa308c8aa1338c84a3f84aa30519111220ccb6074868634e96c69ee909e4288f423fc8ce213184a217b406700e946e75d8146220806642d48c318ca84521ccae20748aa1019c146889a4160198d3e378a2d69628b122808a2e2418db22fc95da57e960221387b22b4878623088723eb8bca2e4a46235c4067051a41688995da57e961e293884e24287b219b8066905a2265768a4e3f08fca5808ad21e1a2393f2d06e32da41688995da2938866558857233a8c923e9c7a29ea4883051888223f92fd26cc14295d48ff382a555220c1462558b0a27f89f69938de2889a1ae991a41621995da580961e2b4878632d866e892959e077809218c8d428a995161e7a71a05089b23f08fca4088fa636688822fc8bca23f80c2044953a0f9a0d5892e41688995da86b96021e18ad29938de2587a6469ef909e2e4a23b26b8c9e5585d7700e946e05192e6051a41656f55c73e487e9) (ReplayFast.packedGroup 6 0x2488ace4148afe69e8ffa400817632e854e3c88ff233c8dc298698026ce9abe5f0806a3f38cea1a485162a5863212b87ce1f5879e7524fcf2918afe3fe8f22986854e32e8dde6534e531fd84f22bd80661f28a4667181ce2b899da67899ae2488ace267a4261e1817632e8afe0508ffa4008fd63fc87b267599de01aa4a214f8cf23f387d6256879e75947f7073926a2bd806613c81ce67187f641492711fdca4667699e22488ace90987862bf8142400946e3fc8f925df8b7a1fa9a921fd44f32bd806667187ca9ff4067073806657f41cb0728205019c06649f8cd267184f239495a6524594f2918afe4008ff2370a2fe324a1aa6af4ceb8429b4233aa2fd569c06e25e95a61eaa42d569ca7a17081c6288a829394c4f26718a7a01b8a4607381828c481ba14f81423949b226769b1232da5b1394c4f2671806e29e818206e81428c4853e0738e52569994e654ccb69619271653db426cc890e8a655a707391f513cc1ce6a299c613c845a86b44f36718cd213c4b5f2b38b5d49fc1ce499406707395fe07399c6019806e499406701995a53f2cc9e3f2a58e49f9ab9569c1ce49a406701994930739a89019ca4667181ce33481fa6549492499a0da01954933778d3e332a53a569949236c9ace2fc994d654cdde2918d3e67181ce334995213d85c206d9ae2a098db22fc8c0a6538a7a25ea312288884220da6be8868d71654ca4667181ce33481fa6ed99526c09a7223080656c0cdde2918d3e67181ce3348cca569949236c9ace2fc994e29ea37e0509b022b38a46243a29a2bf99023fe80b29845b03073926d653cace653a09e6c059533778ace34f9a7a33295a65248db26b399522fc9b26827c0b2243a6624018afd6edd9c63348a66057a37d6e1cd3a75f5ae3280a48d6a4c03e2799a9206d5acf34f9acd6b2c6966555a9b3d085f16a2c7b66c650773778d3e1ef907538bce2e6b29a89671c1ce6b89a9a90580966715ae30739adf08b91116a6c1ce02595ff00e9b1555bc14292c55471e195fd073c8c255b81ce5519ae26e1823a00e9a9a7c492b96a6dade6e29b9a6b68a72074a816a029a996e1c23a55b81ce9d780966ddc03a6e25ae308e803a55b81ce6869f1269255cb29ca80955bc1ce08e822a00e809657a46671978665073e41607385726dd41cf2309b8608e9ae257287ca905809655b81cd6e1c23a5519ae2905a80a2999b8600ea09d6e1d5461169ae251b85a237781f21c45b6b688a426691556f00ea7fe55b9ad56b8e4166b8558f3d58ec9073c1ce6855547551958e6e1823a6da9f1200e97ed6e1d546905823a6dac03a02597e95b1c03a5fa55472309b86551958e08e85865728b7a293803a6ed96c66da9f126b65bb708e803a6ed9f126e65bb708e92c16b7c65219b803a6b75b87905954616195ca2de958e2939bb608ea25232d866e75f8a8e9058a4e1f2a2a600ea36605080966e1a4723279a15894c03a0259b916edd58e905954616195ca2de8a4e1f2823a33d803a8d9a2528a596c66ed9a52327861255a62979059b69894e41616183fa02498ea5b1987d75fccb68ee5547563823a00ea75e0259545563dae22bd822a563803a02594d5563c22a57287ca3349ae29058bb62bd8b7a161803a02480961739556541825e7c554db536958d572dd7e572a2269059f122bd803a6d661af01b8b9e0c160db8e08a7a01b955a5a980d93f2ccba3f2a619827db6a08e803a6dd80966e49b8632da7be8bca2fd75fc23a00e9d7d55bdb866a58e7328e8c9e55b406725ea24a2898e720195d7f02592956ddc23a00e80966855b6b0259ad569bc66e69b55cb6b8a2262bd822a00e80965725b673278cb6900a7bd6d7e2d62809d7d6b9c2ba9c35ae308e803a08a8096579555b11695596accdde34fa3496a7c0c230490396a4c53e33c5a8f2558b096a0c1761a2a335675d9d65df980266b5a2f067a3728e359c700e9b1939cca1e2808b9e39c59b76b489166b84ce715e8ce5600ca4e8e957ff227879d5e3c96a140466719999215a8c9662c25043410a84a4d84c9b1e18c9a424c90a4244ce72de8ce5574ca0a2b1557f8db85c555ae222339554708e9295539db5a2de97ed51ac896272508724e8b0941cca722c24f1f3d58eb5370ca4695b4c6b3038dc1139d5da57e891a4bf432315685721629545019c5c28c4403b219803a01984e629c8b0a0738322272815e55a81ba05981829d7a2a64a19242488957e47d43230738322139806629c803a8ef9b39073c32201984e6219908631aa75e073a7fe230a8766ef41cf01984e629c8c6a9d7a36e8898f1e057a4768a981ce41c914b08c90cd41cc23243490f6a01a8164354f1f139a2260c890863c74c6b01984e62198a7241ca7fe421832207e8c6aa02a7f531ac066139886641ca7fe4218322334a36e29c8b0a31a9a3e6009b6a2de823251a8092635812e0fe825e7b55073019818242183221398a722c2a226a068f1f08c946938bc6929c94ceb67c854e6a24323)) (q (ReplayFast.packedGroup 6 0x5e5d7966d58dca6d157973738dd66f1572b58d980a5e8978a99f97ad4fde7361244fbb5ca83ee0fe98353bce26239fa7062ca848d3bac2867f44ee705f9d790eecdc60ee456399091bd0eee41e8b186b61afa5960ee874a1d084561128ee61588eea3bc8dca66f991e0a197953bcd9b264482865e245631588dca4fd456366f85625e54eeb7e99f660cf9e7d3b9d85637298610eec6be96586b619180a28b1a7c68de8bf20ee9a5266f991e32ea0fa3b983b63bc8eea2be8fba3ca9f7e238a3c268d8cde23389ea1464ee76748bf202882865e5820e1dd860e18e98620c483b27f88ee613e8f4217960fb1ad86be647a3720a19796083877618e98620faa0f98dcc6b61af991e9f1a3821dd863a618a3720fa979683ee0fa4f663831ad86be083873e5e5a5fe8dc43bb32d8dca67299b26448d3a36790a68caa3820ee8312615a3bb18ea5fd8e0c2865e2820e9d9637b1af86b6191a2c69f1a76614f820e1cfa37a37292098dee5960289a5266f9796674991e2918cba0a1a3722f98d8231f8c823248b7233b906e3b88f223ea850e8de83f24f680be25b897a68d9a229ec9a098dedf7a17783ad8dcd91e67498620c4a1470f89f5d83ec06a0bf48771e188756ccc1d205d86760815b2734f8dde09b527f2cd8b629c04f732cf8f6e3aec78a34acf723af422323a822126bc9ae7c0a11212fa0f926bc9ae7cf849a85149af12584a67c7478318f8dc68db9a7216d87761da864660a8d2a112a30610da512324a3828dca37a8a48d7a8a687ca6c9a67605fa1fa0278d3632c80d26cca4a62fc87823ae89ae4959232477a3d646b49af0508cb237189ae8f88d9e4278b926c0922e494a3d64764ebb48692064828d9e3ae927d8e0cd3e37b8c5a221629318f85b61dd8436112876a8dca29a8e053e718683128034d2b4f9863e37185b61da877629fa36e8f7a4fa7608d2a349a2926b8a42e2e8806e0d8846a8ee86b690f643308d938990bca7e16d8bae10982f6922a3818eee3ba63863df18f8dc616d876a1dda36e90b86b21af86a61ae92ba455a3de46c844690c642f4f98d5618f8dc616d876a1dd8a7e8dba42e4ae87be90f817e1ad81c60d881269d2643f16d876a1dd91568e0843290c642f4f98d5618f87be371a36e4ae85b618f876a1dda42e1ad8432455a43308d90ed90bc5b6371a3ae4f9863e1dda3de0d891b14f9c63e37185b61dda29a4f9841e10f982a48d9212478925a45fa40315182868fdc47a7e253e7371863e16d8d7a1daa29a34fa36e46c93e68b186b68f763e348f91ea486a3d649863df48d925a47892128f5c312186847a80353e737185b61da87768e086aa10c842616d93e68eedaee6019a4a6a9a38b097a60d4f9e38e8e282364f493e64d8a3a7186847a0979eed8e2e38a58e638f5bc8236501638b5ab96ce097861a1519f098e0d82a1bf637b18f85b61da877629f982e10da3728a6982a1bf817e87e9aba071637318f85b68c1a3672f8809d232cfaa40888c937ecdfa96255a3166a3193a4e41e3c6873e3a449af2808cc6330919e2e58a9e3498782324919246e8dd24668caa1ea91aa6cc95a2881a5e62b28a3226b8bf2304919602883de1158fc246286724588ee28cdc2860ed632f3028d3e926632303288f98c2ca7e34a62f700d837e0a55f177b09f160af9e7d77eddfa12e9f1d8b9c1da0865a8734f8de235d43231c083226a162a332f85198a6cd4218c8d798a5ccbe374909557ccd3e35c52f34bc95f1894c70237380656a0ccba1589a8186be61e17148cb23388ca279a441842c0be9f360db2888211827c59a8c45fd7366a2ea2345f4b1299f7160cc7e21e2582f16ca7814d5c0de4d59b4560ac5b60608cc614c5827295982a905936a8efa35e3828a5a609a55660c8786011982e2b48ec137accc237aa4a9781c22e53c5d733279a91759c6be36e5bb70608cc66d0c5aa14c5b332588b962f88c796c9cdfe3f15b2399e85c56c4cde29fb5a6f69ba711568c62a5685b0328ca5d949fca3249f5abf28da7c96aec10e0205a9f04ba7911f4ca521f44e8b2468e8969ac90a69a5a9b32fa4316a4ca3a9635a8b28da43d3b0c90a3b05a7b27fa44569dd426374948169cc15e27355d330295d1698cc0e92655a335095a1677cdea330a38a3488b9a16f59d71579061671e2060f18ce95dfca325df55d32ba885e24f95d28d64e630778632398546f291946d555c5721629555653c7ae93557c319f9a615dfcc9297653575df9b09317cc5e4d5577f24b94251b0c5a21b055ff2f8896222a55a7870a2125535493327a21151bcaca781527f2b289ad414c85e9454fcf217928d3f2c85e9464e53228889a23c4cf33dc902933ac85e24da4c12c8c6aa165a4f526ec45626e4a970c483b11fdc7c26a747d7327908a2c88ce51f3dd727d282ae7f544f36a6909d019c09601981ce13c9b169059b1913cc03a019c1ce29184f21fd8e520199a766c48cba1538fc9019ce521fd84f22bd80661f28a4667181ce) (ReplayFast.packedGroup 6 0x48591be47b91f2484918e29f8cc237a87c60c4916a28a828670b590790786be47d507b9f791ee486a29647d4fa309293d126ce67626c91f52a3cdca291891641e9e423ea8fb63fe90a62bf8a8e9ee49b39d28a96910817e87e80a2907864626ca5ba9f786ce02ea8223e8a7a66944fa39f28fa29d5a7d29ed891641e9e423ed90a6092a7be4ee507b2918cb62a68a8a4254fa39f29a2a69393ce67f99b2672891a1ec855a8ec90a642b8fb63da88c69f5884e615809a68549b39d28a96910817e87e80a290786463e8a7ca41e9a2202589b268a9a4e64499fe6858cb6401cbf61ec884e7f549b390786469108a969f2a7fe643817e87e80a228c89b268c9a1e4019a0526ccaca28c8a9605fa1fa028a41e1918cb66419a0e67e89224258d3a26c590767d990a6419007243a7b24018a1967ddf9a9c599f5643da126909a3a689990e32d8b5d688ca9605f9a0b034a1f941eca9605f907a87e4fa39d98fa22a5817e87e81da41e9a0a09293c2025810e81ba79141ee3520344fa39078fa21b892193e8e7662a5817e87e80d2076817e87ea74a2a58096043907a81ba79268d9a5e6888fa269167932bc8d3e9fa674b9d9a79205fa1fa9f9a5ba02ea74a4f667e705fa1fa2a580d29f6c17e29f81ba9ebc10e87e679339ea41e361a7929eb67d309293c99e4d1f69d9817e87e80ba9e4676791092092a5e442482a7662a58dd237292161e091f59ebe2a699d86ed2a5e7ae9d9817e87e80be03180a2907864643391be47b824a47da7c647ca3b242990aa8ca900a9f39206422892e24a810647e91fe33a809a2fc8a9646367cf0578a663a467af05fa1fa02fa4429eba79248267cb3748dce69367b709293c19ebe41e1ab91f59eac17e75e92199e9c24a4f6679309290cd9e0ca7a14f8552071807645a676705fa1fa02fa442907921a48290ce1af824a47d675709293d5732c17e87e8a7e73281ba16e9ab99d2c24a67c64778db8a72076815e91d644329ca3be4845f9b7e68bf63fe8faa408a4429ed48932688caa8218d7222487a19cdcfc23ea9091914ccc29146727371a5899c6c91a90d6717374866a2d7671307c941d930cace243a4c199ecdc68db66531a08bf634e8d9d991ca7621046971a5867e1a096411a5d62a1a597b1990cdca60158332cf983198ccb2a0a65da30aa9da18a2cb662f083928a2662f898a24e88d8b268b366230bd880e2eb661f0bc8bad984e0427f0838e7775e879849e860b287cd984c2e21f3660f0a5a6a22e049d719a8bf63738cb6275660b1e588a9981e19e81483927f353df15c8cb63738c9e4f7621701da2158cdc3f28cd65db327857e4f765d706e82ee06f65d32b493dd970dabe3f08fd23ea8f6a23182021ce622f88ba35596fc17e08456cf5ab96f211e96cd410c03a6d443ff410919a5f283fe50965bb1b9a41d5aed32200e9415199c66696e96ba193967996ec64a196967d015cf7e396805564dc1da45154e75399b95199c652199592707680cd202c80a1f1568364d968219d992596cc18205f86e996ac8d6218583f32da2fd60ecc7611b58372fd98c54fbc20a4fb506b60d983a41a9827382a54941ad83a41a8e1660f506b60e906a60994f141ad06a60e658f04482116ade58e8309ab67f9658f7b19f360ce9ea1960c55e010819d95fe14a7d082aa7f342db050a6750b0c2da0b09e8112bc4ae26b65771369ee995be56e12884ce7bb656f7c284b683a65672499a8b1e19a89950cb9640364df01b81a6937651b06aa51994dc01a9c1a2c209e651b0bb811a01e65170e08bfd8b2c59a8b2644f0db851987cc7b29134c5f1ada1f1221cd3e3178885942ce2295264f718ea4e32f9844a0d964db1078775935c1da8724ec711e8ec68ec64c32fd884e7449e5592ec9e623464a72418b118b5c1da2b9a2d637889f62808a068f5a1f988cc7b2213a231926c3be0f28c85925c18686d648735081de921648f381a1167d0849a16da149921e2be8a6647b8669f4291cc342814462f350862e35e628306182156e1c6826e15f3f04b83c623880d17c0e2828b34dbf3308dbd799c86e1f787896eac32e2fb480731c88062ed59bf6cb9ba23749ba95e5d79666f5e479c5827d0d7c35e9cc5e0f783a47279984da1299e45783de0e12a9f3e12e9eed12ac4aa1379f01783ddf677f84ae7835e6791c9e3a12d9e6591cc4e213584b2844646b1498d020be85c21498d021ae8ccd918c07a90780cd209cd1e2098bb54fdc01e4fd8059912cb4209f5acf0aa827d3b2ceca3b7a28941dd07618c9acd911ce22955643f1ada63190bca6a8b648773e788758f8c15e98863df1cf85c58f5cd3e23a8db18f0e7da797c23e08a930d792de4a13284b283f5e4b797849a79263830ab82d27e1637ba07969e4ef8236679637355792de092954d83ed19a08f82464e15fd3500a5c24f35f7f99494a29d595b97d9df667df9e1212a9f057dfc4d61299e497d9df4279a84b284559d375787e285d59bf6d49bc23749bcd))) (q (q (ReplayFast.packedGroup 6 0x2598ad670cdc6689919a68d951a8db99c26398d3e09b99d968dc6ca689818e1735a27166951a68d98e608b9a2568dc59a68da30e63b5a3768d9519691c2264e35a438b7938d68ee2de6265a374e38226689e2c659b5a1f687951967de36e8f0591f371a2dd1b2c6ca67d9a2616585a6466991e86f9a36373a49659c5a37925966d647c6ca67d9a2616585a2169919a647a1be08a951d647d19a373991d689da2699e99f568cc64a73e5a27689a41a67d465f32f8176197861234e9a2b11ea2f9689d9f6371a58a6c859fb63b8dce63c59f746b99f61b28dc634f8db6332a31e67e919a37585c690799d967dd9fa46699c216e99f643f59fb1b28dc616c8dba6108456989591b5468dca54746cb37199fa1b285ae643991a688da0e46d5a1f090938d683d1ae37291b9646c6be641d0fe44c822e46b584363b98e237298f155fd8e208b96691b2da0e67e8dc655f9a0e46699fa6418dc616885266878dce43fa58a46686ca63786e208a96611b2d19a2c489061b2815208a984263c897e64658431b8909a59a8bf2302a35e259965e59588b659646cb191986261686ca1b8909a8d79ce2610964a2fc984661381d205aa1f1687d19a371985e546a726636815268898f663ba35e6279a1e2c45a231b89901687d8ee254896663298b62fd88b5684d9025465a0f67e9a0746691ae67fcdd646d59fb16e90fe16c8ef646699f709191ad642d90a245a3c9642d8962439889641d90a3bd9905678d8b225498a5641d90a16c85ba46699e246b919a374990667cc24654759079278c0e545822e64159e341a824653c590b462990a67899f24668dd646b59f316b86b61ae91ae372951e67bc22e59c59e363999e246685ae1ada5cd678d8e667086e6676c23a59b59c367098f637598e9670cdce37498e566bc23e4e3591b08f9391642cdc6643919a6428dce646966e8db991f08a9519646c6da8da85c5643e58a13b590b1c0a67a17186da1b7951e08a9671641d66a1b998f1640c22a59b583b00b87e2016a66a2e3520730e8bed480e32203551ff65699963758dd2668a49e6694813227881147ecfee2e34bff2d88bfd397cb5a2e1902689883923db4bff2e1a6a288d40b72d988be02d8bfe3d58e5d2d1e2b6027405700b801e2d187de79980ea015507b027888e9db4faf0b28fad3d9c1266ae83c63d9901333a809d3ebcb621f88b469ad8f6d009c0268ab4fa306980793d9c3be9184ee30ac8b6200da6cd37dc2f234485cd2dfc36a04b98392cecc5a2fb4a972d8a60d2a3cb3a3368b7d0d7c7560bc835d290c06a141462f2f9862d1b0c1821b049b39ff879d246ca7633185a693c478f2d5878e93b8491232ccaa87f48b79cd9abd185e4822b0a45d142c0ba904450729f8a8d0eee4420eb92090edc7b224688cd0ebca4247e83ba96e91be0eea5ba8ff881a23283b63e88ad626c815e2a5817e87e80a2907864647d920603491f247b899e28ca782024918e0f98312185873a3d68f623d98ee23cf900a0eb83b2179908a22d850a1418fd90eec3ba48648cb0eea7a90edc3ba05f83b675e99050edc9b205792060ee8a429078a322b2921a47d8dd62328bf236b817e96ea3fe26c814287e80a2907864648591fa46f921247b8dea902916a32483ee0a189b637d83b5232c3ba4868dd692792150eeca9605fa1fa90788ca0ee80de47d85631ad80d10eec8ca290a44205fa1fa907901228c90ce47d91fa8c4806e158a7c614f85b6083874a47c921645a83ba7339b85232cfa2232890e24790ce02591fd2a6ca9a92e48cb3748fa205fa1fa028a41e404908a3fe88ca2fd8fae46f501326c815e4814faf1c086461b38aca28c8d8641e8d3a47c4fa32a59201290ca9629092012a3c5ba0714a4305fa1fa028a41e1918a423e88dd22a38fae47da41e1ad87826464faf2908fa2374901237189161ec89b2050817e87e80a22fd99022338d3634e8fae2e49b02324a1aa35d863e6704fa33e89219641e44205fa1fa1e083ba69759034048a4224587b226c814205fa1fa028a41e1918dd22a38bf62338fae3ed8b924299b023678c9232c8cbe64099ee8b199b9640cdc61e0a30a16a99ad404ca423e889b2057817e87e80a290786466918dd22a399e21e09a41290c91626c815e290908a4814a433e8817e87e80a290786463fe8faa4089e422a68a427959219290e41e05fa1fa26c81420578fa240480a23fe8faa7908a8a2a68916290864646f870241e50130288ffa3ea9e422a28a9a2458ffe2e49022290864640499021ad9079404de56404977e69159032a28a9a640991e8b1909632f98f9404de5667c9b6a696863e383a3b53e8c91626c815e050a41e1af8fa240499e2422a4263ff99da2e49b023249ab267a50133e8a5ba8ff881a24589b2057817e87e80a29078646641809246f91ee47c9206463908a18583e60c48ffa4048ee23cf8f6a0eb85e613e8739641e5ba6884fa31f29906375990a0248aa23e8590b206a3fe96e8a9605f8af2) (ReplayFast.packedGroup 6 0xa185463a39e7e7e287421299fa5610c16e675533310d86b61dc42db0b691ad416cf2287542db0b6919a1cc8dd267c42db18f82d939bc68e19e98210b6d9ee0e18dc61dd82da39b9516616854aa11988211e8afa090933283c4e6f63882db0b68386371876a1dd99ee1cca3061158436944916232a905a63a9512615938641a98d205b855e0108e6e418505b324916241694f253d92da0a1854608d948e1a8a3f653f505b41682424da505b05b916241680424e490e64db99d605499063c9505b458816e0909392439936e6758e6f94790590b6c386371877667b87326108e6e8c19a06115916205b843663a9856639938641a8a5667f804267596663cc831e0b6a46d681c2424e48dca4e359ef67b9a0648d94fa18f83868c182424dc59ef68199ee0e19a2e523966aa259c4568bc3861ab8529681d9ee61aa2c659959ef67b91ad67fc45e9d659ef67b822e54559ef18f83868c19c81552dc82711948d398c2364db47331cc919a39887826814e6346b873246686a675987ba1ac83863718e62591964a5939652523847a152863e2be82421dda0f24c3812267b9dc5398d1ae1cc919a1ee954a3989e05552c6b25524e631cc919a46b86a60e18dc618f877608b823653f92da11494f690091611ccd1b246b99fe3988386a0d87326c9a15a2be873683c8c4e81f59ff46ba49e67f5a0746c9a0675991ae0e1a89644c9a0f08d90c1571cfb233695c567be00a0e39f8960cc01e60c59c37eb82d67dd591b0b09cf5641cb926c058bf11e854683c58938f091995d2df7a770838e7f94ec31e18ec13b3d8565d294f5350c2863b346cb7d79f7a1779f7117fc9a22ada1fd0e1c3866248dc61b28d4246ca49e3309ce216a85b634f916217f8852330a826466a31e1baa5b287e918a464a15a03483ee0a19f7279e811a74d45ff34485fd624cdc60e18d423bd8d3e624859e09ba74246658931b2838635085be7488ef6641584743f981b08b91315d2c22e592557f7229c120ac9c31350cdc6350a2aa0e14d43350919a46b8e4f37491b9350c38616d859e46b8d42393a2ed552c22e53e4e4f35091ae0e1859e16d853e393954a5478e7652394f64b68cbe1a49516117a85a5b994fe1bf8d3a11e85163cc8f2a38f90a26cc8d9e0288bf20f5554b46b8d4267b91ae3508e4e0e1859e1b2853e3718cbe552816e292916208b957e592930e10d869e5b99652191847a1458f320c7974a91b803e013a542595574b05081522739661552c22e55f930e5b9a85a1bf4e4f090838616d82365234d4346b838616d8d4246e90fe0908386167919229283861b2916232f816e5528f323ca831e39390a24da936e4e2860299d9376050a65291b938200fa3d229d8b9694f554b32f853e418981a180982219ea1d1393c6ca0e191b21178a4a16791620c7918a463860299d8286856814279e9f720b4a46d350c6b60e18dc6350a65698984364e24d4316d824243f460335086a2078862a18043870e18e4e46b469f18a869d0e1c3863939a210e1d8925528b721b2916236e9d661d298be0e1a3926118236545938a01b900d0e1d54a46d86ca4588b7a46798be6248dba1d29d660e187ba4628dc61b2954a2dc91625d2919246980da0a180b276982d676358bf6249d6644c58930e186ca170554b0e186ca1708e4e5529a21622e2a699d86fd552c386464954a3939d6646286ca458853e44c91ae46d8a4632e9a8293e8f22324a5f1618c1a228a5847393957d552ce4e1ee9a213b3c6727e4469f10d869d39dd4fa05d948d39bd91a5444e4f37183861b2a36e1724cef458951662c804e33b4e47595965e2dea22933bc78675a812a0224a871e19d690e1da528b1859a1ac99c20e18af6646822e69743873939a5216699c21b29162371838653d95025448b7a9629516543a2de9428c9e4b695068d88ad295943873939a528b186b267086ca4588dc629583866119856618964a2de804e9628b1232d816a6148906616899e8b788fe089a22a4e043876708dc6694863e1ac838605081f62b08d769e89a0d0e1da528b1859a1ac99c22a183866109a5e5b9a7592a1d9c22958e4e694a2c61ac86ca458853e3718b1239b89063278a862b8816a33b98a22de804e1f48e765524cef05a8ae214f8dc632d87d268e82264de4a872958ced0e1d9c22958e4e694a2c61ac86ca458853e371874a0e18b122418e6e3278a8633bd6725958cb62de804e3918ced2a1c6ca4588dc62a198a22de804e0898ece4e4a63662e4a8705a8ae232786ca458853e3718cb62a187d2622a54a6264e6f3718b12241a58a29586ca458853e62496622de804e05a98d668b88fe62f438769486aa41a869a1d28646393a2c61ac99c21b2916214f989669798ea61f804e05a8cb60748d3a5528e6e3a090220818d9e0e183aa0e79f5d393da521ac99c23718b0e6834a872958c9e2b4a5e28fa8fd27338e4e2a15a5f59c8dca5995a531b285ce670919a3758dc68db91ad68dc84e6765a2742499db)) (q (ReplayFast.packedGroup 6 0x1448ef68f0919a3849592384a39628b89f62c48ef60e18ae6221951a52394fa39d8cba0c8893a921950a53f80aa3a248872c489068e58a2e96283861f282da0118226221966e598964e32e899e05b966a911a54a391879e59691621e1990e853451314491ba3788d3e09b86b246689720b689d679381ce59a49d714491ba9d78de234f826e1ac989125cc9d68ff8971275c9721aca75e4668ef668449733bd98f5144c5125618ec225c978e4668e12275578f56189723b081fa8f08ef6894951925cc9723bd8ec2089822a4668e1218fa6365e3938d25ccef63b08af6089822a25c919a10c8e1218fa789540c2da5404ec3561a7de0e18ef65238a526168a5a5989886382a41623fa54a564965e59680462b48ec1621e7de59a585b9f7a3be59a58370aaa0a1561ca728ef91b1540d8ee00e98b1161cac6223809d144c5121618ef646d4587161919a384a7c28b1948e275c3229529515161caf641a95023828586545870211b8cb62bd906a0b690720e187ca293985a4e285720fd89d622b893a678a7fe8c998d5275ccd2361983630998c682a89d6168a391161ccd2889838629395165729072458a392255858627598c5540e36e540a41654555038db8af641a866a4b69516401e36e32d82da8d7950223fa54a542950602b9005144c5123bd9586640870256182da6218066627e41659a58875619e5d144d5862bd851241a55932bd930e25ca54a4e245134668e120638d860b683863bda58a2c4863e5648512627966e62198da6178d3a05498a236598ee9119c95628d09e2e49abe647589f962978e32d82da5929662594857e60fa2f2949578f32d8b1296283862b78af60b6816a089803a6278142628978e439a63662a58a34dba636612589f0b681f62b08d7a2289f66612578f327857e1f455875e3958561bccc62e685a634b578f2bd906a19a86c60e18ef608f978e382a41623fa54a4e393764e0937e32d8d3a69a578f3bd838619a82da62098ee4e28d3a9ef8cb6162a10a42898c66168ff269a983e62c978e63555878b191994cce54e3ecc16e11e9cc53e4cc9e32e854e6a44e4f0548c9e1f44cef01d85052c1c3c611b4387230838525cc2da4df803a4e343870e1a7c246783862c1a75e25c4b078d78ef663b4973466919e0e189728d782da62098d663ca7be4288ff2910857260f4973467a26e0e18af60b6850225c98b200ea47667c47ef02e86ed0e1c7ee62695020e1919a08fa4164de48cf0f183c28b947f38b0a6491fbc3868d7919a545a22608f93890e1e42e46743232bd82da5418e1e00e95190b6c2da2c18322373919a67d8386259a30e02743870b683863718b0e62643230b683860c88dc62c398a10e1c2da37183860c88b121fb98ce25498f11fbc2da3718b06373919a1fc88ce2c18dce46687f20e182da3718b12631893a02743872c183220b68af60e18dc68db8cee1fb95865478dce32d919a67d951618f96fa1da8436319864641a8d7a34d9a6933bc2da371a4a51fbc2da37187ee393919a1fc938a233e54a02747f337182da8e58a0628089f62c4a58a8db87ca2c18cd22b983868b7a63663596fa4b8879a201a39233b47ef08982da371a58a01187b22b68b062938cd20c888ce3ec8fb63e490a68d587f21fb9162335986e4cc98d667e899e4668fda8b1816e48d53330b68dc69628b060c883864cc87866378dce46684565be53330b68dc6952a396281a1b619181da27d88ae0c88ae64cc98ba3678d369fa586f0b68dc6962966259a87869529659233c7b22c183220b68af60e188ce59c8dce466966a5bea50a10d965a41a8bf642448cf37182da8e58a062c18cd20c88af686da1fa02888c6233884e4cc989e41a86b661b589f22b983663c53332c183220b68af60e18dc695298ba3738bf6466933241a586f67e9199561c2da67f950667d89665454e4f2c18cd20c882da37399fa90593912c1d5860b68dc68da8e4e0b68dc65468b0663ba2de66b4b0739398ee39382da3718b066279a420b68af63718386561919a4cc906a393a50a62d832263d89266818a068a3988634ea2c6955986e6a698c9561ce4e0b68dc659b958696298d9561d58663b591f62d896a6915587647938e08c991e4e382da371919a8dba3965468b069118b1228ba50a62798ca24198b601187b256187868e6591f64782d9688cfd63f0920d3a2ce8a6cc5a0793a82d967fe67a0b659f70b68dc62c4488759ba52e52343230b6832246687ba34f8dc68e5863e2808b1235e88864268bee24e8c210c8c2da3938dc68db99f68e5a2268b78a026d7909a67fa8420f083220e18ba60c083868e4873682859ff993a2de30859f70b68dc634f8ae667da3968b581da27d8ac62238b1167dc2da37199f567cd66a8d79655393e41a0b641ff28d878624287b207f4d27943937e24893791cccb9634942db0b699f246b87321e08e4e4664d2729fa65e2878d2620c8caa1ea59f31cc9a2167bc0de027590720a8995615cbf62344e8f) (ReplayFast.packedGroup 6 0x608caf22b18a12085581f873960d5e3cb4a992577f4e69811065c1961645593287a645561ca3a2678ada1ec9a21556ca024265543318a5293f5ccba05b8fd554ecbf619a8d99549e456289a1d9541ccb6541509719e9095541ca4634e8dcaa2255030a1a1454edcdca930539f80f9ff20d29ea54e6e64260553970c48bf681d53331869ab5483c0ba96f51a702ea49141ac90a88c500b061821d391ce4698084a212d9df91fbe1b61fba1f9131c9ae131a57695b44c726b84c695b50077689db13e2deea81f83328024f8305ba4ca8ec4ec31b8a31d3a2c1de1bc4e479809e5a12784b27c74e232ac8aa628a4c07667864e6bd4c033008b263014b5f1949afd147c51e1ad91e1292c1425df49f33bd99a1276dd1e245c0ee73047eb962a1fd147c51e38887ea1ada3969118a06682451f1fa86a21ad86be245851e4e7993e651994a27682429f39529276c6b61a8994664e86b61a886ae648a6760508f9263f451f245851e9f387ea383863e96b89d732b8d81147c63e24586b614791dd14be5ae31f451f38387ea1ab86b619189da34e89d6147953e5488a46372a7ba11e90a28458ff2186a21214b94f1147c2424e593b2372851d275c9d654949db1fa86b61af89da4ed491724589f21a886b647149f327c863e38685b61dd844a1ab86b629298fa6078782186a48d292ce1a16d83ba1e0847a8459f0612fa0fd27cc6b644086b61fa824243249db090954114bcbe614b49d70909399245c6b647747eb24589d61ab86b61af87ea64c8a4a667816e32e8a56842a2da384998629a8a5a98d8ada65b999227699791fac9d61ad87ea47749db24287b22678ad21e18f823e7a20d1fac9da371a63698fa58a8428ade24586ae1ad8ef68b6a41628b8b1224192366689982663996a65d816e32f899e1ec87863e08fd62e48f8a4838cda1fa49db27586a21ad89da64fa41665049db24589d61ab86b619189da64a851e64449db8c389161ab86b619192361479915245c9d624586b654da41654e49d724586b644089da1ad89d618f8b5e083a30647849d71af86b647a86b61a889da275864614791c5275c63e37189da1ad86be275877627c8e463b08e8a6584ec31ad86be66a8e8b16c8b5d391cdca66949f337186b61af8e4627c8dca47a4e472d789d9275c9da114844627549db1ab86b6470491739186a21ab86b61af91ea47091c646f89164798a3a27649171ad91be1a891c61ab91c205f87ae16d8a7e459891662f81c6047a1f9276c9da8eca2f25244e770af9fcd391c6b69f391d92d7c0922754a4b66a8ef6667491705fa3121ad8a1a9f08916659997e290c90a0259971245c17e1ada31228691ce24591d5286c17e93149f360b91e5279dcda0ae9e81275c6a21ad88c645991c6275a3a646f49db37291de90591e1275c73e8e291bd25cc25e7ba48d30ab82d21b248c775985111ebc17e290477f0c891ad144c096144456319e851f32f93328ec451346e851215887ae234832246b82da07e80de25c89d646991a22b3847a8ec90aa40290a63ed90a23ca867a32f890e213877e74489e2276a1d6145851e231824e151a6f638c8e99275c3ae53d49730b6a3b242a900a4288f2a19e8cbe2928fb2613877e61248d323091951ebc56223080be8b9864646e9196931817e43f82da8ec90a23ca8cbe3ec918d158d1922308af20c882da14281868b1a1fa86da4c646680a219191ba15898e262b987e41a98e66308dfe34e8bf63319a3679590a63ed9a2699888d262589061eb8a762e5891a28a88423ee811a7244563468818686d864687e80a2931850a23091a60b6890e1588faa3ed8ffa4298a1a2778b5e3648d3a6084563213890e2b382da99888c62fd89da27996c2608451314491ba230832232d856261f986661d850a061a2c6608a4c6466a71661e456315886461a0a1b69958186607456334e8cb60c882da9ee90a242990ae3fc8fb63da856263898ae61a850a061a2c6482906a87ea4c6466861215c80a2630873a60f9a3669a8bf63ee98d2234989601c8a5e65345630b68d3a9ee90aa4028a4646882da286890e469a4c60619191144c32223091ba1448cba0b691ae46c919e46591a2291a3b234e867a2b390a24258f2a24391a693180be1fd816605f955a46290fe6759161144ca4e2308cba0c882da46b91964688d3a19e8ace6e043230c8a41646c43874298fb642443230c88e0a46c43230c885120e1919a0278b1224ea2da281a1fa158a1b50e1e36a3bd89724b6938e8e5816e32e8a56281a1fa028938a96290e62678b12241838623fa54a4e0937e2b687b221389f125ce36a3bd8af625c906a196823e5468e46952a36a401a2d654749733bda36a2758972391c23e54549d7155855a54649736c489720e1a36a952a58a275823e54649d70b6823e541950e8c994f525cccbe32e98f5144c512464488732a8d750c8c3229058ef662798ee9058ef62bd82da0198e1298d95010c8c3229f08a72466a3be4e2823259a4323))))) (q (q (q (ReplayFast.packedGroup 6 0x11d87ca03780591d0d27e3db8b7e71845d71c9835e14d81962d48c9204f80127138ab20bb812611884763d98c623129bde35f9c6e1c185d67919c2d1c9c7260a8835e14d813e31b847670b82ae0499bd51c9dc661c8c2b270b471f06a8161122cb6270b435f71d8196324813e2ac89a235c835e30ea34a3198c5a71b9c627198b5a3369c4a328906640c8a8e1f287da1c8435f12287561d087267149c7614d8196324813e0049c4e28389f65e58d220bc835e119875a71b871e04c81226f59bde0658b527129c2e12d82ae791471f71b853604f8012713819632489f62839c761d087565e58d220bc84662ab8a0a71888f266f88be6f7811a0ef9c2e6f59c5a0ab871e2be97c51d6d206987a27a306475771d85360658b52324813e0049c4e2ac8a0e36c8db60f09c4a12d8d721228c3a11982a20bc827e7198eae3369066328474327da395007c7e200747270658c922ac860e35d45370658c9204f80127138ab21d7875635d448f27d9541065c0127139c722688cae2ad819616da1c9065c13e065848a0049c4e71c859271989a232b8cd235ba26a717848e14d82ee96b847514ddc5e7198b426f582e21f8853609f91fa3ad453714d9c51123c0de04481266f79bd60b89839065dc7204f80127138a0a28489f606598d2714875607c9bee12385927199c4a12c872604b812671888426f581ba1f9819255447272ad8a128de82160eea1fa8dc83be06484620bb9bd5164c9a23448cad123c9f6359a395065dc720049c4e0b69c7634289a232b413f710848e04f9c7235b9c6a0d3819504fdc4204f834e71a85921c1848a2d4848e09f8eae41989a289a9c5e07c9bee26a8ca63239c4904fc01271382da71d87061c9813e3469c651c1c4b6712413f710859245880127138b5209d8ea21c1872671982fa6f59c2e04f9c4e28489f606ea1ad1c9cb52710859209d8eb63fb8e423ab90660b69c761238d6a71a89a22f48bde2c98b2e2198b8632987ca1e187231e79c5d1c1c1f212345930a99c2d123c48e71982d6714834a2688012713916213b872646645371299c49123dc520d282da71d801271389a23469c2e0a991620be84ee6f5919a1c19c5a1239c6e0e09ae63af8ea68a78cae71c448f30f8da20c88e2504fe26245882da7139bd226689a213d85a29c194f6614985e7128b6e2da8a3e3bc813e93340130049c2d122c9a200aa26a717448730e8c210dec122887435b2e18c760a6c7e671842931f287e21f99c5e5ff9c610a3c02e0398059065c2da3599c75004c48a268853600484fa71240130de875a717802a3ac8e563a88e7e898829a0aa853e0659c5212187220049bd600ca7060a38b6671b848e6f7837e71087420d68c4611b80de04b8291123dbd6717848e1649c421d0835a311846d164dbd62ad83de0bf85928c588e23108c2692080fa4d145936f59c5e28289f671888361f781024d4448f03781160a4c05a1f79c61004c7221649c42004837e2c6810e6f740130a4828e2ca80121239c492c6ca0e284837e0e09bde71b80d22388532718810643447230da82920a38b6600d9c6e0f29bdd164c7420d681260bd84620da83c20a48b6671b44872ad8ab22838a127198b62908a7060a4801200d9bd60da9bde04380d214c9c4a45b84860c085d21d0835a1bb809e574846d065c37a3ab8f3a0aa89a21c881961649bee0638161065c722065475b3ad8fee3ac8e560aa89a21d69c667ea87a66f587ca0068032066805d1d6c9a22d88b861f287a5175c02207c9bed0dec2aa268837a26885350a6c9a20a685372d58b4a717a26a71a429b0a68ebe3a9848a0aa89a20dedace09d802a0089c5e6fba26a63481f2714429b1229c5a13f82aa268837a39f8ea214da4220a69c662c69ace00a801a7179faa6f545370aa89a200080326b3a44a6f58b567199faa717448b1269c490dedc5a13f82aa2ad8ab22ab837a0a4a7060da83a26f59bde6088b4d0dec48a7149c5a13f8a0e14f8a1214d82aa2ad8ab22ab8b2a712848e89d80120a3837a1a0864e19f9c42175875a36d98225b545d72ad8a1208596bd122dc5a13f82aa12f9c4a1758486122801298c58d30d5833e71a49fb27d89f9014c22a01458cf24b9b59631c9a22b14e23148852638849af2ba8a0a2398ac5131c6ea87186f512bc4ae95b89ad12bc4ae13158bf2d9a53562ec05e014892e2499b8962dccc633086f962ad4720fd9995202c7da6124803200880a22a58a3147a41d627da4a09798055a0cc4e9994f731999681007c01e3dc584b00a984907fcad207f58931a8a2e1197c542197478f00a878d12ac4d612a4ca312d8ca11e4cb561e458871d3990d2d3c10e03240272d38025619c3f60fa91992aacaaa8dd55a775b95a5616c3569d8584f116a5a5524ca3a524479300a87910ede2ea0ed584b2d5a69a12458371bb851e1bf582f2d282790b9c4b212e9f590adc2e660b9f160ad82c67b542e70b999c20b382de7e042e779f9e760b99e8960bc2a60ac9835) (ReplayFast.packedGroup 5 0x3442930659c621239c420049c4e01482f26f5813e111844a03f9361065c0521239c4231c819604b835a6f7848e710801271380520bc9bd60389361065c0521239c4231c801271382f26f5801a2ad8ab22ab81228ac9c2e71682ae1228ea2898835e5dd83a6608a31671b40536f59c660659c666f5801a0b8848a3ad8fee2d0829271880529be9c6d0a4dbd600682e21228eb63fb848e710813e0d89c6a49f9c2d014dc660a49bd601480e26f740531239c423139c660a480de6f582e2014875699942936f5801a0b8848a3ac8e560a481966f5448f6f5848e6f5801a0b4848a3ab90661d687ca0659c661c18c4271980121d09c4d1d6dbd60b4801a1228eb2395828e6f78052045875a71987561c18c4299947076f5801a0b4848a3a8a2621c1475704f832e1d5475b0b4801a1228eb63fb8b4270b87272d88b85014dbd6014872671981960c19bd60149c42123801a0b4848a3ac8e560a39bde1d6811603e93511d6c0527109bd61c9848e2688a0a27d895e1ea883d1c9dc421c987591c1c70671b475b0b4801a1228eb23959c2e00c80fa0164757219889e6129c5d1c9c7ca710848e00682d21228eae4198012713872671b8c421d0cba63348d127128ca271c472700682d21228ea2898870714d9c2d175cc562eb45370e09ae5123c9a2718848e1f287de1e99c5d123c10200682d21228eb23958293016803270b40536f58012713829212380520a882f27199c2e2d8801a1228eb63fb8b420658b85123c9f61d7a3950a4c01a1239c6a2d2829271982e21228eb63908fee14d8c4a31d9c6e7188b5a9c045370a49c661239c6a04f832e27d8b16313901671b429327d8c6e31c8b15014dbd60a484720a6801a2ad8a121228ea23aca262395835e6f7821200b80e24c280524d3448b04f832e0049c4e09e8b522d09c721649c650d7c36a0f19c6e9c39c2d0d6dbd60a6c2ae70b429327d812e2c24197268829104fc35e0658b5204f801271387261759bd600687420bc9c66122870609f8eb63fb835a0049c4e04f874270b82f271985d66f581962d4801a1c9870609f8ea28988f6e0da8eb2395803214d829a11b47431759bd600687260d785360658b52324813e2ac89a21d09c5235f84da318a26a09f84767178eb2037812e0448e567189bde1f796211d0c35e1c985d66f5801a14d81962d4813e0049c4e35a870671a827e3a88eb23ada2623958fee1d09c2d0a6c0de04b829a016474300c87427198d1a31b8bb6)) (q (ReplayFast.packedGroup 3 0x7198b42138828204e9c5e70b80267198eb63fb89a21e987ca055cb420ac872504ec13e0cb80220099c662d084e20a08eae39989aa055813a7124027014813e0cb801271389a20be9faa717802a2d581960a49bee1649c7226a84e20a08eb23de8e3a00987ca022818e056429301489a2004871e7134197024813d014c1967189bd60149bde03a802e00682921f2835a9ce84890a4c13e0659c626f580526f780ea00b832e0a49c5e1f7829a4fd429326887a5014c48e71081126f580521239c4270b82ae0a4801a1228ea2898835e065801271382f22ab8a0a11c8c461c1c8f2) (ReplayFast.packedGroup 1 0x7138052009871e6fb413b2d8a2f5009c026719872204e9c7200880267198b42268848a3ad8fee70b8b622e08cd232b413b04f832e0088026))) (ReplayFast.packedGroup 0 0x130049c09009ccf22e140132688012)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(4,108074),(5,13972733623274500),(7,3699591022661129),(9,11442150190387240),(14,8812358572575),(21,3840672102620681),(24,10173236711006217),(25,13213634720287),(45,525161817821879820096518),(66,12943996514357),(78,10351427526348303),(81,2078722829643056168473),(83,8601511329632940),(85,24753123380773),(109,24736245896),(112,7612422758410376),(114,13479879285156878),(115,6765380976804383),(127,4088545417140809),(129,10066995192540174),(131,25952604724),(132,21381065870),(133,25543128214),(134,25543128206),(135,25543126158),(136,1182874106877147323383450),(155,17626477194911),(156,34426681015),(163,4758337853920645636),(173,31186837545),(176,12927329653257),(182,45154860),(185,9023984000853525),(195,2364666753505273346104),(199,219929),(200,59070508),(222,4637067168645206159),(225,26334344288841),(235,21380776500),(237,13483184274809358),(238,41759284),(255,8457466570416177),(289,16455818633902),(292,20075359784997),(298,32765143573),(299,32798502965),(305,2365695228162574212254),(308,16792800225813),(313,4330717387260207640),(314,548644650502140644844564),(315,28504847017),(316,6903811391202546714),(320,59091664),(321,17133872688264),(322,24607800977),(323,10911423485731878),(324,17477874295340),(327,25954172462),(330,49901751),(331,9023792653361296),(333,20218437193225),(344,4512334934207001),(353,4511425017161004176),(373,16317843607720),(377,11052161512006698),(378,32935873173),(381,49903803),(382,33468265096),(383,55408792),(384,50689695),(389,34288004767),(392,20968046359596),(395,34423010989),(407,4472889954560543),(409,6556823548625471),(421,4582213080711978536),(423,17624583206575),(425,66945723),(428,66945719),(432,8668230683808409),(433,49114783),(434,12942899437606),(436,2263045306429491670581),(449,4294759102606286991),(450,13081981837377),(452,9020143258632257),(455,28502731401),(459,26749511816),(460,2365677320418441392281),(479,45137964),(480,33470886529),(482,11406618723912196),(483,2960444330364965),(484,22276404709925),(491,17133874262673),(493,8459659675736640),(494,66945711),(495,65632443),(499,8177086256685097),(500,293118359199224309131521044),(501,1182774781673063344681),(506,17622434395288),(507,4582425427141536913),(508,10386267629963785),(509,16589229743761),(511,4618309484541664813),(512,4258660143545552521),(513,1173420042452980788973718),(514,1894367009587613733),(516,61186757),(518,34274623129),(521,8460290119529128),(526,15970888681608),(529,16383071298190),(532,128187),(538,4331348499397632529),(540,8454161163383327),(541,7515246992599323721),(542,22841335521357),(544,1182883713795790498335),(545,17625805859516),(548,4620499252451578010),(557,3876132708717076),(560,187),(561,13285986214444),(562,17144082412696),(563,32124526239),(564,6626764510218761),(570,4512023976262841487),(572,16383207118022),(573,14321487285390),(574,16383207117966),(575,63292111),(576,16383071587470),(581,3391712454533980680),(582,17625659043497),(593,30252570313),(604,6477779881712169),(605,8953342545396255),(619,17207704499343),(620,27432946329),(621,11970670340647444),(622,4620181835306336937),(625,8494304916230809),(626,55937177),(627,65383060),(628,4583551325958077983),(629,17625534015676),(630,3392909145705292296),(633,6624015867466276),(635,8988468927568942),(636,16522919079982),(638,33611420826),(646,27824829073),(656,2069174949938034676270),(658,23397544542805),(672,8741143252119672),(673,2143357926891024847368),(676,13449243308358715),(677,2165429058339360262),(678,11760048774094350),(679,8495405637407428),(680,66970285),(682,8670226642187926),(703,12393708111573072),(705,4331877925146140815),(706,59093200),(707,67224265),(708,67224272),(709,34418831568),(711,196417),(712,9020487394746025),(716,539329297474669240650756),(718,16317842285228),(721,4511425015550391440),(723,23395376777),(727,4584114269460921887),(733,4041993467813983263),(739,24755145314344),(740,213845),(750,12814753958238252),(767,1895035234288684559),(768,25168269057070),(769,2346778278894571127359),(791,9023786602028703),(794,17557084270255),(805,2217904611242115932302),(806,2183831177381321289),(824,7519155002404807706),(825,6777925769837701673),(826,31998188233),(827,17138171851414),(829,4583551739885551135),(833,65389209),(841,3681986009454912044),(842,166695),(844,16455825723560),(848,6689092541111849),(867,1182883750152165175352),(868,13449243308649534),(869,13449243308645438),(870,13449243307596862),(871,13449173917031486),(873,2355858382102114153622),(876,17626477227246),(877,17626477227198),(878,66945726),(879,17626476960958),(880,1182775522677467684920),(890,17556950045337),(891,17556947698329),(892,34288812751),(893,8636208618234520),(894,34284612289),(901,65397473),(903,65389249),(904,8846147426546359),(906,10383794401464336),(907,4582425427116588575),(908,203559),(909,34426707134),(911,219935),(912,208749),(913,32797435957),(914,4476028846138249758),(915,572496398676731505160726),(916,16387099433670),(917,207625),(919,1025689331325168799241),(920,6061620636702751),(922,4638442666026172607),(923,3356812040319299116),(924,2310106167325256223),(925,4618309490581725737),(926,33468265108),(928,211743),(929,161567),(930,8950050333473947),(931,1783431688807345577513),(932,14869352755860),(935,207649),(937,201509),(938,66974433),(942,10386271933336068),(944,34290888351),(945,605636477998175472085530),(946,3746602165178009931815),(947,7893140344170540),(948,280906061057060826057562644),(950,8177645703238280),(952,1895035234691074575),(953,34276195993),(954,4618379853553229353),(955,7659993914521963534),(957,127713),(960,4618379853150577711),(961,28637738137),(962,13449243308622391),(964,8457467900231737),(965,215861),(966,49364628),(967,188197),(968,211767),(970,215863),(973,8455814585007633),(975,211771),(976,213819),(979,222011),(980,32130567823),(981,208751),(985,6239682897714825),(986,222017),(987,20217631100425),(988,3465321337369165358),(989,187205),(990,207685),(991,208709),(992,605635974511324186832409),(993,7732335187937758230),(994,12668020745261),(995,17625803758268),(996,2310106995448637972),(997,17626474835631),(999,213837),(1000,12735691432073),(1001,16797807253704),(1002,211791),(1003,3842321375841801),(1004,5588619562386745881),(1005,217935),(1006,4041359189191197233),(1007,207697),(1009,9024343485289144),(1010,16589230792334),(1011,16589230805679),(1013,3811435706829984263705),(1014,7588219999861902358),(1015,9021793737202345),(1016,7516303143849202714),(1017,6777926182836940856),(1018,188265),(1019,208745),(1020,215929),(1021,201581),(1025,6483688277953038),(1026,25549422222),(1027,31184719913),(1028,16383071312016),(1030,17624586352827),(1031,8456229592785449),(1032,211839),(1035,203625),(1038,8495816743920270),(1040,2291726484990699274271),(1042,27983483017260),(1043,17555867407561),(1044,16593392081550),(1046,7444102815021820438),(1047,5552520602782034452),(1048,5588935808879710742),(1050,11762526827878985),(1052,59089049),(1053,17555867402385),(1054,4511425017165469840),(1055,1718687760106383498283),(1056,2310108438563416601),(1057,30255718093),(1058,24206461151824),(1059,8775229330510472),(1060,22967089928777),(1061,310085877745176252185081399),(1062,34426711278),(1093,16933634019990),(1099,15415752819240),(1106,19344418847),(1129,23529861777),(1151,4331844941811089966),(1152,4294759099380867215),(1153,16455818109612),(1155,12047289496209),(1187,16589230019247),(1193,17487007117943),(1205,16521168482905),(1208,15490387104401),(1212,2346562741221358864920),(1213,4582214040905596432),(1220,4618309484405874221),(1228,8316454712404525),(1234,6903670653176275999),(1237,4331350711309991953),(1238,56979639),(1253,2365475180617698926125),(1254,4584116886454989352),(1255,7331292299418154),(1261,1173570269284148739119),(1271,2292092253344393748),(1273,6618723528498733),(1275,2309849608791141465743),(1277,665327331016819347974),(1279,1210735909372834765102637),(1283,34287485628),(1287,32808217236),(1292,16588824994448),(1293,15413589082655),(1303,8458432946446417),(1306,28642219673),(1307,11971014608316948),(1316,13238136261078581),(1319,2069175196225677579800),(1329,4041358912985783336),(1334,1959036363857531794456),(1337,4476029125313745484),(1344,6196235378906153),(1345,2292092597885236783),(1353,34426680991),(1355,32805065412),(1358,6886012573481468463),(1361,2069859743371461167640),(1362,6062590115496492),(1365,7188073526886969),(1366,34426707161),(1369,8737289582703159),(1370,605581031157650915618864),(1371,33191956501),(1372,33350322329),(1374,15413601681439),(1375,15971284705321),(1376,2069175196221913965071),(1377,1118157802722487996950),(1379,188199),(1380,8777913554014856),(1381,15418957774361),(1384,28639063705),(1385,3471452007208137568311),(1393,1583184770618934664924228),(1394,15486488490641),(1395,17075367153817),(1400,4041640791935057439),(1404,34426710252),(1407,16588961583812),(1410,7297001305481864),(1413,8742248280051849),(1420,14044723761808),(1440,4313336932911620239),(1441,9020142172265002),(1444,2347210625015013240895),(1448,32405565645),(1449,8494304916230792),(1453,28504848024),(1454,965136501286810178060304),(1456,605636407174237379394619),(1457,2069716193338273583135),(1459,8457055593063966),(1465,32397163665),(1470,30249676976),(1478,8457464685035545),(1479,4583550490847247903),(1482,1173216280181172070273038),(1489,2292093904227692564),(1490,6626775655276591),(1503,4584399468469748264),(1507,10281332988987913),(1508,8953353291247742),(1509,8953905211867265),(1520,1774244517161117179423),(1536,13238136257932841),(1542,11840981850137),(1543,4331350980835713560),(1545,63292109),(1546,33470901913),(1547,10281332988987908),(1548,22279223282185),(1549,8949980942916654),(1551,6777926182828798005),(1552,10915890115400217),(1553,11840996295212),(1554,2678969353654309),(1555,32399250065),(1557,6021282956211412494),(1558,6627320980855333),(1560,2272956331817464836757),(1561,13217237851665),(1563,9024342807637673),(1569,15487836451497),(1570,8950119052958868),(1572,17618139177119),(1575,8459665037875749),(1576,25945780782),(1578,4331348918165078577),(1581,8777908180835486),(1582,639448270425539156642106372),(1583,1025597638926957038089),(1585,17209721459866),(1587,4330647011117537297),(1601,4331669022240219273),(1602,4042416645032156716),(1603,17622435721897),(1606,6624015869563430),(1609,27689558159),(1611,6556271637200439),(1613,25810468894),(1620,513492424765025679099062804),(1623,2347211962708339753006),(1645,4330717391811289658),(1647,4584116891571782222),(1649,14252499100335),(1652,2364720687567690043964),(1654,7893138584672300),(1655,2356454056204053867672),(1659,53565457),(1667,11839102801951),(1671,4473633007070134828),(1674,295535712162958065968365078),(1676,3429354853588823605),(1688,17557086397103),(1691,8949636802314815),(1692,65383065),(1693,4584114684210496016),(1694,17625667178168),(1697,34289599164),(1698,1071787896534285455880),(1699,30255718033),(1703,4349823124611815977),(1704,6414433824042001),(1708,34289607373),(1709,16243075610669),(1710,26887659145),(1711,23376050819604),(1714,2069500231590309035551),(1719,13214566088735),(1720,33200091784),(1728,23380216818196),(1737,34288791199),(1740,19661703626254),(1744,17144215319190),(1752,8458432946422353),(1753,605636460900289430188085),(1757,4331350977608466463),(1770,32274487341),(1773,65367705),(1782,25952075418),(1790,2310319747458951711),(1795,29979926573),(1800,3357093515296004127),(1802,17622162800681),(1806,15349722413097),(1807,4041146698897313823),(1809,3104045583056256025),(1813,3103834476823723544),(1831,4583551040603061791),(1839,3898442266683994793),(1842,17138035012244),(1843,23658025513),(1850,31326309001),(1855,34421700763),(1865,8742248269554313),(1868,4618309484541668917),(1871,16455825725612),(1880,32805857988),(1881,66945695),(1883,6777925769841639991),(1884,1182775521370177563156),(1885,7588573703035973685),(1887,1182883750150548782136),(1888,34423800507),(1909,3537448883515848751),(1923,32798484533),(1938,9019863536265765),(1939,34288812689),(1941,6886012574018337839),(1947,2365583970761425308180),(1953,8177086250373641),(1970,6697973597102125),(1976,16799273904173),(1984,1913118077396995599),(1988,30252806801),(1999,32132915855),(2002,6196648501857317),(2004,6196510256812580),(2009,17617457840181),(2015,7894514733752344),(2036,4041782085629797904),(2042,16524542583440),(2045,15966568217133),(2055,16243347216443),(2060,8316179833707045),(2069,8175856285414963),(2070,34274631341),(2081,65383108),(2082,13286660984872),(2083,31721546797),(2087,7085346250894481),(2089,4257884074858010149),(2091,4618309484539042347),(2096,16243042310693),(2101,6903389177123722254),(2102,26751087758),(2104,4602414343716677777),(2110,7894516610652185),(2114,30253334161),(2118,1135567160955963372047497),(2119,8316454725247021),(2134,12806295414316),(2152,17624984518709),(2153,16589222912648),(2155,17067308298292),(2156,8741143252115576),(2157,49888918),(2158,2291294143144993040529),(2160,13238136269205017),(2161,17626477223095),(2162,28504831128),(2167,32274487441),(2168,63036049),(2169,12885122159762475),(2170,25028545501227),(2171,16245768166084),(2173,34418825929),(2174,41757838),(2175,28503520408),(2176,25550477978),(2177,27836912270),(2178,4041958353100893230),(2180,6777925769841634869),(2181,13837355266710),(2182,32936921749),(2184,6795936312805322800),(2185,59085457),(2187,13272833956532753),(2189,10351220562611727),(2190,1211282291755597259435166),(2191,25097518732815),(2192,203557),(2193,203589),(2194,4602343562664307870),(2195,199467),(2196,9981401530911),(2197,2001325298223685642),(2198,34423797915),(2199,30255717009),(2200,199463),(2201,923491852253352173572),(2203,59087561),(2204,13148813598863),(2206,14252499099281),(2207,49378970),(2208,25549422234),(2209,32262929974),(2210,5378642594998538279),(2212,4620639992484805785),(2214,67229883),(2216,5588936221332884502),(2217,95892),(2218,67236577),(2220,4330188594248491151),(2222,3751787190869576200),(2223,8812409389685402),(2225,50687647),(2226,13288005787801),(2227,10492233063878159),(2228,20493313791503),(2229,34284607647),(2230,59093185),(2231,34423030417),(2233,49888910),(2236,196473),(2239,6777925770109284405),(2240,9023786602033297),(2241,16587347292305),(2246,28636704409),(2247,66974398),(2249,1182775520544474558517),(2250,217903),(2251,34290918095),(2252,16593392079502),(2253,2787442124183145030158),(2254,11757088459230222),(2255,34288794799),(2256,620148162250453700139654294),(2257,2365695442640228162714),(2259,17625670316183),(2260,13833995626641),(2262,16383207119558),(2263,63292105),(2265,32408688784),(2267,67224217),(2270,15418974085172),(2271,4475183871451015304),(2272,9019311073282569),(2273,8493269950734990),(2275,8457052368192058),(2277,67224280),(2279,56966798),(2280,6767929773030943),(2282,15490524221588),(2283,17625667169945),(2284,26268053304887),(2286,32397156525),(2289,34288787103),(2291,25543128217),(2293,2365785583694237480079),(2294,6904022703862214704),(2295,8738875113827480),(2296,28639065753),(2297,2273154701721233337481),(2299,4618309484540616233),(2300,8670227180917398),(2302,34426678943),(2303,66940575),(2304,6477986309365289),(2305,25144671889),(2307,17138985554577),(2309,63292049),(2311,49888921),(2312,10351428197436934),(2314,34290884255),(2316,8456088404121631),(2317,11757088458445326),(2318,16589230019214),(2319,14250881662618),(2323,1465023086456757464880662),(2324,17626476936379),(2326,17624451872428),(2329,48053902),(2330,8706577228193417),(2332,4618309491118594597),(2333,30254907033),(2334,9023442317768749),(2335,2309849820167544580240),(2336,34273574554),(2338,14868144796296),(2340,41759374),(2341,49901215),(2342,4620181422986845839),(2343,66974446),(2344,12667106699409),(2346,9024343485272729),(2347,9023791840977041),(2348,33191962760),(2349,8989227832680129),(2351,14868151087752),(2353,27824827537),(2356,2092772303757417028),(2357,28504833688),(2358,9020487395008173),(2359,1163753641891091752231561),(2360,32397162669),(2361,9024343216844969),(2365,63275693),(2366,66971841),(2367,1921998826287383482940),(2368,8777846040658616),(2369,8388131031955086),(2373,6597182617747481127),(2374,12736898866825),(2375,159513),(2376,1483949446017396906406933),(2377,13449243307570735),(2380,17143548969655),(2382,27025822361),(2385,59091649),(2386,34423030477),(2388,9019311078529573),(2390,8736602394259508),(2391,8741138687139960),(2392,5588725115503012377),(2394,8949357888204312),(2396,6555171312399412),(2398,33350300309),(2399,9020143246014505),(2400,2584131375349496293393),(2401,1182775520544470100500),(2402,67224277),(2403,12184728448145),(2404,8949356814462480),(2405,8953353283629620),(2406,8459663710429280),(2407,7894102416891962),(2408,4041639699960348726),(2409,16588417880721),(2410,32132929739),(2411,63298192),(2413,10278584881795109),(2414,34271477401),(2416,21295282813627417176868425758989630996),(2417,8953905211834932),(2418,4473633003842852895),(2420,1182775522675853127700),(2421,7612010441550996),(2422,1182775521026579378708),(2423,8953350880059022),(2425,9023791840989872),(2426,605636407631978352910398),(2427,21388970456631),(2429,16245226299536),(2430,31184736777),(2431,32395845805),(2433,9023579756722223),(2434,8318177032639689),(2436,8175712672446511),(2437,6689092541111853),(2438,10915478337514015),(2440,16523999404681),(2441,34410429616),(2442,59089089),(2443,13689750181400079),(2445,34418825873),(2446,17556548190905),(2447,34418823825),(2450,10280714513697289),(2451,34418826897),(2452,13449173369910831),(2453,25547325073),(2454,17625803749549),(2455,9024343482921113),(2457,4331880128472752271),(2459,496791068624948602080260),(2460,4041781529419995691),(2461,50675348),(2463,4261370867760654),(2464,6626764646799915),(2465,6626764646799909),(2466,7894102414750772),(2467,53551149),(2468,29046966427),(2469,4041147118751076368),(2471,7892865466310696),(2473,32274471057),(2474,3429360144985380390),(2475,8455815419707944),(2476,6063264265689127),(2478,34426706108),(2479,17074570515112),(2480,6626770689217063),(2481,9023786602559633),(2482,13064903353380),(2484,15968197726253),(2485,5496927571111316484),(2486,2069753493177038569512),(2487,4330715180838440977),(2488,2001325298223685647),(2489,10351839440555526),(2490,4757809466641222660),(2491,32140284639),(2492,2346093309130715192360),(2493,20218434833935),(2494,12674015933009960),(2495,10492576929961482),(2497,10351222039006729),(2498,13795647298752528),(2500,32808217277),(2502,11757019067589134),(2503,8459665859435537),(2504,10492439491008010),(2506,1958964517782580133918),(2507,16039733698697),(2508,4277623623385174160),(2511,7893139516053535),(2513,4584399468471321134),(2515,8455127405181969),(2516,4581226814495800337),(2519,66962073),(2522,12114505257492),(2524,4439367835580972697),(2525,29851489467),(2526,9024336357843113),(2527,9023786602033325),(2529,34421700795),(2531,2347211893993713003670),(2533,65897108),(2534,17618138389137),(2535,9023511724126381),(2536,34424875745),(2539,21380014729),(2542,13449243308651070),(2543,26267917517371),(2544,59081369),(2545,25953123993),(2547,28639051417),(2549,2953787186055468833297),(2550,17132530509969),(2551,48062111),(2552,59089047),(2558,30239171209),(2559,28641955993),(2560,8457050468414495),(2564,13449243308357151),(2568,4474656107748732052),(2569,34290131631),(2570,3898583486015310984),(2571,28368253588),(2572,11840981860908),(2575,32252150289),(2577,96443),(2581,64072345),(2582,99003),(2583,55915125),(2585,4330502425338485264),(2588,28503522968),(2590,581164084056728811877968912),(2596,6129158860989295129),(2597,32397160593),(2601,2365767394060794421422),(2602,4618309484540090921)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33044,get4 s33044 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33044 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25b8e0e021845e28f8be230b88c62db828a13b85b208389ba0bea58a1e896e6a16813602883e20c5861a491924a248939e0cd833e7b443170c58afa11fe03e0cca0b90f8d25648c92be99f847a45493e614743177cb9cda7ca8afa1f792890a2c8c628f8c2e25b845e3838b6e021a2dea168262099833e0f8834a4e78afa45e92320ab950274191de04383d5099c2667a59ed27af8afa1779255099c8820cd9eb24e783822be91de45e83d60ae810e73442630989ec62209f3a7cb83822be91de45e83d60ae810e7364263098939e7da9fe62be82a645e42630cca08282ea0c67de8afa2f08b6649590b245e92320c5847e1208262099828a2cc4b6f5a18b6e82ba0cd2dbe5520cd9ee5231c32243f91ae231981928fc96e021845e3838d820d48c8234485ca0be862a50396e614481360f286fd25bc0861178e0e3158d821dd8d1225b85c90d4dab628f8b6e0cd83527ab4b6f7b683467a54a3f6ada0c20d5a11d25bc45e38387761db86463158d8234481162568c4225b897e021820e0f5862a35e940e1bf983634d85124cc9256498925e49393b649249d311ea0fd18ac62a9e149bf5369589239c8e67c2a02e0cca099239c8e67f8834a7a748e70cf83367b048d364298c26298922623488379c9e760cd9e811cfc3e217fdf6a0cc9f790f8c34a0cf9f5d0c6cf02274968a1a09755021c63e02140b73ab9df1021ce0e117873e5b986aa1aba4161ac877614f8522149859e16580b63d3831a0b691623b385fe70aa1a27d98c920508fd226f8a2a0f88086203897a8fca8a50f8c136403897a2ec431b02d845e383877616796e61aba4163d382da639966600e99d902dc45e3838776165859e5b9873e1a686aa1ab864690586b202d9ab6823831a0f89332129993e40c97ad0f8cf72644a67240c83e20d59ff90c6c31a3dc8a3e95c9ab623990320f8812a0d588d274a431b8239ab64cc84a62db90320c640b71178e0e905888202d94c60c68e865eb861a0c4974a405c37e7da431b405822e53b94ce0c694e9405d64258a963e0c6cdca4c440b7037825e6a7901640c993e1869f2e7a89e82766808e0c6a6c200da6d230b80b67ce50330f89d967a5838e79d501709790160f89ed22be9ee5405c25e2db861a7cb8afa7d04b6f2db967d220cf726a7903222048e7405a571220d91299c99ca0f89f527d79dae7f982b20ea9ff630b9ffd1cfd6e61aa86ae036a89625696e6220869a1aa86ae191a4161ac845e383853e1cf8522149859e165810e2398f7240c991299c99ca0f89f522349d0540ce5724058a3f28f9675405c3e20c4939e2bea0053dcd4ca5e2822e58948e73dc85fe117810e028a4164058e8623991dd3a1d7ae60394e258d977218681d234e816a0c485f23a18205405c45e043895a3839032079906641f8afa4e790165ec83125de507f41f964208b94ed41fc32e41f50670508be22ba832e419a1a23248d5623a89ae3218a2a2dc8a2e26f91fa41fc25e2399f067ae9ee641f9f4147ed1825d19d7e34e97a9419cafa372901646050337d98afa40591823729185405d39e0cb825e2399ed27cb907e7bd48e7403825e30b83e27b79e960e49e75220d6e61a686aa1aba4161ac845e3838f4e0b6a89618f853e1488526167859602585fe4589c2a3dc810e7338ece7d9a1a205081e63248d562b188622398a2a28b89be3f498ea61f98e622096653f4cfd208b951e54697465434fd359c966e5d196613dcc63e1178e0e36081163228c8230a8bb24458cad3d3c45e8ee4f3b0979f513afc95a23d4e3b3af8e393c0c9d25bb4e3b38e9ec113ccd3a0c4868213ca5250cec3320ce9f553bccc2e3074ebf80c9e9e0ce9f193abcdaa0ce9e09138de4a1389e1139fc92a5fc448b39f848a78f4e7f126849e7804e670d09e3138ee0a67f84dab7899e1a0d39ded368cd1a4584d9f556a395011c04658b4d7f601823658e4d1b10fa089342e58a8db816133cd36224a97ed329e13a7c9849a84046971a5a6f1328cc8e5d9976a19e9779323cc8e1a086725e94c8f5e6868e5ec4c6f076a1ca32a8c630d88d81312d81236e939930fd4d61e194dd240caba36a89012f7cf4e3f44bd316d8775072c8f223d8bf202881ca3674b7f9408b965644b6f08b95292dac17e06e4b5b0fe97752d4cf762f644a312684a27d64b2f0a697891a2df7e2cb868a09082265c3468b7df823e2cb46671998f722d486721a296d92d4d7c25af422328382212cbdf7e2cb824608a93352cbd42208b93212cacc4631388412c9c8e22624b1b2d082e209e4b076db87866eb4a8f04480d120fc83e6654a3f08b952126ae27228a499b0d8846d20fd95a37599a11d6c1122c147570d99ab60b647432d89f011c8e1661c8a1151c9c02a8994723178a051164dbb648c44e37c8849e7c1413f04f9cf5123c47a3c0448b1329ef10d7c182827435b0ba9d5d0a6d7a211e97ad04fc13e7f04293815a105065e1161269f41056c38e0e79fc904fc2e27a040530dda6fd) (ReplayFast.packedGroup 6 0x3c389e2277905928fd9b66bb4a175c988b65ce46171e1972509bc6e20618cca2bb895e92086160878ab62b08f5209b8b0228a4a0b0a99f2d26edbbe6e78bf666349af2e7845697941cb0748d3a1a181c90ede6522fd80ae0ed496f0c4847a80a495b2c78f091dcc59a1aa8436383877124cc3e62d644df13084de3f948830229d451d8c4ee1d847f70d884691f1c236439473f2588b7d1cccc3e534472f29c8b69181cdd237592cd17fc9ae03444a30fba0cd11fdd5e7d082e2864434b0618211086e02e0e39dcd06bc34a3048c0a06b80be9318a220618ebe2ae8abe086860601b86ed06bc4a211f4087460808606b45df19885427949f0e12ca0ed146c51a3758dd266a451b6678dce66644a33028349120d186374917911fc34a304863e02fa4c628881863af8abe08686321bb441709191290d2c0be25688fa40e8abe83641af5f397c637297d1021cdd6373980d01bc08601b863e8c185ae16d8bb206b43371cf82a60ab85fd06bc63e021a306383833635d834a06ba7950d2c63e383833635d80868c1834a06aa7950d2c63e383833635d8d3e76080868c1859a117876e0d2895a869813602f86fd0d2c63e383833635d8d3e2ac8086117834a2f9a30616b859a1059c0e16d806e33387c6618a7950cdc08618fa3060cd85b601b95cd104d78a5e089225e143174e783160cf847d0c5c3167cb434b1178e0e0d2808618fa30616b835297f84150f8c1b2937434b18f80868c185b616b806e2ec4337021863e8c185b616b806e1178e0e2eca4ad096c25a83f9f06133a1350a2dbea70684ba70942675a5992e59e426316ba4a101bc096021845e01ba38625e8a7a0d7826609880be1fd87c25b9a85a1bfa82a34fa4b6057a4b1099ce0e16d8731098c086117a386028806e25e835e383a7c2024a8965b9a85a18f85ae0a2834a2878a0a285872e05781e61ea8cae8f5883a360833630ba1a20b68262186826609791710d2c0869f0845e383835e8e180a202496e6a16863e25e828a29e806ea2585ae210a82a0578f069f39cfe0368c2e1ee83367d982da0988482099433746392164868dca2db428b46b83e24824087117a3ba18f8085096c4a27c884b68544087117825a0cd9ec6383828a1048416021834a0c59e962dba4162bea85a49585de7af434b1179a9e0d44087117825a0cd9e9638380860a2841210583522f2a6d292b834a7358882241897e25e895a30d81161e887761db9d967b3853e1918b3e1f88bfe14648830cd825a0a2841238384161179ec60c58e0e92ba6d20d29cd624c9e962dba4161db81369268afa5dc94e25f78312064883a5eb9df28869d810d2c45e7b18e0e2db812a90589ba0c54337096828a1178e0e10484169b4870203783360d2810e76488820af813b0df81390d2c3361178e0e0a28412105a6d20968b6e1c080de73482ea0d2896e0df9d9290581164e789bb2be917925bc2ea25b434b0a2845e3838412105825a22043371178e0e0a28412105a6d2096870203783360d29cda22082ea0db896f38a8f6d0d2c45e9b48702037810e25b9d9a220a6c204ece2a04e425b1178e0e0a28412105a6d292b825a0d2833226e87ca1e8a03a1f687e24e7812a74349bb383828a104841609683320d2845e9b4873e0b58b420378156409a26204e9db60439d0e188c01a1c9425b0a2845e383808610484169b48b420d48bca92b80de188825a17f801a26e890625f897a2568c361e887761db853e1918a3e1f887261464a3f82d833e7fb451b5f797da53497d65e7884e2b3816e21f8f9a3c8851a8a88cb242697e526ec45e383828a104841609685fe006a6d21888b4292b80de24c87261cf49331f287e61f887a2834472700c8b6299b425b383845e9b486222d08b6e92b8702037812a043873e2d887264e79dae2be89ba2e18ee240d8e9e3ef893202c825926ec7ca1f687a27fb47272d0833e770847e2ff87ca1f687a282d462311782b21cf45ff747833e741441711782da458841617fa0de0ac9f8517fc2d60a99fd9105c45e7d39ee60af9e91104c45e383828a92b870203782a28c0820e10485fe0b6a1a288687267ae9f427b99f0610585de188472726e84a6833a1921c9a17526ee09684ca12a1c9cb421c945ff0218e0e8c084eea16a58a083845e92ba6d20c189ba04a807204387a217f861a0cf88c64e745ff2d0847e23185fe28f83320c4a0b677087da3b84a3f803a03a11e87da48949bb117a6d20a887020378306220812a01c810e26e9ec6766813a25b8e2926ec61a0c588c749592462489249104ce0e0a2a30213ba85a962820e1179f660b6830604a841218684824958afa0c544131178e0e8c08306043a6d208382a21c080de26e88c67b184123bf8e327a0813a76649bb117a6d2383a30213b820e7d9a58a92b830604a807204387a225b9dd611f87da2be9289231c8c612ca68525bdd9a7b183727a848c778b833278844830cf834a1359e190a2c45e383828a1dd43174e783367b4428b)) (q (ReplayFast.packedGroup 6 0x3c1879e3209721410daba757503b066806e93d809d3a7d6c64604e770a99f4133dd2fa01295d5320cc825cf40d75a297360358cf64cd4e2f2db91ad309db8e6ec87866dc456751d84fb00e9449066c4fa06685663bd8c2537ec6f238ba16533dc0ae77a4c2713e819a1598c2626e873308a873126ec9ba0898cf6532942933dc03a0199415309e58a2c3879a85d86175cc86165d04b2353590e61e1932526fd0426c649bb56b803a570473308c86aa01994cd1aad30200e92ed159d74e565960d13cdb066c58caa1e68c826cd435b0198a810c3c5c6852419b13c8ef613c830e13e8b0e8e58a5a1e7a1761aa819a1598e762c88dfa0d6822626f45672c3a396296879e85d8566993903a3098bb6867a19226e94e600e87866de456715982262c3a396296879e1cc89bf2ed808a86499d2539803a51045672c3a396296879e85d89be1598cf63f78bb686494e600e96061e195dd33dc7fe0c8456754c803a54f419b2c3a396296879e85da62a159a14a5be94da0669d5e04c808a1cccfde02746ab2c3a396296879e85da62a1aa8cf639d8dfa0d682264bda1661cc9886209808a86499d250f47332c3a14a5be819a1098e9d0d6cb0e8e58a5a1e7a17698a8a062809cb272e89be1a1a1660d6a14a5be84262019fce1cc82c6864435b296874a6218826833808a1cc835a8644dfb4bc822637e4e7710c96fa39da0cd37ed48600e945533de3962818a022c386fe859876a1db9692643803a53146ab98aa3962818a022c39cb272e85661da96fa1bf842620194d1159e3962c3990e20994d113cc30e13e84f215986aa5839bc66bb92361589a491aac6aa1678769159c4f20c6a1661bf859e1dda59a11184522fb9f4295f93b645844f313c856633d84321db86aa6dd961217cdbca6bc9aaa1589a4d159d4b65bb975615996ca1aa8b221db963610796aaa2a9665159c5625aa44f30c6974e33d9bc200e9b926b595e665c8d3a32d8a92074816a42790aa13c8f4238f98ae17c82061118372833430f0c385652cbc36e7f3430f5038dba2c38e1e37e8ba68648bee3f79fce5398e4a00e91820af82c60c3a0cd159c4fa93e940e454856632a8bee1aca11645487ba3f79fce2cb80927f4a5a253ac2260a19535159e4fa3248dba1ac87ba54795e66e399726a585668144cf753a803a957456705b8646159a1c232ea14a41b874a3c8a44e83344fb8db952213e952a5d38cf68599bb61bc552b5d394ef53b92bd548e75e548466719986ea85955235489bb6495923274c9209548c4fa34f8d7a2fb915254894ef00e806653b5523024a1b113ec4fa54885b69f0982a1da87761bf8426845a57e2cb5523548a7c26dda7c26f055239f0974d546d6aa5bb9d325b244fb9f086b2546952216da14a8459fce13e9231548e7c24a5951f00e92bd546e7c2454550f1ff9665540e28a7f354ef51282326c554eb512822657954df265a185536d4aa52c878652954d74ca823e52a498b517898a86154cf98fa58a8e5879e29ba17657795ee1e19605532e63e962a3961e78a6e85d9b0e6c787866cf4b5f53394ca2d79b55534ce4a86454cf5c4975e19596f1532c66e1a19ac5531dcb272e8806539a19139de54613ba63e8e58e1e2c488268648e4a539803a39d9181399c74a95f4dab1bd831a85940b702d8daa0cc8e65528c06652853ef9ca97014ede472866539fa2a97c50aec2ba7a4539b0fc98054d4db2e2fd99594d1e0ce4ccdfce0dba0514c4c6821a39a653a1c6823a1530b18e8e0e9df4ce788b8ce54b8c6b690f80c6941527f1d38752826524b0f9968d30fd71e30f97552fec2965638bf9491c31269982865eb52270f984024ea509332695c642449df277906d2eccbb24ea83f60fb935d47ec40252050b3156a22275b507f3828de25d748031f0880141dcb669454ec734e8ec526bce0e26b50672cd8bb9048c1225a0505b01b907540ee5464b841e335181e1367cde23674b1b0068b1921dcad221d46d315086d140cc67668a4fd72bba3d5397c2ca3974aeb2ba93ed3b1c67a3b14fd337fa291051c18e0514fbf330a0e1301ca563f54b5b2d68c053b8cb423b8403f00f9e853e6c15297641cf1c081cd3dcc57216294953d3c42a0c143872fd838654e4f3f6f386566be4f0f60483fa63b4f0b113a0cd333c84e3334f0305fa1b93b3e58a4394ebf15b99b1333c90a90d455333385513abc6f269ba1653a7c08a7574e872fd83867954e2b48d99960a19805333c55616097a132cd6b215b94bd320c78685d4c43195866e5bd49c729e89c5070c06a0704c3f19a866e5a24bff19886566994bb310183f65dc4b7f3488c5635c8ab28d04b6b85e9f2e0ac9fbd2a7ca762a74b5b19a865664f4a9b19a8bf654e8a9a79545ff17f8a292ccc5a658d46c333186c12c7c6da8a04b031ec890a3eaa339277cf223cf89dd1c3cc0a8cc460b859870e85241e31b581e21824ab7557854255d455355d855253849e308d96ad277c50e0db85e513ac47a41784ea) (ReplayFast.packedGroup 6 0x5dc858254d44a311385aa08aa73e538a8aa557435b5f18c823c2919a4e799e5065c19a454856606584a211687121688359128c65a0658e9e128844e3a7819607398e6a2a9a4d199c062035806e159465b65c803a666456718b809d066c2721be8d461ef40d7018819a03541d785d89ba08a9b166cd87866c1419b024a459035c062916819a816865a83380d61a286725d381d685986661b085a21828195075e0ce19c82a2018a45a814836a2cc88ae0cb81d677a83ca8679fce2f08b663b28f5641d41d78338672075856650885ba1c441d703d80e6075467351c886a6d1465b916819a077865a88046677279b4e1a49a7d196cb320ef83c23258aba1ef419b035819a83398aa6d14273859865a199827230f9aca6d34667578a3a2065a4526d3465b5a2970e30f865a09c96c90dfc9b285d8b066e2419b06680ca77a419b03584721a2819a859837e4cd856662d85ba997a14a0bd85fa50893e2150a3790dfc0f203881d78619d5e01d8995035c0d6966419b080968a0e5a051035c0d61dd974e6e285b600e9bc1035e45a3468e6617d406303581da018a3968db8a5a87f40632628062066843a0248e2d066c0d6018898a06681d6061a4c687e837e83384066138092045a1862db88d10dfc1860df41d7035898a018819a0758112833a0522cb91dd101c0923ee437f076a58d075e492075845a83382570df91dd075c702154419b066a2c66b0a0520248ac1066c1d6066845e9b1a0ce4cc9835075d2761afa6c5018c0d6199a7de199836a01880d6262870e83381d61018bfe859873203183ca867a0527f3825619c47331cc867350093e251e86724be473377a870e03ba0cd101cc5e37e41d7035898a199870e833836a907a49203183ca7f3a19e81481d643a82572f08b66101840204180fa3b2a1867578fee26187ca205882a85da1922cfa6f9075c0d69078666924a0520f2a19e03181da3c1836a628818e26280621c3a0ce07e9cae72d9b4e6c59ac269f9b2a0959b362b48d3a8ec884e3a5909e3f8a24e075a68e014470f108809d154c55239d4667018898a03587328b186668338b762ec871216887fd199c0d626280621cca2c60f789022ca8b762d6870e500947a19992fa8148d3a0f7831283e84424d785821ce8f5a7f390220e48d95199c66651da7be42b8f6a0ee85721ce470f2dd8b5a85983de240873208f8c265668a8e33d870e2c94cf7566894a861a05203f83127578cf65444c270768f06199903a1e7a1763099042168a14a15c83b9410d1ae86180fe410503b0619cb294e8a7a0ee903a85285268fc8a8d46bc122981503b15c856a6024b772dd873136ac4420274cf711080792dde2c649d4b2b035898a018a4661cc49031cca2c664f999e65586562dd866636a999a42b8f6a1ce857264447330668732833876e4cc851d0dfc37e77a4733066844a115a0527f391de491a6b261a4063035a3fe035898a8f1806102bcb42188406303581da26281fa40e873202ba0ce2ec922601889022ca8b75240d2263c1879e85d89022cac3f62a89385018e0ce01887ff4cc8b75018c7ca0a8818e01d9d5e03e80610dfc37e7f3470f11087fe54440af1c3903a1cc80d202b4b2702294e233d9d5d240d9726598786662470f46b91dd02bd03a77aa49287ea2e62dd8a062888a261c3890226180ae861944a516890a50e4903302890236c470f77a870e02b93e24be855685292f20bb9fce2ca8b254bcd3e28fb935d02bc23e02b95f51ccd9564d19ac24bc84421cc52f369f99568fb97c546bcc0a981503b1af94321db4b270eaa19d262c0d607692ba8e58b128db8a062968a6a86d82121e7811685d807e2628b260279d5e031a19e0cba2d6814903a1bb84f646ba0ce11c83620a89f428668b4a62f9fcd46bc0fa0dd93a643987864e8503b981851d3abcea2898a24e5404e7716fa149094c12e97740630188251385c79e26ea1752ffcbfe6bd864a6ab4dfb6b09a7e56e9b4e15899e536ad99e64fa7be666419b1bba1662d6819a4c499552bacd3e2ba4b7765593aa08f95352ccc98e8619b8a51c89126e8467315893cd066daf66ab867266740d7066903a035404701194a601294892c8d4aa24994a5011c04201149bb579954657547332b0a05113cdb9200e9bc9065db1600e9b49035c0d68dba2de8d7a58a385879e85d819626e93ed065e58a1e7a1768db87322c8823e53640d713180d636a8b322dd843a833819637e84f208a87121698c8253844f32cca0ce39d891a16984f29394e7732097c537ee0ce5c387121698c8258d419716aa14a1c481966794b7719986892ccceae37e970d199ca7e8eb85fa61b83ef2e58081035c4c6330a82603584c619983ee1a28b760248b31320ce767f34b338148ac208a949e9cf4ac3655831246643ef33081826d040d70358f9654640d75bb970e13186665a280d62b0844e83387120fb8b312b0d50e5a244c753b9151035c68a5cb96ee5c3968a193a1660358c0a1318aba2b0904e))) (q (q (ReplayFast.packedGroup 6 0xa540072db9f42833805286482d6065a186001800e2198199014df422db800e014800604c8196814a0ce7f3836e0a98c2e861886672c9cba229a176124984a3a88ea61f2a62e3be8d322e99dea0be810e3d4807e29f8b1607583ca1d9860a4d58409075ca7e3bc8b4e330a77104ccb6e04c419b229880a85d41337d0a0ce86780060039fce0a988a685d813281441970488007866a0ce0039f420d38b4a2199fce0a9a0522ef836e2f5903e411a24e890a722001982d048c8a2003405f3ad8e422f64053757800e014a0ce7d082d221988a2229a18685d87de2db9849014c00e219a0ce8669f422d2834e757801a0b4982e3ad8e42077400f0178122014836200380d7049809d014e0ce0039f42065809201480720759d3e86482d6035405300381960439dea02480528619f4283387a285d81d674fa1920b587da8148b6e0dc8199075df4283384a2867810e77a80de833a0522dba6e1065c09e00380528619f42833832e814819686481d61f29fce0b5836e2d08b62055902640aa2623a982960008279075e5ae0754197814832e72c9cba73aa176065a19e30b81d6203882e0c382a20b3a6be8528d020a3430f07587ca73aa1762cb8199065c37606587ca12881990a3cfa228a419b96d984a3a9892a9c2419704c82a202041333aba5b5014df42833812a0278af604a802e86482d62418bca0cba052014a19e30da6662659dea1f288160dc808e85da5b61e3984a3a88aca422a24e3ff83263e78bc621f405300ba1922d082d601487ca205a6fa85d902a3a9a5b5014c37600ba1920b589861e888ae85da1e63c7a5b500bcc56641400f00383627579f4200681328618052864847e1f98b4206580de0449dea00b805a3968fee481a6fa867419700383620274053014800d04cc00e31983622fb40530d88b39003e0ce7579f4200682d201480de0248132861819601480920379f428339d5e0668b6e0038bed066c05202481327578b6e861819a024919d04cc0de0459dea04ca1920a387a225e8bed0a3df42757802e83382d285d99d22db93f504ccc562fb4053757a0ce7d082d200681328618102014819786487e62d087267f340538339f420148b6e861810243b800f1f282d20068c2e867a0520dda256103800e9b54053833a1860409f4207587a20668c2e85da19e2db8b560b4a64a4fd8ea2003a24e0144133757a0ce7d08af604ca19206587ca0a38b6e2c6428f2d082d20068eb23ad8e563fb828e9be9dea0c3a19d065df422d09d5e83382d22658c3686787a285d99d29be902a3a98b6e12441337d0a0ce3159baa204a1762d58af631589961f289060b4801a2f2a64a1e3984a3a88eb22b2908a8938e563ff828e3e79dea21f830e215a19e014c052814412301781960d6a19a7d0812204c8af67d0837e86182a281483422d28bbe73aa17600a886e0e187ca2d487890e1dcea85d886e049a0522ef81d66ae8c4677a8bd688fa19d0dfc4c604ce1920ac9fcd048e19a81483422d28af6048a1860e1a19204c87ca7f3815640a8ff687a4133864a18686681268148bbe34981d61109aba0df9de9048e0520d08b4a131a19204c87ca205a17604884928678eb63fba6f904cc12604c80820498da9131cc7220a81310d6e0ce7d0835a128c2a67f3440704aa72d0d6e19a8339f420d38b4a065805e97d809204a810e458a18677a80720d68c8a626892262c435b8339cea0bea17600a8359075c1d624a98cd0e1cb4a73aa176124886e4128eb50d6c0ee0d6437f1d09fcd0d6c71289941977d0a19a91c9f422d29d5e065978e3ad8e4287aa051077c1de2f5430f30da665048c12277a9fce0ac827398b8ea212442571f68789077cbbe81441d7a19944d04cc132265419b1f787a285d4197757806b01a9f41035cb6e458406b0ab9fcd018cf7232c405f018805e8db81de1fa405f018806a01780d61b1a4060659fce06681d61179891075da7e65582865f1419b90181de06681d6101a0cd075c17e963419b1c086c6154419701a80d6018805e1b1a406549845a833989296992761c6a16607592c218b819606641d783380be095419b88283e661a419732f91de0f998ae630838662540d70178566018405f01a80621b18062916806a024a85a077819a035805e065817e3c18cee0df4197916832ea16819a035805e334819662aa0ce07582a20bb82f27579f428649fce2c68b422d88eb63fb8b8a1f287e6537419b1b385f5017e85a916832e035819662aa0ce066818e0ee805e852854215c9aa9017c2a20bb82f27579f428649fce00c801a2c68eb2395805e62e87ca537419b066830d065e85a6d140d711c8672833406b01880d619992761318566065806a45441d7852819b2ad85563af406b066806a50d419b066917901ac06a16e9ae292a419b10e8c8283341971598272454819a06598b60d6891a61ba4aa298879a075435b0d684a2833871232085aa70f44a3128a14a3f19bb6160865a2988d2e311a605196c22a3854583) (ReplayFast.packedGroup 6 0x2a543870e982a2068869231e889e000809a0b68866009c49e14683760e185822d887e200943a70688096020844d0b1c3a60b1a13e0aa9f31113c1a2026805e02584620da869231e889e00082da11383851b0dd9a0ab9da91a5df2e0ab9fbd1a4c1a2017802331c802222a87a63609cfe27081f518bc02222a44c700081a2026849e0b6444f146837611384c61f89d55113cfae1139cd90e1c38685b46231f99d490e5c3961b043ab1f687de754421b0869fa5068c00201781a20ea43730dd851a16084a2132837116addde0ac9d99160cb362d09f35146c51a86244cb0dd84a298486660e38b4274380ea1f986210e8c0126f8838e70d43970e59daa0e29db50e5c3a20e59f69068c5aa068449f7369d56113c34274341a316081a1104c34a7bb849e77f434b12684ca78e41a318b84221138d7a2a98ab29aea29a3609cfe3118c4e0d2869232a87aa1a5813e20e865a3d486fa07d84123458cfe28a81a2058441314a8c8e8558ca610446fb1bba2723318a2a34585311a5daba2a780d11a4c08604f807a3c18cad0d2c62e108a6ba8a6834a1a4865a1b08c8e40286951b0ddd27ed838e80d4693311860a98486660aca6aa7da434b9aea29a73f86ee0d286f5199dea27a0838e76642c70b183a518be6ba3609cfe3118c4e0b6837e027843a049811207d8afa886883a128837604f865a5f7a6120e387e674343ab01783aa16ac45e50c437f0dfa17d0eac05e0ea85831108567116809d0eac05e0008566360a29a9ae8582113842231e85aa32a9cfe18b83aa04f865a0e686ee8eba1fd196d76e5de8dd25dc462f056860b47a91de37491c916ac0860a5813e0ea8159159c05e000858235e8aba9aea29a3609cfe31c842211385aa32a8b9633e8d121e9856603480ca23c8a2214c86ee085456723e815a15945ab0a5815a0e686ee89c81f688685aa14c957237d45ab2878705160cd7a2aea6ba3609cfe027812e10e811231e81f623ea21a056829632a8b96159d1ce47591da93f91d1154df0a616a14111fe0367c9834285742c70b182b27c2413f11f813d0ddc3767f1451b7cc8342810447f11f82b20b29cd9131e1968629f368119d567f18b4239744a37789d9a0d09db5124c39273d447f7cc9d520ab9fc111cc28648c439b11c839a7f2838a812447380da1620e49fb5103ca7a1a243ab6ae894a03443a77f09e820b79fa50e6c3a60e69f690e7dfbe73d80ea76a415b0569fca7da839e76a415b0ea815a0e49de50eae04a0ea9db50e1df2a0d0a0390dfe03e0d09f2d0ddde820d09f690dcc0362a5435b0ab9d1d0d3c98202589910c9c0fe747430f03a9dc10bac12a0c142d70b582a60af9f310b5de820b59fc10b3c0761a24297146995d0a3c22e4bf42831b9868909fc0f6999827b80f836e7ef427716e868903dc0f676d836e76a42570f2876d03dc372405400f0039d4e03d9cc1077ca3a934419b2d98bf9055ca0e2ac8db1052c17640c41331ae8dbd048cfa21dd41038db8b0e02240e751c947e372948101ac0fa245405f1d58001014c05273682ea7cc40530b582d2754402b27982d20a99cf5008caba35e401b02682d9003c1020399dd9001cd12360400301480060008c3a72c9cba7d0800e0a8a57e01a9d5e7f382b2864a62234ca6be20b8d0228a81263e8400f0008052001800e0069d5e008a0527f39f422268362049802a77a805e8648b620668d2a88d405f30e82f69cca62211a87ba016c8f6306402b7d088a685d8b5600a81260d88c3a72c9cba0f18b4e11a81da0bda2be864819a3de8eb209f8d56868401b7d080020039fce008a18600c801a21988a685d8b561f7878a3df8e5a03f8059008c122000c006003a19a04ca1927d0a0522ef88660d0805e7579fce0ac9fce2d8a0520d08bbe2cd9f0277a8bd640f9046898a24240b982e09d8b8200080229089e6a153a51a852405f2cd88660178b1904cc052001800e7f38c4686688667d0a0522ef834204c82a295f82ae75781de77a8036023a2ce3b5814a055a175052c02a05241df0f19aba1018a8e208a1ed04cdf4281483422d28c4604c9dea98b8ea25e38492757a1760bd81572088bad04cdf4231183c60449f3e86181de852813275782f60554133006a64a3ac8e5604c41df0bc8157368847104cc03203fa6e9009c02660c4053014800e7d081328649fce22888a6066a18685d8f7a1f69036055419b2d0886622888a6861a17600a825504cdf4204c8052867800600388663169fce98188a2229a18685d819a757a6220bd81268d6819611aa57e3d99dea22f97f9066cb5600a82ae00c87de3aea6e5065c12611a84763d9874a0f6414b891a2421de8b561e480160a089a6052871e79a41330148362001405391ea19a014a192867800e219906640fa24e8989f428149fce0aca289014e19a8678006003805275782f67d08b4a219a05204c9dea8b48ede3908bb904ccb4a6ae87ca208a1762ee802a3dd8789014df422d2a19e7f3a60600c82ae2d987f2)) (q (ReplayFast.packedGroup 6 0x2829fbd0a7c2d67dea6c282f402b0a7802a7de42ab00180220f580332f88be60b68032043809d00cc29e0cd9e81008c00600880320d88112118403745e8dd6460403300c8022044847d00cc0220ef836a0018c5a319842210e80362f8a33e0218cd20aa90be131a17a7ef9f2e2d08a963d9803275344c72f8917a3748e7d0aad7c64d397ba5f4892a8558d8a860403710880063168f6604f4023056802247f8036459419b16a9da900dc006316813e2f9812611840230f68036131819a76a9d9a1b082aa0ac9cc27739dde91aa6222ea9be26f98d1e28a81a600844c70dc805e128d7ca6018dd660443735f298063749815066c4a2066830f049813d066c4a200d819a04983720c388be0b8430f0c399bd128c03611f449f3448d7511fc006113c36211d42e304b82e10c3c05e2ea42e3049862d066c8462eb403705680063168c6610e803676a9de67669dda7778b662d082b206690be45e8dd2375891e3008fea2e0419b5f1830e4d3403710e80063198c5a05682e211390be00d9fca8639f3a8608ee224b89262f897e900dc15a11f9fbe7cba03e85e80362f08b422a58dce066447f22f847e5fd8fca8cc97ea24997dd11fc8be3748dd624b8c02415902e38c8b8e9bd9fc1113c15a5f1934e0c39fbe7cba03e85e80362d08a96372a1822f081990c3c92a24797ba41497bd0b8c0063168c662da80f22da843a2be90e9014c0527b19d1e0b8a0bd003c00e0c39d1d0dfc2fa1dd406b01a89d90c3c30e82e406b01a80e277040f703d97490ddd77e1ae8c49020ccfa34380810d6cd023478fa2020e3e6020434f04a8afa82e432b0aa82a682642af2be8106508429f00a835a7b142036e69b1a3749b89023c3965dd405f92783c28c7402729d8eda30a402314885bd001c44e001809a0258022017802611a808e080800216c830a1e080960df80d601f8cea0344203001809a0178096008802611a844e02385b23608caa35e8aba2a98ab22e88cfa343837e1e988aa0d380d62378a2a89c8769035c15a478408f0018002023805e00880269ae844e9d1837e02682da146839a1d2855233792c5023c022009837e01780029ae8022009a746001809a0b6809611a82f603985ea12780fe1248ba624d80d1009c002001809a0b6844e025805e0da84260098cd21e0807a035844e0098d820238d121da40d714685820dd813e12780322a5408f113805e1d2844e00080261e0805e109800602586b613282c29a74027113805e109836a000800602682da0dda6ba21980225df80d614684c604f82c61608b620ac84a21d281960099f367a88036233847e40f8bbe0238202898a24e0ca975e19e829d035c022113805e1098ba9001c006113805e035843e02482ae00084cb1e080790dfe6ba3074007113805e03582ae34682c2001813d035c05e035805e113809e114812e00082da13282ae00883760df8afa38a980616782c1132c05e1138432132462f1a59d4d17ac49e03884a113fc42630742af017a6ba113802200082ae04b84fe9d1963204b80022ea862d13fc12e13242af017a6ba113802200084fe0448126024843211482da9d1837e0dd849e1998afa0ab980513fc05e9ae844e008800213fa74617a963218bc46a1888c4a0e5813e01ea41e03246231d282c634645eb58c8ba913fc05e11384cb107809d131c4261078f660ef813e31244937efa03e0e4a181113c022000a6ba0e1d2ba49e8dd24b242c30b0991a7e942c30e182ae0b09f090e1dcda0aa9d390dcdfca7ce82ae75641a3106809d03ae4921bc83d9008e6ba017800206880960dc845610d802225880ea0e18c7a3e38ab22a98aba57f88022078c2a90e80ca01ea2c605f87829e3438700081a202682da0dd80ea1468b621608022258837e1f2805e0dc8436025883a127813e22587962e190268988f6e9c184ca13d838641380d10e1c1a202680020b6805e0dc802210d84564068d82328847e1d2873e32b40eb0688022258800202682da03a849e208862d03ac1a2008805e3118cea258800202682da0df837210d809603484a205680ea43240277cd9ea22ef8bcd008c05e124805e0688372115800202682da0259cfe0088c7a22780260229aba07d81aa0b1844d009c86604f80250dcc1a2131805e0e18c4e3e38aba9828d829ae901a311800202682da025837617a846232b891a1bb847e0dc82ee15484fe1c592210dcca7633482a20df83725a980d117acc461468c4e0df87ca0da83c64a383c2128847e3b89eee7a885e2435924e24792550eac3aa18844c70178386124cc4e0688f8e3609cfe2ae88aa17a81f50e1c1a202680020b6837601781a20e1896231e800202682da0df80962e784622e58cea3e3901a9ae8aba02188aa20884c60ab9f3a7a89eee1249d9a0ef847e36285e2498449303a88be43843a77438492756438701783a610b82a2068869231e893e025838603482ee113c00202682da11384a200d8375113c00202682da154851a0dd815a3378582) (ReplayFast.packedGroup 6 0xa58131007c86622988a285a9d4e007839d0a5c2c604f85b601e42830668026001844e0c38371066c026001800a3bc8d3230699c6056c3624814087001800a9af80265df829e5e5808603ec43230740875dfa6be039836211a83c606680f21018b69009c00600c80062f9815a001828200280fa00182da30e8c2e0148c369b483160c180862f880261e883aa5ed97e637497dd03ec0062f9815a03e80060a0c10e96b40fb0b680060028c3a30b8052304815a0f28c360c583062f8a6da13180fa995912d06dc1da3a2415b001800a30e815a03d8609056c00a30480062f982da2f88c2e30e815a0c18302703835a0f381b616985ba027886201ca7761e886f2821a87106dc00630d8be60b68c3a0c58afa49d92c237392bd056c0060028c2e30e829e2f982da2f88c360c580f61968c12120a6d903ed34e4d98dd24d740230498475006cb9a0fb400b002802200680fa0568096041415b2e682ea32140fb006809600680fa041e1de00140fb03e806e00640fb0068022002800603e82aa5e581160438d3e42683060bfa1c62808a262878ba620d88a635d85c6886a82103ec01a008800a03e810604580963218b9e0018be60b683164168afa4a8928a2429295041c0f60f5851903ec01a008800a0018be22f982da03e81160438c860c58b9e2be87a2041829611f83a60f99b061f79fba0e0a171041c0062f982da008801a03e81160c58afa002810e0bf83d202e8106168a8461bc410702e8a824b08dce49d40fb03d83d60a5401b006a49e008801a04180fa75980ca006802204180fa0cd815703d91e1041c33600681562bb802200182aa38d8d3e4268a1e041a2be394820a033410700683364268a1e34fa1c638d80220aa800a04183020c181b6033815a2af82ce846415b0c1815a0c041b7082815b07d81aa1714107006833638d800a2e981060be80760a0833605691fd041c01a0cd909a2878a262808e3600882aa055810626388da2ba8da6079a4b21a241074268ba62878a0234fa1c6028883635da21a1ef8f1a48d92124b1925a99f915503ec6ba0f440d70418325006c02200280d69de81b60358336008800a001a74603d847e1dd84ee16580e60fa801a9d183760e680e604180fa62284920e981e67fa899626388da2058ac6355952d06dc0d6008800a9de833603580220f486b600281b616b82779579792372a59906dc0d60088775056c02211f800a00182fe0c0802e12480eb1cd82ad035c3360e140230028022116845210a815a47f402303a8022001836211b81b6035809e22688a2759920106dc00a00880ea035800606d827610f809e229a0861e0a4d6032427710f82769d184922be92b9035c02203a80d506dc99a00140eb03a83be38d800a106800606d8277228809d06dc0ea008800a10997960ef841a00181b60f6809e226827669e88f203343db5e580062fb88a682183d9007c01e85e43db076a41e87f41b710684265e583be0bd82f206d809e033a35a27f8a22071868906dc1da86da41e0ff41a369d947103ac1a2017800a06884260f6868a06da3ae23080e906dc4260bd82f217e81b603a81e689f43db00281a2109840a0f686ce1b680ea87e81da2818a262328d21102c4260bc83da1b386da03aa1fa07683ff232a34d068c3da002842600897961b981a10b0d42651f8dd651c41a31099796001909a2898a0234f81562bb8426068a2be079a5d61a2411b0bd88362e940ff229809d008c00600284428d9400b03f811a11283fe002977603d81160b08491002c3fe11280de04680fe00887020da83d6045810e11784ca1028efe38c82c20029fbe14da181132c2c282e445f0b08315112c0fe0cd917d0dddc360e09ca90d6dc1e71f833200442e32f48079046c0fe008811a11784325dd815b04481590b0cafa60141330b08469046c11a001836210180fe04680060d8846a008837604c82e20d6a1821d2a15636291850d6c02203f811a0dd82c30da82c10b8d80633c93629b7892e67197e10b0c76a14787829a7411b0088006112a36503fc3fe03f802a046812a04382d603d83d60b0411b03f802a0a79c3a0ff811a0b880360d69c360a99c1d0b8cbaa0a7411b008877603fc0fe00883fe10c811a0b882c32be9995046c15a0e6811a1d282c1065d61a372961d03fc0060ff836206580222ea84ca00183620b680fe18b84072288bed03fcafa51c989e03f9cd9065c13e06582c50ffc0220cac00600cc06e96b402300c80220dca49e128402300880320aa802a043829e0018baa92782010aac0f60f591fd080c29e00a84060b5803619c83fe69d892a2fa820100dc29e00a9c3a71f9f7a7b1835a0ca403300882aa00c83360018be22f982da00da49e19680f60458c86148831500dc03645d452302184822e597c65ee89225ed403300180220aa803203d860a927851b47791ca37591e511fdf7a7f9839283142ab00880060f582aa0cd80c20458be22f982da0c5a6da120a49e00d433796b80050b5e0ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2ea84a20a7813e0d88021007c076001800a009806a003805a007802a45f82d600d8afa19c402b228a666263802e305802a023401f001802601a800e016801e066407701a800e0018026066805b0d8805e119401f0028006024809674f400f01a800a001800e0d8875a001800a009806a00380760d88d3e2bb801e0bd812603f846e0f08db62808a262838a1e20c809e8af81e6975807d007c006002802601a800e01d836234f808203f846e0da8c1601783c20b08db62808a1e04688422fb85f60078a3e0168291020c00e0258006056800901dc36204b88a22638c1611b405b20e83aa6c29b7a3759b6d003c02634f8aee001800e2fa82da016835a8af80760c181560768b4d01dc00e0098aee34f80062fa82da002806a016835a8af8c2235d815623b809601d8ba620f82c26199f7a7f9838a82c8dae89c820a103a3f101dcaee330a31e34389a9016c0060038bea0b6800a0098d3e2bb8c160d6a2be016830601d810e6494077002806a009805a00383ce02580f9016c00e00180262bb8d3e2fa82da002835a8af8c16229808601683ca8c78db62e98a022879cbe04c9925016c00e00980062fa82da01a80860c583ce1b980821a28afa0308ba60b0807601640c31a28d3e35d8d1216488e68de854249d4083025800f002806a0098d3e2bb80c200380820c181562d381da23a9c7e47890ee0fd9279020c00a0038c22030806a0098d3e0218aee03388ee03a883e0b080822d381da23a9c3671f836e0044083035808103ac02634f8aee00280062e8849e0bf807e0759c7e03a9ca5033c156003c0c2002802634f8aee305800e04183ca36d80ce6498221041c06a009800a0f380fb0c0830630586e636b868a01d81aa06c81a62aa81f5003c00a0098c16030800601a8d3e0219d3e0cb800e0f28db6289a1b6033400f0a883ce1b980fa2e882c20b3800d03ec7a25179fbe85a9f2e776827280f40c303080fa0c1810e05540c3037800a00980860a88c1603e83060438072030a0ba7efa17a776873604e408700188a2009800a021898e9998c160554087001800a228812a0218305030db626db9b8a2429ba1020c27a82e406b030806a02080061fd806a001802636e874a7598d3e03080822bb800a10f8106068830a2d3920606283a20868666984a2be33781e60d29215068c10601a843e00180260029d66030808274f84862e98123032a205041c0267598082030800601a843e36e874a03fa0861e080ca058810608686660d290ce482823644e410743291de08d9135030c06a00184469a9406b04180c201a8026001800a34f9d662fa82da35d83161dd8afa048a6be0a79805048cd1216d829e04841330c09d260bf4107030806a00980067598bea0b681060c5877616b8afa966410702580c300180c200281329af81060099d660a78d7e4d8413304180820099d6604c83062d380f6062e71e4eb4133009800a36e8dae0209d661ac80c22e98c221dd85ae13b818a44540fb001808600240c301a8082009800a030a77a03e829e5dd980633c827e82e40fb3308776344a639030c026001800a9de80860a78dee7598121021c09274f406b00188a204c80fa0028082021806a99980c104cc00622880fa0028026020808601a898e26588d61dd84ee29783062058aee34fa69263140fb00188a204140c30a7808f03d977501acba6308882a238894e01a80f64eb4087020800a308a77a021800a23880820a7808d021c02602080060028c2223880869de85d620a9d6600a877616d806a9a5408f03d9165021c00a0018082308894e2508d3274f85b29e640831ee80270098086020a77a04c405b101800d009c00a00980fa002802630780260208426021841a10a81a200283c20da8006023805a0bb85ba1019206229889a007908e08088f628880c1080d35608f84e5016c0061069a7a481889a2288059030c21e1a2408f00182f674f8c1a22688a223d8a2208785061a24087009800a307808e02180265e58256002408f021802602380f69d1408f00997960208086023830216b80c20f386b60248275030c0265e58082021808e0c085ae0018bee02597961db86b609d408f023808600997960df8081023c086009808200280060c18ef23068ba601a960a0394087002808200984fe5e54083021808202380260028006030819b0a7917d030c2563bc4087020808e021802600280060dc829e3bc8c1a0308201020c0260208372021808e1dd876e16d80f614781239ab9805020c082023829d020c08200980060028ef234c8c1a89ea1dd020c082023829e02380264d8808604c82e201a408304c808e0218026001800a9bb8d3230687c2881808200a8006002808602381329bb80263068d321f0a206020806a4d8408300b88f62ab8aba35d812202041330098385023c00a009808e03ec3c6307408f009800a0a080fa009808606682820a58132188841e023413300980860668282002829611a813216d88ce9a74133021819a0a08026) (ReplayFast.packedGroup 6 0x25781fa6d494266d59b0a6b199ea6ce9b2e2d78a922938e7232780aa339909e42992365f28b923ed81069c681422a289b501fc02e3848e0a190919a3548d660168ae601f90725c481da0ee815607c858600483320a2402703586323788e02382802e3848dc66d49b566b199ea01985625c492369f78025035c18e04a407f89b807d00bc05a384802e382811a0358dc60758066082a75e047975d082cde258740d708a802e41f811a3828de2035420300880ba378863200941d73808de26f3411b378811906cc22a4ce411b06c8e0a00b8119071dbb61bb41b3190812a382802e63c91fa055411b52082325d7402f016811a9fe8e0a06c802e38080ce586411f41c811e92441b3361811a38280d718c80d5046c02e384805a2b98d523828e0218c86420c8811a04a8a7241c815606c84760bb81f207ba82e16141b3310811a36181b21bc81f207b8586041961655f918106cdc8641e41571908e0a384a41e9248156066c3be11b415719083ba35481da41c8d662b981f21619bf271e84ba723412b190805a055807d046c40251f410706085a206f402f016810641c811a04a802d046cd66a1540735a696de5b8a3265ba402f1908322382863200b8e12371811a21ca8029ef90a208c8ff201c90e5046c11a5bc819a15c96ad066e7be42b8f6a9f59339046cd862d74107041a2260468e1200b81063828dc60198f728898cb602596ae5c997428c99731041c02e38280ad00bc05a371860e18c802e41ca41e92483ba191811e382864291d81060c8415789b809d041c57201d84021ce8f5a3d890223fca7be60f9ae900bc632361802e38280d70418027016802638486ee061a7ad00bc05a371807e8d7a26e3598d52190802e0c840278b9811e009405b380863e035853e0168e0a6d48f12055819904fc13e4b941a7089969d068cade3e0419b04e95bd062d3c600e9315056d40a4fa85624f5415729ca4bd04fd3be15f942904edb5215f99e9035cde2035413752895c104ccd3a3a140d718c8132016863e3829b563719ac634e81f21cb95be3598d52380941e6d499ea6ce92d632d8562327908248d8d8e6c6a7de035935104cc63e0168e0a5c4805a18f8e0a6d58dc62bd8e0218c9b526b199ea00ea8126c690a200d8ff260f9b39046cd6600d8fa5041e10a02e825200840ff50b93f24ef942a4398a928bc983d03ec12e11b40f75ae942903ad42a4398c9e4ef40870219619037c22a5cc40c3587822a5d740af03080ae52e40c308a82324bf405b0168e0a3718d66380863219080c207c872d030e75e03087026f3975e0198975030e85641c89069d78a7218380c27c48956037818257281ba071814214f80ea5d696ae5d097322b493dd03ae2261c080666ee9b966de9ba63c3884e1eca5c1037c7029d78b5ea1586f248d80de0199afa1979a55030e856030818207c81b9030c7022d786f248d80c2037d75a5ab97425b38c9e84840c305d823251fa87a4f4405b0168e0a371860e0308e02378863219080de0c89bce3cf9afa6958d3a158856e48da7de27c83e61ce823e3d6947e408a10a7959ba5037ce0a38080cd035d08621781ee27e40cf08a9759030c05a3828e02586405b0168e0a3718d663548de2190832200b80c1023ca56a24402f18c860e448808e889802e033a2261e780de9f7a49619180d66969afe6ef9b7e6698c9e1e1831281740d71628cb6035a7be42b8f6a1ce83e6645908266340df889858a07687022b992a648d87ee2818a122c28ac6241884a03580de69690826ef40df9ef85624279a3e21d9a01035daea6b4a32667340cf1629b9a6869ada195a7be15890ae48d8f6a9f7873a0f99975023d122023823e52093d232d90829c490e5030ce0a18c860e0308dc61c080663dca2263788cd22bd8b5e021907e5bc8a562a48d3a42b9d7e3da8b72392873a3d3924902bc22a02b40c32bd8dc6021808e00e80af08f9339023c23e513408752e803a57a405b3788e0a37186420c88036016961e08f8096520408308a9341016c632016858a08f809601dd0e6501a7be4288ff201cd83e4f4405b183805a01ac40256786569ef90ae3da873a15c9561016c0964bf405308c94b900dcd523598ae62969d625078b0a22281ea631402f07ca3a900ac84e21d909d009e7e286d40238e78b09007c22a4cf400f003804201295dd003d4420139301002c6aa4b440030008007009800a0038c0a303800600880d1001c006002800e30e802603d802230d801e0b683163038c0a43291de24791d5008c026002800e303800630b8c3a008802a043829e03d97720d3806e1cd976d00ac0220378026002800e302800630d8c2e30e802a0148be22f982da9b483169b68afa1cd97ea5fd9f7a7b19d1e24280ad00ac02a009800a0038c0e0018c3a302876e1af80d900ac00a003800630e8c3604d4023009800a0038c0e0018c3630e8022043807203d80920b683162be89ee2909965008cc2e30e8305007c0062f9800f003806a001801e)) (q (ReplayFast.packedGroup 6 0x4cf8cbe19e9349086ca460868236041a21241b90228ec975d086c0e6884906e3c89022986a3b24d0420b8e39aed04dc636a16a7c216da4fa082a57a04d9a4a27893d104dc7ba16b8dba1d285b6379859a9f09f66018813648d847a51c821a58d97720299729086e76a04f84d67af4137166923616b8dba1d28de61eea7c27d9806243b823658e968e0fc8135082e7c2a16a68a1ee8636a1685ae36e874a379859a9f0a38e5eb9a6664f813e00081370a18135080cace5b041ff29194c252a949a95a892a425413b0898139077c47a14341d7089961902ad44e50f8b7a01380a906ce74e4ce416b05a93d5069ce721f1419797b8515052cd3a32f8149062c062845416b08d96b1056cd621db413f04f9995055c196583414705581468e082b9055c14673982a6740414774ba3827b9413f0fc947104ed61252d803a57941377d29e7504ac7b657a411f1a38ee9046c2867ec41075d780ff372975903dcbf697a40eb2f79b01021c08685240df32b9e0d035cbaa40340cf2bda5c502bc0ae52140c361e987633a987102bd40a8ec93e902acad26a2408f12f8349021c74649f40830029a8501fd162115919901dcdfe2df407318484e901ac61268c4007001a0cd018cdc6001402f0c483e600b405b30492e100dc17e1fb402f2fda0d6795402b08d90d9009c1e2490401f08b9145002c63e009a58a007800a009802e00a8ef600d4053017846d00de36e56fa2d600d9b1a5c49b5205a8b0e67a8ae2051857e8db94266ce805a6c2a64e32787d26cb8cd607f40378b582265c4402b007800a00ba2d6009a36e2bda41637ca35e3bd802a56b954e4b995c256a95b256d8a3a249878601d402b00a9412505941a4c890e603d80ea50a816a01c81fd00ac036089802a5c196fe5c5970a4fb8912294807500ac2265c0401f009a58a002802600b802a00780528aaa2d68db8af657a92fe889a64e2c48d9e2418bf258695da580808601895f9014e36e90590b5007c02a007800a00ba2d6009a36e014401f00a800a00ba2d6009a36e37ca35e3bd801e08c806901dcc9e934406b52f94ae52c8b22536949632781dd00ac23e01a822a002802a00ba2d65d0802600b800a8b5802a01d96ae0548d9e2fc933a9938a1501de2d6037402b002802e8b580269058df2439802a3bd8d3e08a899e4cf932e4c99316327808e2b687b23268fc23018bf2871931901cccd6561406b0098b0d00dc0364ef40631e18a361ec9091016d9ea6ce815256f4037069954d002c0268aa800900ac22a4ca401f08c94a9002c02e009800a8db863218f801e8b7a396993a58a281961a6f39bba6959b96054a2266d49ba66de88b608a8bf65d699a214287ed007c02600b806a002863e00a945250a947e8d794423b3947e4f5a36e4c081520079abe2c4a3963f089522818faa41a946100ac02600b800a8db802a8b7a3969938a0618c863e6f3961a8899b966d480ce6e99b7a6be81da1fb8b1e04c99a100ac02600b806a002a36e51494864c08632190863e502815a0c8942a08a933e8e581da2c78a5a29a879e4ec90e64ff9441002c63e01a802e009a36e00a86320028036889a2de993a58a01680c26d5405b32d8dce5c495be6ce9b1a6c299ea6cb816a327958500dc02600b806a00a8632002a58a8db80364d0930608a942d00dd0e68db8ade32d8dce4ef93224b980ea04f8b0e05a81521f49411002e36e002a2268b7a58a019975e5c48cb601880729ef90a25ab9d765d0400b8db8af6062800a5aea58a295857e43980820548c9e32da5d201f402b0098b128e581da281821204580268e58a06076821202882161918a6a00b8a5a28b8b128db806a439863200a929e4c1942e4f694460238fc23ea8cce51988fe016402b439802a37393be4b99416504942602389523f08b02506402b00a813e03f402b32d90e601f802a4b780364ba402b4398ad232d89061628f9a01d93ba4f089529ef802a4f2407f4f193fa5559b6501ac02e19099ed00dc5728c9402f009a36e009a63618f803600b8026952942500bc0268aa8036009802e2c489664bf402f00d802e01a807d007c082373801d00bc02e06c407f00d80262c48966016c0268e58a5a520947e373858a18c807500dc02600d805a95295bd016c05a01a802e02b406b34f80262c4a396076888e27e405b00d805a3bd802601aa54a587406b0098dce9529619016c036009860e18c86420c88ef62c48966587806a586403700d802e08f971900dc02687d8b128e5896624e8a5a29b803609b923605b823e6d49b0a6cb9b3a04e99ea32e8ada3934037009a39629b8a5a2c4893a259a1f608f9b526d59b0a6cb9b3a04e99ea32d8ade0548c9e1f4863205b9ac648d80369f7995900dccb60ed402f9528027380807e00d805a384802e00980aa41c897e0478dc62bd89be5c440ab38295bd01fc6420278037009802e3848dc600d9f12897896a29b820204d40373788e02382802600b8e12371863200d807e56f8a7241c9086) (ReplayFast.packedGroup 6 0x42e40470578f1900fcd627d9400f00f87ce8ae9cdd001c0920118e1e003878200190ce4828242441400718e800e0118e1e018878200184ae32a8162013c10a012c08e130849677d4047001930a18e800e371809a00180e2035a7c22c4a5462c380461da89063f7879e012808a8b1851e013858e559857666e404f8a182860139f8a6b4847a680408b0228bb6039947e041857695640e70228bb6163810605a404b0228bb64bf804a58640d718e800e371800693680d600380ee05580fe9d1a5c60398dc618e80061dd804695782428b19bca3a39aa903bc00e371863a001877631880ee9f38cad03fc00e035a5c603980e2371863a001811a0558a5604aa2c699d80461da814219182426bb9aa6958a51e03f412b00380d609d811b00380d6971863a00180ee9f38cae12b40ef0038dc6001863a1dd876a03580e21bf95a20d889d5035c63a503800e37180d5038c00e371862a18e80d7001a79d02bcaca3e6400f18e80064c280e20038ef6381876a03580ae1ab974d02bc00618e800e38187761078ef603591de02b80460388c6e52d96ca1578119035c0ae001863a0038e061dd8c6e001930a03881b202bc00618e800e381877610780463bd80e24c2982a02b91de035a7c60ee92569009235035cef645440af003800618e8e061dd80464c2a85a02b9d6662883ae8a18e8e9009afd02bc00618e8e061dda85a60a876a107813e1bf400f038800603b80ae035812a2b996fa8b6a62a3848b0e10f8d1a27d8a022818806022800e7519d860b79ce504ac0d65d496128b19d6618085f1035e7c24af40af03b80ae001930a04a8ae65bea2da98aa7c2384a5462c3843e34689f62808a06201809a022879e01280d6163a286041412b1c0813503bc0ae001930a03ba6764b1809a2bd870204e824204a413b2bd87021eda286050a7ce4a48f9268640ef038915a2bd80064c28702026813902bc0ee03880064c2863a069a28651ca7c2384a5462c380ae4bf41a7001930a4ce40e3001930a18e81fa06981d63bd8e061dd876a10780e2a1686fe60a823696640e307e81a6075863a0018e061da87761078ef64c2a85a1bf982a03841d7001930a07f820208d9bc29f081d5080c1fe001930a51f41ff001930a080820a07f803a026822657a41ff9f081fd082c20200e80064c2809a513420308d80ef2bd80ed04dc09a04d41ff00e809a4a540ef001930a1c0809a03b41a7379800618e877604fc36250340ef03b947d04dc7b66e241070109d420898e49035c18e18d80062c380d601140af02b943d040ca5a1409d62241887903fc16e960404f0a8855e01382860229cf1035c2a2157804222040af00180463f7855e0138881011c0063468775001c09218d804602b8e060408d822f980ae16c8636011a2c638181023608362989851ea168e1e03594724e6800603f925611c86c903fd78a0a680fd040c5b60768caa87240d702b85b6a0f90ed02bc63693880ae13ba54603592b903fdebe136a091035e85a011a2c675980ae13b820e16ba546a0f80e6033d0b643490f615890d502bc0468b185ca0119d6699d8636907a7ce9f083ba06a874e1d28cae86880d65df404718da4e201140ab2b38aca4a4404702b804638780aa45490fa09090b902ac04638780ae55e82360a3404703380aea16804613b8596083809a95180aa04097625bd94be5d496d203f8561040c102967974e041a75234e824252a8ace07f41034c793424b480e6158931902ae55e02a82366bb923604f821902ac0e604d92f6964a59e291822e4c1981e08092ed011c0ae02680aa069a5468b6a62a3848a6a20981021e68e4a4ce80461859d69069c0aa5d380ce02680aa02b81061c0a55e04ec7b65cc40ab02680ae02a813a951a2da98a8e1229a88260408f361e681d6089804b57a9602576804a2de8a8504ec0ae03380aa026823604e813f089815502ac0ae04fa5468b6a62a02690e629a890602a936105ad0e602ad47e4bf93d232780a904fc0ce02b809a0a38137069947503bc7b651340cf02b80ce38780ee4cea74e45440ef03386b202b87ba16ca85a18d8e1e36e874a038a59e03b9aa296840ef08da69e04f94ea1b240e30a390e9033c7baa168dba1ac80ae172a1ae621a59e033923243a9152957a67e0899581033c0ce08da74d033c28e4ce40af18da4e2a16859a9f085b61c0813602b874a1d7841e346809a08280ce03892360c6847a8498d429d140e348d847a0388106123826684940e311e867608d80e684940af04d86369f085b6a16870202680ae033c0ce5aa9a4e685a59600e40cf033816a1ed9a1902bc5b6166a7c208280ae08781aa4af923611e81a65d3a67e03880ee746421f48d9bc211e81a608780625d3a67e03b9ebe1359e29087d74e086dbfa13c41a703984fa4cd40af16d859a9f0820a14f821a050815e48d847a02b821e069823604141a73e481a65d0421f0398f92439421b7838c9248d853e11e821a02bc0ae08d975902bc0e652180ae))) (q (q (ReplayFast.packedGroup 6 0x2288b15005c2da1df8016463805a01c8af207680ae466807e092a41e924817e4e486d61b886e64dd937211e80c24e38a7e3308dda03f40c31df80ae466824a0168072005939201fa41e1b9936a1b893721b5937619181da2bc918e0b68a4634f80be46a815e299a47d02fc54211e8612327949227790b102bc01646e9d6601cd132055805b01680ae016877e1449d66466824643f405b463877e0b6805a46680c2050815e46a8aca03981da9248512483881a92080be34f919246585423e4807246d8c9229f8cc29278dda35c8d2230b8c21039c77e016a83246640c3030918e324a85646a8c9e1df805a466823a44ca7da46d40c31df805a466823a00580e60309a72a158a6635991ba44ca3fa3c040c38a9877e016919a08e8af60309132076a4928d49cca920809602f811632ba15a234a12d039c77e016919a08e8f1a44c405b00591ba3b986a637986b21ee918e18f80e646a805a3f08e820b691968569132464918a7e8a02a0e39b31039c63e46380160b6815e7d98de646e40c300591b902bd8461df405b1df82da37980ad012cd3e3768885005c04a36185121df981a005404b1df8016090822e016919a0b6930e4db81da6f6860204a9371005d0fe016919a00591aa1dfa7ce012823644c404b00591aa016919a5689192016919a00591aa8f895a20309c2205d80e64dd81d20b693768ec90a23ca8cbe00591aa057936e11e8ec6145860e01240e732f805a466801646aa3e2568815e0b68262458918e85691961518195016c77e091824a08e8d8601680c344c801646a815ea158a663618af207680461448d5a91f407f466877e091824a4b6405b52385124b640170169132005919a1df824a05a405b005919a08e877d005c016016807e1df80c208d9379030c01601f806e626401701680161df82da030859a060a53a29e835e06f916205080e694c80ee08d938e32d857a75c40ef00580c20d7805a398877d039c016030835e016a4321df40c300580c2331859e94080e654540c3016877e08b80c2016877e26982da53d80ee5ad94fd03bccb628c8d3a0748686a04909e4288f422e48ff251ba2fe137a521039c13601640c3069805b005a2c659a80168b1807e595a53259b80c24c3877e0398ffe2e4805a8b1877e166818229e81be050946e59240e78b1930e1df82da422892a247965a5978fce04840c3005a2c601b9669016c2425234017a1681b201f877e0b6919232f801662098724dd823659480f261e805a39b80f624a9876030a2062fc80a236690a68ca80ee03940f71df8a322b282da97a8bf240440f332f877e28c8aca0b6891e03c868e03d40f31df823659498a2039c24253f40174648cbe1df8a322b2899e2b582da8ec867a42890a642a96c23ca8fb603c891e243938a4df813a4c381da005816603998a204740e701f937a269813e4b6817e039413f01f937a610813d039c0e64db91621519061059c16627a821208580a2615851d005c77e2b28a324648cbe0b6867a5b080f22478ad6267a3b242a813a4c3807e4de90c6428870226988b221681a23f692da093816605e81726288e9a039936e005916211e826a0a19e7904ece3e05d81d208188ba3e140f31df8aca28c8cbe0b6867a5b089068ec909e34e807e2678ad603c938a4e0937a1f0813a4c381760748ce2072413b01f937a0b6a3b24288f2a19e805a4da811e27191624db85460a181dd03cc2da8ec90a23fc909e2e4877e2b28a3201f823609080f2623965e5428a7a0ee8e925248142632813a26d40f31df8aca28c8cbe0b6867a5b0892a01f91a246791b21df8aca28c8cbe0b6867a5b080f209082368ec90a68ca81d633a8bf23f389c603b91628cd9645075ccea2fc8fce53ca33604fc9ae45840ef62889c603b411f4b685624db40af8688a4a7d9407f46c806e1df807e07f807e04f82021df407f047813e46c87021df8a322b289a60b681da6f680ae4b694fa24b8afe3fe90024088ff28ec980253f916201f86261a8876102bc77e090877e0b6811e32d80ae4db411f04f877e0b681b208281da6f6811e09093724db85621809375047d1b204f81b2075820a0769bda38687021df8a322b282da4b694fa24b8afe3fe90228ec94fe624869e1a8807e04794f1082d54a1df4203715948d07fc22e71141d706c813e687877d06cc06e46c41a7972877d04fd1b201b813e055da0e1df413f04f815605ad0c23618511055c06e4c3413f361813e0558fd259b415704f877e2b282da28c892e2bf815659390023fc9492592415704f877e2b282da24b87021668156189869a8b2876a01f964a38687d659b41571df965260a966e5418772591413f1df8aca0b68a3224b8afe3fe90220769bda9f191920b6a3b2465413b16d8c9218f84ad04dc22e1df412b1589375046e10a02e802225f8251041ccc2a0940ff7288d3e17f40ef8cd9161039c4ee88540e3407893245840d70d48366466408f91e808e7d583467ae408f0cf835681c408b092823a) (ReplayFast.packedGroup 6 0x6190d208f9109033c00a00184f600880f20768d0a37180c20118ef689f85c603384ae1b4823e44340c3076800a001a1fe924a41e0efa27e1bb4023044812e008408f010800a00f800648680c203981da023a27e498408f4a1923e00285d201a86ee0ef811a924808d039d23e0019286486800a03992621bc8069039c00aa1140c3001804200f80c2457928608a912a8db9bb637192ce019823243d40c30019286486800a9f7818603c81da963a1fa342808e41c80460de80ae030408f43d823e44a407f010800a001864617d807e4869286498806a194923e925915d01fc042002864617d800601f924219e86821a19222472a7de451407f002864617d866a19b866219591c6450a7de487404300192764b08042482800649d805a4b0803e0f7808e027807e039895a1ce40e713d927602792c2018864218c92ba0059256197915207680e6447a3ce92483be1bb40e711e8cbe3ec8f263d085e60c4823e477843a43a407f482800649d803e0f792c2027923201f8062373864218c92be4ae80164958592331911e08a91529f7818647785320c485a645e846209781ae4a88c2a02dcbf67ac409f1838612a11925501fc08e016873a3d68faa408807d023cd3634e8852495407f48ca7ba4af8592447823e08a90ea454850a061a1fa477a4c60288a9a4a8405b150808e48c404319b8662195915248c86c6495403f027803e01081f20374043001927648281f2079a27e49586120108d6204a811e00584020fe83e643a917a4ae91de30c8c520f5810e0c140430188b6e047801500fc09e482800649da2a6495861200f864200592c201681ee010807e02d8d6a01e82e679b9e1102dc09e482800649da2a6495861200f8642005805a4b081ee010807e3578dc637392be4ae89ce4aba5ae02d911e08a81524548af206ba3460a29bfe12d9bf502dd2564b092761648e7a00d865e45440433568d6e359a08e02d84b20108dce1cd92be4ae9c167048d122b18c8a31f888e96a40430109ee500fc0de783806200f409f00280de02781e63428d4e03988a222689fa2c240e700280de016809e3428e0a8788d4e37181e689f80f63bd814214f8006039813605883ba040928649a99524a041372b998c62518fa5040cef64b1800a037a1e22f2810208f92ca4a6912232da47696192b1040d0d643d90de32da7be961909e4398f9e040412b8209ec612da0c9039c00645580e649a812300e9281039c23243b409f00280de00180f23bd81f60218d62783921a47d921644ea252001914a47d4087002806e896405b048800a037805a12b8d6201b404f0138411016c122039800a037808647b935a04a805a2fba416027405b00191f601688a23809072485858a441412b002a5fe48440e700288e6005a5fe484800a03784ae0398109048c086001920a49d92320238116190811f97f92b9045c0162398e3a07c8d6e391408f15c856e4af9bb64474087001808e021800a49d854203fc00a1908632005925611e8f89021c0de02384ae02184f600180fe49d854223980162f992b903fc00606d80f707d80e73588d09037c3660d4801502bcef632b408f021800648291f6023855615691063419215023c00a00184f606d88e60058092433808e89f91f1023c00613d91f617486f20ee823e4414087001808648291f60028709021c08600292764b081f217740871c285f6490928611e867a329a0ee12f9ef1001c63e001407b7c1a02a0cca095010c33a7ae40332e68301001c0f600180ae00c8042186807a037808501ec00602b875201e8351010c03201080f501bcef69e84043010806d01ec74e048406fa119259010c00602b806e03f8e0e01e808601b800602b84561d2804212584a67a7834696b9f19010ce0e01b800602ba5ae9e1940e45c9256498825e01083467bf408700180ae0189f42845a0522db849a0cc874a021407b01b800601e403303d85f6039803202380de495408f0398e0e01b80f600180ae1868722018807b609809d00cce0e00180ae2bd803218680621c8403300c8af6383832900cc5f601b8dba498803296b804301b90d6383800602b835202384563729172497825e1e0910e01e8042734403317d800602b83460cf80320d49f467a384360e291c5039c5f60399259037c0f63848e1e9518d0a03740e703d800602b861a045811e0399eee0d0a01e2fb88a298a80621c8875e048cd6212b40e704780f600180ae18685e23299f261d784b20398d0a798411f03d800602b861a8039ea212684b280b9e221d787223428061045c0f600180ae1868352045a00e7a884b6056a04d045e6821789eca0cc9f2503dd21203da84647c40f700180ae01b80f646f843603fe5ae0d440f701b90ce00180ae0da83120fa80f644e80ca029867e76e9dae76484561d2900645a40f701b90ce38383ba99d9106342824248240f30028f1903bcaee34f804a32a95f2224864205340e7018a165030c5a212b407f02da08e12e9ee101cc642005405b)) (q (ReplayFast.packedGroup 6 0x148a4600392124ac8c9e08e91568ff9236192847a02fa1221b991e1014d2c6000c00a927807e3088002230824a08e82464359142286910d000c08201f800e002800601492121848001014e49e3088dda19080160f983128018052119a40e02587a22fba06281c80fa044812681a9dbe7458246015404b37689ce0218049020e49e01f8c220208009021c1ea03b4083092823a09190ca44d8a1a4404003376800a2bd800101fe42a01bc00a08e9155003c7360034023183861e9968015003c00a3758dd2003802201b88c2498406f2308d3e4969a624974023003800a0018dd637480224b392c68f1823a4564023374802208e824644aa42a43e40231749bb6374823a09280124579156330a249004c1da96e920e43d400f0028dd63748dc6001801247a91e646f91e22bb8d3e330a49e2308aa28cb91c600580228ff91c2150847a09191029248dea03491660979eea706800e7af4023330913688e822a6ed9101004c00a3748012008823a457402300885d2004800a3758dc60018d3e08e8246455915a43e8cc26eda23900fc23a44e4023004800a230823a45040130028dd637488c201b801247c803e00e925e2a88542330a49e8cb801601f91f22bc8dc6002a49292a80d245c82860979e7e79d9c06003c3e23118c4e2be800d004c00a016806e8ff80220768af20028dd63718af6184847a018923a48d8642330a32e34f80160c480128d1808237a824644240830048016001916e15a825e7a79e9679c85be34484620f89eaa0b29cd101bc0220028dd22308606486926211e923e6ed8415008c00a37488c22bd800600886064869262184864e018864200583128049e9a1bb825e0618cc603d9185008c0220028dd22308dd601b803e00e925e0a1917237a807f091910d01bc00a2bd806a18480621938dd6001864200583127f7806e4b1805211987ae01cc246448406f0028af601886420059e9a0979fde8ff8dd601b923a45ba49e8cb845a313922a434891e805406f7f7a0120028af6018a3fe3758dc60018542802824a2bea016313a49e426a3de43c81f23ef406b002805b0ee824644140230028dd22309f62008921a48491f22a880430c4801500ed2628ff921d008df620028dd2008803a00fd2ca078925900ec00a7d89e7a1ca9f722bd80622be9f963199f9e0d08071008caf6184831201c8061002c022482800a00f80424af803a48c8cca8ff9152016853208a911e168917a01a81ce08c90e901acd3e214925601a86de477a3fe454809e371806287186424ae8016302831209792a203680b2764405b00f800a008803a48ca3fe016915101ae3fe4548cca14e805b060943500ec02201092be001803e34f8852495920a002809e01684f611e806e00586420268aa2018a00e7e3a11683a806a4a58e6a171803a84391520e4a5ba477406f008920a001803e34f8852495847a13d8042002805a01f806e45e85c225c407f008920a001803e34f8852495847a13d80424af800a0168f8a171807e47783e60c49fdd01fc47a823832e96e915299f823202890ea0f580963038bed01bc06e10b92b901bc3de495864a11e84f64af809e01691de0c493e6985a00a179a3de1ba82f20bb8f463d28f42924a01a3c5a32a3d780a21ce83b23718cda2fc905e55b8db1010c02200f8d3e2149256482800a027805a3768042447859211e818a190801601f917a16e80fe01ba00901fc3fa0979ebe7a6806f0178312477404300f8dda008920a002809e0638042018804a0589f65010c00600f800a008920a0638dda34f8852495805a190801608a9152076a42a3b091de48c83e60c4847a8029fde16f823e0bb90ea742845a06480ee0589e1d008c03e378806e020400b001800a436927600fa75e4448226001914603c8de2342400b0019276002803e0109146793802287880d5010c00647d927600f8096010926a3aa8dc60484043002a58a02b8d0a783403f010800a00f8dc68dba58a021a1fd00fc006030803e010807e02380e647d800aa1180a5013c04e04240a745180a603290da040926a089911229c96a249e410300e8ef64a040cb10e9279029d242451800a47286f60298096889806649a92664a0813229b9a8e49b40a7472914643680ca029839676784a677240e700180f2342927a31d90721408161030c03e010807e02380c200283de039810204690fa8db8e02047411b0469155047d15aa1180ce450411b382a2de08f90b9040c22a0108ef6039808e01f8042002803e0f7810241c9126033a84644341030398042023807e00f83de08c812e00290f2033a84643540e700f804202380c2001913a3bd9216373806645240c303083ba441802208f90cd033cdce18485728f6a7bd030c00a03c81da0088d0a03380ae87f80c212b9072924a41e1688c768ac40cf00880ce03940f71698531039c502002804629680f234281da2b980063bd80e66318d4a12b9d62171889e9258e221fe87a1039c50200280462238862236a1fa) (ReplayFast.packedGroup 6 0x79222003928247d8caa69c89ce44480264a185620088dc6183861a49e8d822f98015009c006000800e4a08a6269c8caa00799de01240232bd856207c8061004c00200188c2007800e4a091f6002801249c9a726b74013490801207481fa488847a009802a00892861bc8d3a0529ef217b84ce03a402b490861a005809200a402707e9222490847a0508152444802618384aa135804e344a6ca79e9efa16e86ea1bc917601782be7af4027490801207e922211e80224a186f21228149008c1fa2bda31e3308dda1baa24a062805e190801608da08e9a990d9007c006000801e2309241007c002001800e4a09bb64448cc647d800a00791468ff818614c853a16986da45d802209090d9008d1ca4a18092931801649b8c2a0c4825e02d401f0028002001800e4a09bb66b7401319186868c79285003c002002800600391120078002001800a0048dca4a18cd249e91f6003911215fa3fe009a3c648885c64728aa211e80428024013000800600291f60039112004822e64d9146230924215f8cd209090da02480160089222171847a0969eea802834283d8d6a12b4023001800247da3fe06180222c7928693191ca49b8c2a0c48bf680884b67ac40130008006230924200391120028c92004801e008c00600091f6003911215f800a2918cd28ff928632d8d3a3f98d8e41b8bf24088d929498646472852a0f485ce10b9279004cc92001800247d800e444857e0028a46334922217195a611ea00a41ba0fe3c88d6695885da83a400f334800600091f6002800e00480220118cad008e85649ca41e19188c249080224a18cb62a4909e4288b923fc946e8bf8142134853e01540232309242a159272327a3fe96e92224728f9211e84aa844a0261908041004c006000800a0038cd247d8dca49e92866c9a3c60098aa20119222472801649c8cae11e8312327a025003c002001800a0038dca4a18cd249e91460048cae00a8a6605789a223080063ef80828c6a249004c002001800a003927a37292862a8801623092424518d3e3718a4647da8566ac8d7249c80aa3278afa08d90da0049222892854e3ef81423b440138718f9630d91ca0c4a065003c0060009146002806600a40030008246002400300f80020038006016801237f802243e88c26ed914244f864a11ea1261bc81061ba4023000801237f803e00380220419b2600b803a2a8801500ec03a097805237a910225b9109014d16625b916d00edf067ae847a0c4806d00bc1060788d8637f803a44391c62a88dea00591720a1825e7a44023004800a0018022230910e6ed803601f402301c803e18485d2000801237f800e00280060768022005802e021912a00f800200381ae44680524408c2a4e5405399586da10e910a11e807900bc016174a4929079bb61bb80360ef807a11e8051008c00237f803e00380062f98642859a1a20378caa10881c687f4013016803e000800e00288c2004925e456912601c80224b3802e005809209290f100bcd3a92480a2000800e002824a43c81ae46992aa00b91e5008c8c24978dde2a8a3c66c98016479896e48e4013230805a00f8002003800a29180123618dde34f8aa2008801601a9142443803a8f1a41e01191c619192520f98c9e42c406b0008012377803e15c800e001806a6c9808a44285c6274408b004800201a9b262a88016377803e003800a001804632b9ab209685c2092808a11e856601e408b01b922e43483e6327845a839406b00080122a8801634f8dde00f805a00390fa01a808a32ba07a84d831211e913631a913d022c00200f8dde003800a2688a6605784e202280832bb88c2001905a3efa24a0f881c28df406b3248c9e027401300f85720028a46016800e01a801243e915e32da7be4288ff28bf808e3f9401300f800a003805a01a861215c800201c808244a804632b92b6327824a43d801202491ea00583e60c4956a7dba0027ad845a0ac9185020c07200f85720028a460038cb6033a7be09290a23fca2fe3f98c9202090b6a1590e5020c3de076803e001809200581160f9808299586da48385c501ac5722308af6450910e498804632d92522b28c9e5d18dc20928142435a35202588c500fc00a01a803d027e856453408fa17914d020d102a1591d901cc646192864e195806e907912901be3fe442a5ba470405b08e8009000c00201b40573918d661384003015800a0008059014c24a43440030148002002800601c85d24b19bb600d824a43b4053002807205f800a2bd80020018cd238985d22bc800e907a492191804632b825a86886420148ab209290ee00d80ba931852616883e2038846605180ce46140538688642005a49290781da2bc8d722fb8096066807a0b981f2700a2bd011e492076817e2bc89a229989caa15815e0118d5a06e86420438b45000c00a0018aee34f8002014823a455a3fe07698c60918082448408709290b5020c17e057946aa08a7fd01fc24a435405301480572309259014c00232b800a))))) (q (ReplayFast.packedGroup 3 0x1800e4a080260049146907a492230801e47d922249080161bb83be49e802a45d803629fa48a00682b500ac5ba00c401792480a2907864696ea49e4728bf2005802a45d8dea49e402b11e8546900828606a9e7a1439cee0b48eee3cb4017472817e3c69cca190a35233b801645d84623ce40270028006000802249c8a32004914664d801e48891f6230924211e800e4a09112058854a0549e1e7859bf678d85be0098cc2376a42a472838e0c49d8a005809a3f54027488816e152924211e928632f867a1459e3e3cc86ee49e831e2e6842e97e819d008c006000800a2309242) (ReplayFast.packedGroup 2 0x6000800e4a091f6002801e48888c2490847a00491462bc802249c8a322b2802629f817e907a49219180164a180361bb8cbe43683ca03183be49b891e5b0927a371801a14b8d023448076726a341006c002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z800:=zl 15 0 [14,13,11,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3469:=zb 15 0 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3473:=zb 15 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3538:=zb 22 1 (by decide)
  have Z3539:=zb 22 2 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3577:=zb 26 3 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3644:=zb 34 1 (by decide)
  have Z3645:=zb 34 2 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3694:=zb 39 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  intro h16 h56 h70 h78 h81 h90 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u66 := (R u81 (R u65 (zu 0 1 [1,16] (by decide)) 65) 81)
  have u67 := (R u81 (R u65 (zu 0 1 [2,16] (by decide)) 65) 81)
  have u69 := (R u81 (R u65 (zu 0 1 [4,16] (by decide)) 65) 81)
  have u73 := (R u81 (R u65 (zu 0 1 [8,16] (by decide)) 65) 81)
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u17 := (R u81 (m.sepC 16 (by decide)) 81)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u114 := (R u113 (R u81 (zu 48 1 [49,16] (by decide)) 81) 113)
  have u115 := (R u113 (R u81 (zu 48 1 [50,16] (by decide)) 81) 113)
  have u117 := (R u113 (R u81 (zu 48 1 [52,16] (by decide)) 81) 113)
  have u121 := (R u113 (R u81 (zu 48 1 [56,16] (by decide)) 81) 113)
  have u97 := (R u113 (R u81 (zu 48 1 [32,16] (by decide)) 81) 113)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u82 := (R u113 (R u81 (R u65 (zu 16 1 [17,0,48] (by decide)) 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 (zu 16 1 [18,0,48] (by decide)) 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 (zu 16 1 [20,0,48] (by decide)) 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 (zu 16 1 [24,0,48] (by decide)) 65) 81) 113)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have good : Claims4 f s33044 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 47 2 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u85 85),bk1.1.1.1.1.2.1⟩,⟨Z1215,(zp true [7,28,47] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z1867,(R (zp true [19,41,55] [] 0 0 (by decide)) u56 56),Z1867,Z1867⟩,⟨(R Z2811 u56 56),(zp false [9,63] [40] 1 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z372,(R u81 (zp true [11,22] [16] 1 0 (by decide)) 81),(R (zp false [24,29,30] [] 0 0 (by decide)) u89 89),Z372⟩,⟨Z1371,(zp true [11,21,35] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2048,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),Z2048,Z2048⟩,⟨Z3087,(R (zp false [3,18,63] [] 0 0 (by decide)) u83 83),Z3087,Z3087⟩⟩,⟨⟨(R u16 Z732 16),(R (R u81 (zp true [25,38] [16] 1 0 (by decide)) 81) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1516 u85 85),(R (zp true [11,41,55] [] 0 0 (by decide)) u56 56),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u126 Z3302 126),(R (zp false [9,17,30] [] 0 0 (by decide)) u82 82),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(zp true [7,11,59] [] 0 0 (by decide)),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1625,(zp true [14,31,37] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2478,(zp true [31,35,38] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨Z3553,(R (R (zp false [17,24,57] [] 0 0 (by decide)) u82 82) u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,(zb 53 1 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u85 85),Z158⟩,⟨Z1240,(zp true [7,35,59] [] 0 0 (by decide)),Z1240,Z1240⟩,⟨Z1888,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1888,Z1888⟩,⟨Z2872,(R (zp false [20,23] [40] 1 0 (by decide)) u85 85),Z2872,Z2872⟩⟩,⟨⟨Z459,(R u81 (zp true [14,28] [16] 1 0 (by decide)) 81),(zp false [27,29,53] [] 0 0 (by decide)),Z459⟩,⟨Z1414,(zp true [11,22,62] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨Z2079,(R (zp true [22,28,55] [] 0 0 (by decide)) u56 56),Z2079,Z2079⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [3,27,51] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R u16 Z795 16),(R u81 (zp true [28,31] [16] 1 0 (by decide)) 81),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u126 (R u78 Z1565 78) 126),(zp true [14,19,62] [] 0 0 (by decide)),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3328,(R (zp false [9,24,39] [] 0 0 (by decide)) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z1102,(zp true [7,14,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1653,(R (zp true [14,41,55] [] 0 0 (by decide)) u56 56),Z1653,Z1653⟩,⟨bk49.1.2.1.2.1,(zp true [31,41,62] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3591,(R (zp false [17,29,63] [] 0 0 (by decide)) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(zb 59 4 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨Z1267,(R (zp true [7,55,62] [] 0 0 (by decide)) u56 56),Z1267,Z1267⟩,⟨(R Z1968 u6 6),(R (zp true [21,28,55] [] 0 0 (by decide)) u56 56),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2890,(zp false [23,29] [46] 0 1 (by decide)),Z2890,Z2890⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R u81 (zp true [19,59] [16] 1 0 (by decide)) 81),(zp false [29,39,54] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1430,(zp true [11,26,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨Z2096,(R (zp true [22,38,55] [] 0 0 (by decide)) u56 56),Z2096,Z2096⟩,⟨(R u126 (R Z3210 u110 110) 126),(zp false [3,39,63] [] 0 0 (by decide)),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z908 u17 17),(R u81 (zp true [31,59] [16] 1 0 (by decide)) 81),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1587,(zp true [14,22,31] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk45.1.2.2.2.2.2,(R (zp true [26,31,55] [] 0 0 (by decide)) u56 56),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3460,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u82 82) u83 83),Z3460,Z3460⟩⟩,⟨⟨Z1155,(zp true [7,21,38] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1731,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1731,Z1731⟩,⟨(R Z2650 u56 56),(R (zp true [37,38,55] [] 0 0 (by decide)) u56 56),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3644,(R (zp false [18,23,51] [] 0 0 (by decide)) u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z336,(R u81 (zp true [7,21] [16] 1 0 (by decide)) 81),(zp false [23,29,53] [] 0 0 (by decide)),Z336⟩,⟨Z1319,(zp true [11,14,62] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2017,(zp true [21,38,47] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk107.2.2.2.2.1.2,(zp false [3,6,29] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z615,(R u81 (zp true [22,26] [16] 1 0 (by decide)) 81),Z615,Z615⟩,⟨(R Z1461 u90 90),(zp true [11,31,59] [] 0 0 (by decide)),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2201,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z2201,Z2201⟩,⟨Z3263,(zp false [6,23,29] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z997,(R u81 (zp true [47,62] [16] 1 0 (by decide)) 81),Z997,Z997⟩,⟨Z1609,(zp true [14,26,37] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk109.2.1.2.1.1,(zp true [28,31,47] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3501,(R (zp false [17,23,27] [] 0 0 (by decide)) u82 82),Z3501,Z3501⟩⟩,⟨⟨Z1183,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z1183,Z1183⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,31,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u56 56),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3707,(R (zp false [18,29,51] [] 0 0 (by decide)) u83 83),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 47 5 (by decide)),(R (R (zp false [20,24,30] [] 0 0 (by decide)) u85 85) u89 89),bk1.1.1.2.1.2.2⟩,⟨(R Z1226 u56 56),(zp true [7,31,35] [] 0 0 (by decide)),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1875,(R (zp true [19,55,59] [] 0 0 (by decide)) u56 56),Z1875,Z1875⟩,⟨Z2823,(R (zp false [17,23] [40] 1 0 (by decide)) u82 82),Z2823,Z2823⟩⟩,⟨⟨(R u70 Z382 70),(R u81 (zp true [11,31] [16] 1 0 (by decide)) 81),(R (zp false [24,29,57] [] 0 0 (by decide)) u89 89),(R u70 Z382 70)⟩,⟨Z1382,(zp true [11,21,47] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2053,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z2053,Z2053⟩,⟨Z3093,(R (zp false [3,20,39] [] 0 0 (by decide)) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R Z772 u80 80),(R (R u81 (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) 81) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1520,(zp true [11,47,59] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk107.1.2.2.1.1,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u126 Z3306 126),(R (zp false [9,17,63] [] 0 0 (by decide)) u82 82),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1044,(zp true [7,14,22] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R u16 Z1631 16),(R (zp true [14,31,55] [] 0 0 (by decide)) u56 56),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2485 u80 80) u110 110),(zp true [31,37,41] [] 0 0 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3564,(R (zp false [17,27,39] [] 0 0 (by decide)) u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z162,(zb 54 1 (by decide)),(R (zp false [20,29,63] [] 0 0 (by decide)) u85 85),Z162⟩,⟨Z1244,(zp true [7,37,59] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2877,(R (zp false [20,29] [40] 1 0 (by decide)) u85 85),Z2877,Z2877⟩⟩,⟨⟨Z475,(R u81 (zp true [14,47] [16] 1 0 (by decide)) 81),(zp false [27,57,63] [] 0 0 (by decide)),Z475⟩,⟨Z1418,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1418,Z1418⟩,⟨Z2083,(zp true [22,31,41] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨(R u126 Z3188 126),(zp false [3,29,51] [] 0 0 (by decide)),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R u81 (zp true [28,41] [16] 1 0 (by decide)) 81),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1575,(zp true [14,21,28] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3353,(zp false [9,27,30] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z1110,(zp true [7,19,35] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1660,(zp true [14,47,59] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk49.1.2.2.2.2.1,(R (zp true [31,55,59] [] 0 0 (by decide)) u56 56),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3599,(R (zp false [17,53,57] [] 0 0 (by decide)) u82 82),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),(m.conC 7 (by decide)),(R (zp false [23,24,57] [] 0 0 (by decide)) u89 89),(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1279 u17 17),(zp true [11,14,22] [] 0 0 (by decide)),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1975,(zp true [21,35,41] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2946,(zp false [23,63] [40] 1 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z576 16),(R u81 (zp true [21,26] [16] 1 0 (by decide)) 81),(zp false [29,51,63] [] 0 0 (by decide)),(R u16 Z576 16)⟩,⟨Z1434,(zp true [11,28,38] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨Z2100,(zp true [22,41,62] [] 0 0 (by decide)),Z2100,Z2100⟩,⟨Z3234,(R (R (zp false [6,17,20] [] 0 0 (by decide)) u82 82) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R Z958 u17 17),(R u81 (zp true [37,41] [16] 1 0 (by decide)) 81),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1591,(zp true [14,22,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk45.1.2.2.1.1,(R (zp true [26,35,55] [] 0 0 (by decide)) u56 56),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3465,(R (R (zp false [17,18,63] [] 0 0 (by decide)) u82 82) u83 83),Z3465,Z3465⟩⟩,⟨⟨Z1161,(zp true [7,21,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1756,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),Z1756,Z1756⟩,⟨(R Z2654 u56 56),(zp true [37,47,62] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3654,(R (R (zp false [18,24,30] [] 0 0 (by decide)) u83 83) u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u81 (zp true [7,26] [16] 1 0 (by decide)) 81),(zp false [23,33,39] [] 0 0 (by decide)),(R (R Z349 u67 67) u69 69)⟩,⟨Z1323,(zp true [11,19,35] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2022,(zp true [21,41,47] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z3052,(R (R (zp false [3,17,20] [] 0 0 (by decide)) u82 82) u85 85),Z3052,Z3052⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R u81 (zp true [22,37] [16] 1 0 (by decide)) 81),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1466,(zp true [11,35,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R Z2206 u110 110),(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3274,(zp false [6,29,30] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨Z1001,(zp true [7,11,14] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1613,(zp true [14,26,59] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk45.2.1.2.2.1,(R (zp true [28,35,55] [] 0 0 (by decide)) u56 56),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3519,(R (zp false [17,23,39] [] 0 0 (by decide)) u82 82),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u90 90),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1841,(zp true [19,31,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [20] [40,46] 1 0 (by decide)) u85 85),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,⟨Z3715,(R (zp false [18,30,63] [] 0 0 (by decide)) u83 83),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(zb 48 5 (by decide)),(R (R (zp false [20,24,54] [] 0 0 (by decide)) u85 85) u89 89),bk1.1.2.2.1.2.2⟩,⟨Z1231,(zp true [7,31,47] [] 0 0 (by decide)),Z1231,Z1231⟩,⟨Z1879,(zp true [21,22,28] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R (R Z2836 u115 115) u117 117),(R (zp false [17,29] [46] 0 1 (by decide)) u82 82),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z389,(R u81 (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) 81),(R (zp false [24,30,57] [] 0 0 (by decide)) u89 89),Z389⟩,⟨Z1392,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z1392,Z1392⟩,⟨Z2060,(zp true [22,26,28] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z3099,(zp false [3,23,39] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z776,(R u81 (zp true [26,31] [16] 1 0 (by decide)) 81),Z776,Z776⟩,⟨(R (R Z1543 u14 14) u62 62),(zp true [14,19,22] [] 0 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3310,(R (zp false [9,20,29] [] 0 0 (by decide)) u85 85),Z3310,Z3310⟩⟩,⟨⟨(R Z1064 u17 17),(zp true [7,14,31] [] 0 0 (by decide)),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u16 Z1637 16),(zp true [14,35,47] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.1.1.2.2.1,(zp true [31,37,62] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3572,(R (zp false [17,27,63] [] 0 0 (by decide)) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z166,(m.conC 9 (by decide)),(R (zp false [20,33,63] [] 0 0 (by decide)) u85 85),Z166⟩,⟨Z1248,(zp true [7,38,59] [] 0 0 (by decide)),Z1248,Z1248⟩,⟨(R (R (R Z1939 u69 69) u97 97) u117 117),(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),(R (R (R Z1939 u69 69) u97 97) u117 117),(R (R (R Z1939 u69 69) u97 97) u117 117)⟩,⟨Z2881,(R (zp false [20,39] [40] 1 0 (by decide)) u85 85),Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),(R u81 (zp true [19,21] [16] 1 0 (by decide)) 81),(zp false [29,30,54] [] 0 0 (by decide)),(R (R (R Z509 u66 66) u73 73) u90 90)⟩,⟨Z1422,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z1422,Z1422⟩,⟨Z2087,(zp true [22,31,62] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨(R u126 Z3195 126),(zp false [3,30,39] [] 0 0 (by decide)),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z895,(R u81 (zp true [28,62] [16] 1 0 (by decide)) 81),Z895,Z895⟩,⟨Z1579,(zp true [14,21,41] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk107.2.1.2.2.1.1,(zp true [26,28,31] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3395,(zp false [9,29,30] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨(R u70 Z1137 70),(R (zp true [7,19,55] [] 0 0 (by decide)) u56 56),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1672 u80 80),(zp true [14,59,62] [] 0 0 (by decide)),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨bk49.2.1.1.2.2.2,(R (zp true [35,38,55] [] 0 0 (by decide)) u56 56),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3616,(R (R (R (zp false [18,20,24] [] 0 0 (by decide)) u83 83) u85 85) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z300,(zb 62 2 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),Z300⟩,⟨Z1311,(zp true [11,14,31] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R u70 Z1985 70),(zp true [21,35,62] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2968 u62 62),(R (zp false [24,63] [40] 1 0 (by decide)) u89 89),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z594,(R u81 (zp true [21,37] [16] 1 0 (by decide)) 81),(zp false [29,57,63] [] 0 0 (by decide)),Z594⟩,⟨Z1447,(zp true [11,28,59] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [22,55,59] [] 0 0 (by decide)) u56 56),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3246,(R (R (zp false [6,18,20] [] 0 0 (by decide)) u83 83) u85 85),Z3246,Z3246⟩⟩,⟨⟨Z989,(R u81 (zp true [38,47] [16] 1 0 (by decide)) 81),Z989,Z989⟩,⟨Z1601,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1601,Z1601⟩,⟨(R u45 Z2312 45),(R (zp true [26,41,55] [] 0 0 (by decide)) u56 56),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3488,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u82 82) u85 85),Z3488,Z3488⟩⟩,⟨⟨Z1165,(zp true [7,22,35] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),(zp true [19,26,47] [] 0 0 (by decide)),(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩,⟨Z2674,(R (zp true [38,47,55] [] 0 0 (by decide)) u56 56),Z2674,Z2674⟩,⟨Z3674,(R (R (zp false [18,24,63] [] 0 0 (by decide)) u83 83) u89 89),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u16 Z358 16),(R u81 (zp true [7,38] [16] 1 0 (by decide)) 81),(zp false [23,53,57] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1327,(zp true [11,19,47] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2032,(R (zp true [21,47,55] [] 0 0 (by decide)) u56 56),Z2032,Z2032⟩,⟨Z3073,(R (zp false [3,17,51] [] 0 0 (by decide)) u82 82),Z3073,Z3073⟩⟩,⟨⟨bk109.1.1.1.1.1,(R u81 (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) 81),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1477,(zp true [11,35,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 Z3293 126),(zp false [6,29,53] [] 0 0 (by decide)),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z1005,(zp true [7,11,28] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1617,(zp true [14,28,37] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [28,38,55] [] 0 0 (by decide)) u56 56),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3536,(R (zp false [17,23,57] [] 0 0 (by decide)) u82 82),Z3536,Z3536⟩⟩,⟨⟨Z1202,(zp true [7,26,47] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z1853,(R (zp true [19,35,55] [] 0 0 (by decide)) u56 56),Z1853,Z1853⟩,⟨(R u126 Z2774 126),(zp false [6,29] [40] 1 0 (by decide)),(R u126 Z2774 126),(R u126 Z2774 126)⟩,⟨Z3721,(R (zp false [20,23,27] [] 0 0 (by decide)) u85 85),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.1,(zb 51 3 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u85 85),bk1.2.1.2.1.1⟩,⟨Z1235,(zp true [7,35,38] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨Z1884,(zp true [21,22,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2868,(R (zp false [18,23] [40] 1 0 (by decide)) u83 83),Z2868,Z2868⟩⟩,⟨⟨Z398,(R u81 (zp true [14,21] [16] 1 0 (by decide)) 81),(R (zp false [24,51,63] [] 0 0 (by decide)) u89 89),Z398⟩,⟨(R (R Z1410 u83 83) u89 89),(zp true [11,22,37] [] 0 0 (by decide)),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R Z2074 u56 56),(zp true [22,26,62] [] 0 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z3104,(R (zp false [3,24,39] [] 0 0 (by decide)) u89 89),Z3104,Z3104⟩⟩,⟨⟨(R u16 Z785 16),(R u81 (zp true [26,47] [16] 1 0 (by decide)) 81),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u126 (R u78 Z1555 78) 126),(zp true [14,19,41] [] 0 0 (by decide)),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3322,(zp false [9,23,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z1096,(zp true [7,14,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R u16 Z1644 16),(R (zp true [14,37,55] [] 0 0 (by decide)) u56 56),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 (R Z2505 u17 17) 49),(zp true [31,38,62] [] 0 0 (by decide)),(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩,⟨Z3578,(R (zp false [17,29,51] [] 0 0 (by decide)) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z186,(zb 59 1 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u85 85),Z186⟩,⟨Z1252,(R (zp true [7,47,55] [] 0 0 (by decide)) u56 56),Z1252,Z1252⟩,⟨Z1964,(zp true [21,28,35] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2885,(R (zp false [20,57] [40] 1 0 (by decide)) u85 85),Z2885,Z2885⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R u81 (zp true [19,28] [16] 1 0 (by decide)) 81),(zp false [29,33,54] [] 0 0 (by decide)),bk43.1.1.2.1.2.1⟩,⟨Z1426,(zp true [11,26,41] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨Z2092,(zp true [22,37,47] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨(R u126 (R Z3205 u110 110) 126),(zp false [3,39,51] [] 0 0 (by decide)),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R Z904 u17 17),(R u81 (zp true [31,41] [16] 1 0 (by decide)) 81),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1583,(zp true [14,21,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk107.2.1.2.2.1.2,(zp true [26,31,35] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3434,(R (R (R (zp false [17,18,20] [] 0 0 (by decide)) u82 82) u83 83) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z1151,(zp true [7,21,26] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R Z1676 u80 80),(zp true [19,22,47] [] 0 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2628,(zp true [35,47,59] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3633,(R (R (zp false [18,23,24] [] 0 0 (by decide)) u83 83) u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z320,(R u81 (zp true [47] [16,32] 1 0 (by decide)) 81),(zp false [23,29,30] [] 0 0 (by decide)),Z320⟩,⟨Z1315,(zp true [11,14,41] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z1997,(R (zp true [21,37,55] [] 0 0 (by decide)) u56 56),Z1997,Z1997⟩,⟨Z2999,(zp false [29,63] [40] 1 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z611,(R u81 (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) 81),Z611,Z611⟩,⟨Z1457,(zp true [11,31,38] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨Z2177,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z2177,Z2177⟩,⟨Z3258,(R (zp false [6,20,27] [] 0 0 (by decide)) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z993,(R u81 (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) 81),Z993,Z993⟩,⟨Z1605,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1605,Z1605⟩,⟨bk109.1.2.2.1.1,(R (zp true [26,55,62] [] 0 0 (by decide)) u56 56),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3495,(R (R (zp false [17,20,54] [] 0 0 (by decide)) u82 82) u85 85),Z3495,Z3495⟩⟩,⟨⟨Z1172,(zp true [7,22,59] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,28,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R (R Z2678 u114 114) u115 115),(zp true [41,47,59] [] 0 0 (by decide)),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3683,(R (zp false [18,27,63] [] 0 0 (by decide)) u83 83),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u16 Z362 16),(R u81 (zp true [7,59] [16] 1 0 (by decide)) 81),(R (zp false [24,27,39] [] 0 0 (by decide)) u89 89),(R u16 Z362 16)⟩,⟨Z1333,(zp true [11,21,22] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨Z2043,(R (zp true [21,55,62] [] 0 0 (by decide)) u56 56),Z2043,Z2043⟩,⟨Z3077,(R (zp false [3,18,27] [] 0 0 (by decide)) u83 83),Z3077,Z3077⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R u81 (zp true [25,28] [16] 1 0 (by decide)) 81) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1490,(zp true [11,37,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u43 Z2225 43),(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3298,(R (zp false [9,17,23] [] 0 0 (by decide)) u82 82),Z3298,Z3298⟩⟩,⟨⟨Z1033,(zp true [7,11,38] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1621,(R (zp true [14,28,55] [] 0 0 (by decide)) u56 56),Z1621,Z1621⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [28,47,59] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3542,(R (R (zp false [17,24,30] [] 0 0 (by decide)) u82 82) u89 89),Z3542,Z3542⟩⟩,⟨⟨Z1207,(zp true [7,28,31] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z1862,(zp true [19,37,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2787,(zp false [9,23] [40] 1 0 (by decide)),Z2787,Z2787⟩,⟨Z3739,(R (zp false [20,23,39] [] 0 0 (by decide)) u85 85),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 47 3 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u85 85),bk1.1.1.1.2.1⟩,⟨Z1218,(R (zp true [7,28,55] [] 0 0 (by decide)) u56 56),Z1218,Z1218⟩,⟨Z1869,(R (zp true [19,47,55] [] 0 0 (by decide)) u56 56),Z1869,Z1869⟩,⟨(R Z2812 u56 56),(R (R (zp false [17,18] [40] 1 0 (by decide)) u82 82) u83 83),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u16 Z373 16),(R (R u81 (zp true [11,25] [16] 1 0 (by decide)) 81) u90 90),(R (zp false [24,29,51] [] 0 0 (by decide)) u89 89),(R u16 Z373 16)⟩,⟨Z1374,(zp true [11,21,37] [] 0 0 (by decide)),Z1374,Z1374⟩,⟨Z2049,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z2049,Z2049⟩,⟨Z3089,(R (zp false [3,20,23] [] 0 0 (by decide)) u85 85),Z3089,Z3089⟩⟩,⟨⟨Z750,(R (R u81 (zp true [25,41] [16] 1 0 (by decide)) 81) u90 90),Z750,Z750⟩,⟨(R (R Z1517 u85 85) u89 89),(zp true [11,41,59] [] 0 0 (by decide)),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u126 Z3303 126),(R (zp false [9,17,39] [] 0 0 (by decide)) u82 82),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(zp true [7,11,62] [] 0 0 (by decide)),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1627,(zp true [14,31,38] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R Z2482 u110 110),(zp true [31,35,47] [] 0 0 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3557,(R (R (zp false [17,24,63] [] 0 0 (by decide)) u82 82) u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z159,(zb 53 2 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u85 85),Z159⟩,⟨Z1241,(zp true [7,35,62] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z1889,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1889,Z1889⟩,⟨Z2873,(R (zp false [20,23] [46] 0 1 (by decide)) u85 85),Z2873,Z2873⟩⟩,⟨⟨Z463,(R u81 (zp true [14,31] [16] 1 0 (by decide)) 81),(zp false [27,29,57] [] 0 0 (by decide)),Z463⟩,⟨Z1415,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1415,Z1415⟩,⟨Z2080,(zp true [22,28,59] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨bk109.2.2.2.2.1,(zp false [3,27,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z796 16),(R u81 (zp true [28,35] [16] 1 0 (by decide)) 81),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1572,(zp true [14,21,22] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3335,(R (zp false [9,24,57] [] 0 0 (by decide)) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1104,(zp true [7,19,26] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1655,(zp true [14,41,59] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk49.1.2.2.1.2.2,(R (zp true [31,47,55] [] 0 0 (by decide)) u56 56),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3593,(R (zp false [17,30,53] [] 0 0 (by decide)) u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(zb 59 5 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1275 u17 17),(zp true [7,59,62] [] 0 0 (by decide)),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R Z1969 u6 6),(zp true [21,28,59] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2891,(zp false [23,30] [40] 1 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R u81 (zp true [19,62] [16] 1 0 (by decide)) 81),(zp false [29,39,63] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1431,(zp true [11,28,31] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨Z2097,(zp true [22,38,62] [] 0 0 (by decide)),Z2097,Z2097⟩,⟨Z3211,(zp false [3,51,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z941,(R u81 (zp true [31,62] [16] 1 0 (by decide)) 81),Z941,Z941⟩,⟨Z1588,(zp true [14,22,35] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk45.1.2.2.2.2.1,(zp true [26,31,59] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3462,(R (R (zp false [17,18,39] [] 0 0 (by decide)) u82 82) u83 83),Z3462,Z3462⟩⟩,⟨⟨Z1158,(zp true [7,21,47] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1742,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z1742,Z1742⟩,⟨(R Z2651 u56 56),(zp true [37,41,47] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3645,(R (zp false [18,23,63] [] 0 0 (by decide)) u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z346,(zp true [7,21] [32] 0 0 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),Z346⟩,⟨Z1320,(zp true [11,19,22] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2018,(R (zp true [21,38,55] [] 0 0 (by decide)) u56 56),Z2018,Z2018⟩,⟨bk107.2.2.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z616 u80 80),(R u81 (zp true [22,28] [16] 1 0 (by decide)) 81),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1462 u90 90),(zp true [11,31,62] [] 0 0 (by decide)),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R Z2202 u110 110),(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3264,(R (zp false [6,24,27] [] 0 0 (by decide)) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z998,(R u81 (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) 81),Z998,Z998⟩,⟨Z1610,(zp true [14,26,41] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp true [28,31,55] [] 0 0 (by decide)) u56 56),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3503,(R (zp false [17,23,29] [] 0 0 (by decide)) u82 82),Z3503,Z3503⟩⟩,⟨⟨Z1184,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z1184,Z1184⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),(zp true [19,31,47] [] 0 0 (by decide)),(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩,⟨bk49.2.1.2.2.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u56 56),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3708,(R (zp false [18,29,53] [] 0 0 (by decide)) u83 83),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(zb 48 1 (by decide)),(R (R (zp false [20,24,39] [] 0 0 (by decide)) u85 85) u89 89),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1227 u56 56),(zp true [7,31,37] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1876,(R (zp true [19,55,62] [] 0 0 (by decide)) u56 56),Z1876,Z1876⟩,⟨Z2833,(R (zp false [17,23] [46] 0 1 (by decide)) u82 82),Z2833,Z2833⟩⟩,⟨⟨(R u70 Z383 70),(R u81 (zp true [11,35] [16] 1 0 (by decide)) 81),(R (zp false [24,29,63] [] 0 0 (by decide)) u89 89),(R u70 Z383 70)⟩,⟨Z1383,(R (zp true [11,21,55] [] 0 0 (by decide)) u56 56),Z1383,Z1383⟩,⟨Z2054,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z2054,Z2054⟩,⟨Z3094,(R (zp false [3,20,63] [] 0 0 (by decide)) u85 85),Z3094,Z3094⟩⟩,⟨⟨(R Z773 u80 80),(R (R u81 (zp true [25,59] [16] 1 0 (by decide)) 81) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1521,(zp true [11,47,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3307,(R (R (zp false [9,18,24] [] 0 0 (by decide)) u83 83) u89 89),Z3307,Z3307⟩⟩,⟨⟨Z1050,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z1050,Z1050⟩,⟨Z1632,(zp true [14,31,59] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨(R Z2486 u80 80),(zp true [31,37,47] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3566,(R (zp false [17,27,51] [] 0 0 (by decide)) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z163,(zb 54 2 (by decide)),(R (zp false [20,30,51] [] 0 0 (by decide)) u85 85),Z163⟩,⟨Z1245,(zp true [7,37,62] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2878,(R (zp false [20,29] [46] 0 1 (by decide)) u85 85),Z2878,Z2878⟩⟩,⟨⟨(R Z484 u14 14),(R u81 (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) 81),(zp false [29,30,39] [] 0 0 (by decide)),(R Z484 u14 14)⟩,⟨Z1419,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1419,Z1419⟩,⟨Z2084,(zp true [22,31,47] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R u126 Z3189 126),(zp false [3,29,53] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(R u81 (zp true [28,47] [16] 1 0 (by decide)) 81),(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1576,(zp true [14,21,35] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk43.2.2.1.1.1,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u90 90),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3357,(zp false [9,27,39] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z1113,(zp true [7,19,38] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1662,(zp true [14,47,62] [] 0 0 (by decide)),Z1662,Z1662⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [31,55,62] [] 0 0 (by decide)) u56 56),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3613,(R (zp false [17,53,63] [] 0 0 (by decide)) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),(zb 62 0 (by decide)),(R (zp false [23,24,63] [] 0 0 (by decide)) u89 89),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1308,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1308,Z1308⟩,⟨(R u70 Z1976 70),(zp true [21,35,47] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2949,(zp false [23,63] [46] 0 1 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R u16 Z577 16),(R u81 (zp true [21,28] [16] 1 0 (by decide)) 81),(zp false [29,53,54] [] 0 0 (by decide)),(R u16 Z577 16)⟩,⟨Z1444,(zp true [11,28,41] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨Z2101,(R (zp true [22,47,55] [] 0 0 (by decide)) u56 56),Z2101,Z2101⟩,⟨Z3235,(R (zp false [6,17,23] [] 0 0 (by decide)) u82 82),Z3235,Z3235⟩⟩,⟨⟨(R Z959 u17 17),(R u81 (zp true [37,47] [16] 1 0 (by decide)) 81),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1592,(zp true [14,22,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk45.1.2.2.1.2.1,(zp true [26,37,47] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3469,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u82 82) u85 85),Z3469,Z3469⟩⟩,⟨⟨Z1162,(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),Z1162,Z1162⟩,⟨Z1768,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1768,Z1768⟩,⟨Z2671,(R (zp true [37,55,59] [] 0 0 (by decide)) u56 56),Z2671,Z2671⟩,⟨Z3656,(R (R (zp false [18,24,39] [] 0 0 (by decide)) u83 83) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),(R u81 (zp true [7,28] [16] 1 0 (by decide)) 81),(zp false [23,33,53] [] 0 0 (by decide)),(R Z350 u69 69)⟩,⟨Z1324,(zp true [11,19,37] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2025,(R (zp true [21,41,55] [] 0 0 (by decide)) u56 56),Z2025,Z2025⟩,⟨Z3057,(R (zp false [3,17,23] [] 0 0 (by decide)) u82 82),Z3057,Z3057⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R u81 (zp true [22,38] [16] 1 0 (by decide)) 81),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1467,(zp true [11,35,47] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3283,(zp false [6,29,33] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨Z1002,(zp true [7,11,19] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1614,(zp true [14,26,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [28,37,47] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3521,(R (zp false [17,23,51] [] 0 0 (by decide)) u82 82),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1847,(zp true [19,35,37] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R Z2757 u56 56),(R (zp false [3,20] [40] 1 0 (by decide)) u85 85),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3716,(R (zp false [18,39,51] [] 0 0 (by decide)) u83 83),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1.1,(zb 51 0 (by decide)),(R (R (zp false [20,24,57] [] 0 0 (by decide)) u85 85) u89 89),bk1.1.2.2.2.1.1⟩,⟨Z1232,(R (zp true [7,31,55] [] 0 0 (by decide)) u56 56),Z1232,Z1232⟩,⟨Z1880,(zp true [21,22,35] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2838 u115 115),(R (zp false [17,57] [40] 1 0 (by decide)) u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u70 Z391 70),(R u81 (zp true [11,59] [16] 1 0 (by decide)) 81),(R (zp false [24,30,63] [] 0 0 (by decide)) u89 89),(R u70 Z391 70)⟩,⟨Z1393,(zp true [11,22,26] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2062,(zp true [22,26,31] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z3100,(zp false [3,23,51] [] 0 0 (by decide)),Z3100,Z3100⟩⟩,⟨⟨(R u16 Z782 16),(R u81 (zp true [26,35] [16] 1 0 (by decide)) 81),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u78 Z1548 78),(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3315,(R (zp false [9,20,53] [] 0 0 (by decide)) u85 85),Z3315,Z3315⟩⟩,⟨⟨(R Z1065 u17 17),(zp true [7,14,35] [] 0 0 (by decide)),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u16 Z1639 16),(R (zp true [14,35,55] [] 0 0 (by decide)) u56 56),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.1.2.1.2.1,(zp true [31,38,41] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3574,(R (zp false [17,29,30] [] 0 0 (by decide)) u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z167,(zb 57 3 (by decide)),(R (zp false [20,39,57] [] 0 0 (by decide)) u85 85),Z167⟩,⟨Z1249,(zp true [7,38,62] [] 0 0 (by decide)),Z1249,Z1249⟩,⟨Z1943,(zp true [21,26,28] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2882,(R (zp false [20,51] [40] 1 0 (by decide)) u85 85),Z2882,Z2882⟩⟩,⟨⟨Z512,(R u81 (zp true [19,22] [16] 1 0 (by decide)) 81),(zp false [29,30,63] [] 0 0 (by decide)),Z512⟩,⟨Z1423,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1423,Z1423⟩,⟨Z2089,(zp true [22,35,47] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨(R u126 Z3197 126),(zp false [3,33,39] [] 0 0 (by decide)),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z896,(R u81 (zp true [31,35] [16] 1 0 (by decide)) 81),Z896,Z896⟩,⟨Z1580,(zp true [14,21,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk107.2.1.2.1.1,(zp true [26,28,47] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3417,(zp false [9,29,57] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(zp true [7,19,62] [] 0 0 (by decide)),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1673,(zp true [19,22,26] [] 0 0 (by decide)),Z1673,Z1673⟩,⟨bk49.2.1.1.1.2.1,(zp true [35,41,47] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3618,(R (R (zp false [18,20,27] [] 0 0 (by decide)) u83 83) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z308,(zb 62 3 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),Z308⟩,⟨Z1312,(zp true [11,14,35] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u70 Z1988 70),(zp true [21,37,38] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2971 u62 62),(zp false [29,39] [40] 1 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z599,(R u81 (zp true [21,38] [16] 1 0 (by decide)) 81),(zp false [33,51,63] [] 0 0 (by decide)),Z599⟩,⟨Z1448,(zp true [11,28,62] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨Z2155,(R (zp true [22,55,62] [] 0 0 (by decide)) u56 56),Z2155,Z2155⟩,⟨Z3250,(R (zp false [6,18,23] [] 0 0 (by decide)) u83 83),Z3250,Z3250⟩⟩,⟨⟨Z990,(R u81 (R (zp true [38,55] [16] 1 0 (by decide)) u56 56) 81),Z990,Z990⟩,⟨Z1602,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1602,Z1602⟩,⟨bk109.2.1.1.2.2.2,(R (zp true [26,47,55] [] 0 0 (by decide)) u56 56),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3489,(R (R (zp false [17,20,39] [] 0 0 (by decide)) u82 82) u85 85),Z3489,Z3489⟩⟩,⟨⟨Z1166,(zp true [7,22,37] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),(zp true [19,26,62] [] 0 0 (by decide)),(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (zp true [38,55,59] [] 0 0 (by decide)) u56 56),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3675,(R (zp false [18,27,29] [] 0 0 (by decide)) u83 83),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z359,(R u81 (zp true [7,41] [16] 1 0 (by decide)) 81),(zp false [23,57,63] [] 0 0 (by decide)),Z359⟩,⟨Z1328,(R (zp true [11,19,55] [] 0 0 (by decide)) u56 56),Z1328,Z1328⟩,⟨Z2035,(zp true [21,47,59] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z3074,(R (zp false [3,17,63] [] 0 0 (by decide)) u82 82),Z3074,Z3074⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R u81 (zp true [22,59] [16] 1 0 (by decide)) 81),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1487,(zp true [11,37,47] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u126 Z3294 126),(zp false [6,29,54] [] 0 0 (by decide)),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z1007,(zp true [7,11,31] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1618,(zp true [14,28,38] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [28,41,47] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3538,(R (zp false [17,23,63] [] 0 0 (by decide)) u82 82),Z3538,Z3538⟩⟩,⟨⟨Z1203,(R (zp true [7,26,55] [] 0 0 (by decide)) u56 56),Z1203,Z1203⟩,⟨Z1856,(zp true [19,35,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u126 Z2775 126),(zp false [6,29] [46] 0 1 (by decide)),(R u126 Z2775 126),(R u126 Z2775 126)⟩,⟨Z3722,(R (zp false [20,23,29] [] 0 0 (by decide)) u85 85),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 4 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u85 85),bk1.2.1.1.2.1.2⟩,⟨Z1236,(zp true [7,35,41] [] 0 0 (by decide)),Z1236,Z1236⟩,⟨Z1885,(zp true [21,22,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2869,(R (zp false [18,29] [40] 1 0 (by decide)) u83 83),Z2869,Z2869⟩⟩,⟨⟨(R Z404 u80 80),(R u81 (zp true [14,22] [16] 1 0 (by decide)) 81),(R (zp false [24,57,63] [] 0 0 (by decide)) u89 89),(R Z404 u80 80)⟩,⟨(R Z1411 u83 83),(zp true [11,22,47] [] 0 0 (by decide)),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2076,(zp true [22,28,31] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z3105,(R (zp false [3,24,51] [] 0 0 (by decide)) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z786 16),(R u81 (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) 81),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u78 Z1559 78),(zp true [14,19,47] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3325,(R (zp false [9,24,27] [] 0 0 (by decide)) u89 89),Z3325,Z3325⟩⟩,⟨⟨Z1097,(zp true [7,14,47] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R u16 Z1645 16),(zp true [14,38,47] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.2.1.2.2.2,(zp true [31,41,47] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3579,(R (zp false [17,29,53] [] 0 0 (by decide)) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z187,(zb 59 2 (by decide)),(R (zp false [20,54,63] [] 0 0 (by decide)) u85 85),Z187⟩,⟨Z1253,(zp true [7,47,59] [] 0 0 (by decide)),Z1253,Z1253⟩,⟨(R Z1965 u6 6),(zp true [21,28,37] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2886,(R (zp false [20,63] [40] 1 0 (by decide)) u85 85),Z2886,Z2886⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R u81 (zp true [19,31] [16] 1 0 (by decide)) 81),(zp false [29,33,63] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1427,(zp true [11,26,47] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨Z2093,(R (zp true [22,37,55] [] 0 0 (by decide)) u56 56),Z2093,Z2093⟩,⟨(R u126 (R Z3207 u110 110) 126),(zp false [3,39,53] [] 0 0 (by decide)),(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩,⟨⟨(R Z905 u17 17),(R u81 (zp true [31,47] [16] 1 0 (by decide)) 81),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1584,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1584,Z1584⟩,⟨bk107.2.1.1.2.2.2,(zp true [26,31,37] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3436,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u82 82) u83 83),Z3436,Z3436⟩⟩,⟨⟨Z1152,(zp true [7,21,28] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R Z1677 u80 80),(R (zp true [19,22,55] [] 0 0 (by decide)) u56 56),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2637,(zp true [35,47,62] [] 0 0 (by decide)),Z2637,Z2637⟩,⟨Z3635,(R (zp false [18,23,27] [] 0 0 (by decide)) u83 83),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z323,(R u81 (zp true [7,11] [16] 1 0 (by decide)) 81),(zp false [23,29,33] [] 0 0 (by decide)),Z323⟩,⟨Z1316,(zp true [11,14,47] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2002,(zp true [21,37,59] [] 0 0 (by decide)),Z2002,Z2002⟩,⟨bk43.2.2.2.2.1.2,(zp false [29,63] [46] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z612 u80 80),(R u81 (zp true [21,59] [16] 1 0 (by decide)) 81),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1458,(zp true [11,31,41] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨Z2178,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u90 90),Z2178,Z2178⟩,⟨Z3260,(R (zp false [6,20,29] [] 0 0 (by decide)) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z994,(R u81 (zp true [41,62] [16] 1 0 (by decide)) 81),Z994,Z994⟩,⟨Z1606,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1606,Z1606⟩,⟨bk109.1.2.1.2.2.1,(zp true [26,59,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3496,(R (R (zp false [17,20,57] [] 0 0 (by decide)) u82 82) u85 85),Z3496,Z3496⟩⟩,⟨⟨Z1173,(zp true [7,22,62] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨bk43.1.1.2.2.1.2,(zp true [19,31,35] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R Z2680 u114 114),(zp true [41,47,62] [] 0 0 (by decide)),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3684,(R (zp false [18,29,30] [] 0 0 (by decide)) u83 83),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z363,(R u81 (zp true [7,62] [16] 1 0 (by decide)) 81),(R (zp false [24,27,53] [] 0 0 (by decide)) u89 89),Z363⟩,⟨Z1360,(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),Z1360,Z1360⟩,⟨Z2044,(zp true [21,59,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z3078,(R (zp false [3,18,29] [] 0 0 (by decide)) u83 83),Z3078,Z3078⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R (R u81 (zp true [25,31] [16] 1 0 (by decide)) 81) u90 90),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R (R Z1513 u85 85) u89 89),(zp true [11,38,47] [] 0 0 (by decide)),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3299,(R (R (zp false [9,17,24] [] 0 0 (by decide)) u82 82) u89 89),Z3299,Z3299⟩⟩,⟨⟨Z1034,(zp true [7,11,41] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1622,(zp true [14,28,59] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨Z2435,(zp true [28,47,62] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3545,(R (R (zp false [17,24,39] [] 0 0 (by decide)) u82 82) u89 89),Z3545,Z3545⟩⟩,⟨⟨Z1209,(zp true [7,28,35] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z1863,(zp true [19,38,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2807,(R (zp false [9,24] [40] 1 0 (by decide)) u89 89),Z2807,Z2807⟩,⟨Z3756,(R (zp false [20,23,51] [] 0 0 (by decide)) u85 85),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 47 4 (by decide)),(R (R (zp false [20,24,27] [] 0 0 (by decide)) u85 85) u89 89),bk1.1.1.1.1.2.2⟩,⟨Z1222,(zp true [7,28,59] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z1870,(zp true [19,47,59] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2821,(R (R (zp false [17,20] [40] 1 0 (by decide)) u82 82) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R Z376 u6 6),(R u81 (zp true [11,26] [16] 1 0 (by decide)) 81),(R (zp false [24,29,53] [] 0 0 (by decide)) u89 89),(R Z376 u6 6)⟩,⟨Z1375,(zp true [11,21,38] [] 0 0 (by decide)),Z1375,Z1375⟩,⟨Z2050,(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),Z2050,Z2050⟩,⟨Z3091,(R (R (zp false [3,20,24] [] 0 0 (by decide)) u85 85) u89 89),Z3091,Z3091⟩⟩,⟨⟨Z764,(R (R u81 (zp true [25,47] [16] 1 0 (by decide)) 81) u90 90),Z764,Z764⟩,⟨(R (R Z1518 u85 85) u89 89),(zp true [11,41,62] [] 0 0 (by decide)),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u126 Z3304 126),(R (zp false [9,17,53] [] 0 0 (by decide)) u82 82),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(zp true [7,14,19] [] 0 0 (by decide)),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u16 Z1628 16),(zp true [14,31,41] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (zp true [31,35,55] [] 0 0 (by decide)) u56 56),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3559,(R (zp false [17,27,29] [] 0 0 (by decide)) u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z160,(zb 53 5 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u85 85),Z160⟩,⟨Z1242,(zp true [7,37,47] [] 0 0 (by decide)),Z1242,Z1242⟩,⟨Z1890,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1890,Z1890⟩,⟨Z2875,(R (R (zp false [20,24] [40] 1 0 (by decide)) u85 85) u89 89),Z2875,Z2875⟩⟩,⟨⟨Z469,(R u81 (zp true [14,35] [16] 1 0 (by decide)) 81),(zp false [27,29,63] [] 0 0 (by decide)),Z469⟩,⟨Z1416,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1416,Z1416⟩,⟨Z2081,(zp true [22,28,62] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨(R u126 Z3185 126),(zp false [3,29,33] [] 0 0 (by decide)),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u16 Z797 16),(R u81 (zp true [28,37] [16] 1 0 (by decide)) 81),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1573,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1573,Z1573⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u90 90),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3337,(R (zp false [9,24,63] [] 0 0 (by decide)) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z1106,(zp true [7,19,28] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1656,(zp true [14,41,62] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk49.1.2.2.1.2.1,(zp true [31,47,59] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3594,(R (zp false [17,39,51] [] 0 0 (by decide)) u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(m.conC 0 (by decide)),(R (zp false [23,24,51] [] 0 0 (by decide)) u89 89),(R Z192 u67 67)⟩,⟨(R Z1276 u17 17),(zp true [11,14,19] [] 0 0 (by decide)),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1970,(zp true [21,35,37] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨Z2892,(zp false [23,51] [40] 1 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u81 (zp true [21,22] [16] 1 0 (by decide)) 81),(zp false [29,51,53] [] 0 0 (by decide)),(R (R Z559 u67 67) u73 73)⟩,⟨Z1432,(zp true [11,28,35] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨Z2098,(zp true [22,41,47] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨Z3220,(R (zp false [6,9,24] [] 0 0 (by decide)) u89 89),Z3220,Z3220⟩⟩,⟨⟨Z944,(R u81 (zp true [35,47] [16] 1 0 (by decide)) 81),Z944,Z944⟩,⟨Z1589,(zp true [14,22,47] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk45.1.2.2.2.1,(zp true [26,31,62] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3463,(R (R (zp false [17,18,51] [] 0 0 (by decide)) u82 82) u83 83),Z3463,Z3463⟩⟩,⟨⟨Z1159,(R (zp true [7,21,55] [] 0 0 (by decide)) u56 56),Z1159,Z1159⟩,⟨Z1754,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1754,Z1754⟩,⟨Z2652,(R (zp true [37,47,55] [] 0 0 (by decide)) u56 56),Z2652,Z2652⟩,⟨Z3652,(R (R (zp false [18,24,27] [] 0 0 (by decide)) u83 83) u89 89),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R u81 (zp true [7,22] [16] 1 0 (by decide)) 81),(zp false [23,29,57] [] 0 0 (by decide)),(R (R Z347 u67 67) u69 69)⟩,⟨Z1321,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z1321,Z1321⟩,⟨Z2020,(zp true [21,38,59] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨bk107.2.2.2.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z617 u80 80),(R u81 (zp true [22,31] [16] 1 0 (by decide)) 81),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1463 u90 90),(zp true [11,35,37] [] 0 0 (by decide)),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R Z2203 u110 110),(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3270,(R (zp false [6,24,30] [] 0 0 (by decide)) u89 89),Z3270,Z3270⟩⟩,⟨⟨Z999,(R u81 (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) 81),Z999,Z999⟩,⟨Z1611,(zp true [14,26,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk45.2.2.1.1.2.1,(zp true [28,31,62] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3506,(R (zp false [17,23,30] [] 0 0 (by decide)) u82 82),Z3506,Z3506⟩⟩,⟨⟨Z1194,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z1194,Z1194⟩,⟨Z1837,(R (zp true [19,31,55] [] 0 0 (by decide)) u56 56),Z1837,Z1837⟩,⟨Z2734,(zp true [47,59,62] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3712,(R (zp false [18,29,54] [] 0 0 (by decide)) u83 83),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 48 2 (by decide)),(R (R (zp false [20,24,51] [] 0 0 (by decide)) u85 85) u89 89),bk1.1.2.1.1.2.2⟩,⟨Z1228,(zp true [7,31,38] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨Z1877,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1877,Z1877⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (zp false [17,24] [40] 1 0 (by decide)) u82 82) u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z385,(R u81 (zp true [11,38] [16] 1 0 (by decide)) 81),(R (zp false [24,30,51] [] 0 0 (by decide)) u89 89),Z385⟩,⟨Z1385,(zp true [11,21,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2056,(R (zp true [22,25,59] [] 0 0 (by decide)) u90 90),Z2056,Z2056⟩,⟨Z3096,(R (zp false [3,23,24] [] 0 0 (by decide)) u89 89),Z3096,Z3096⟩⟩,⟨⟨(R Z774 u80 80),(R (R u81 (zp true [25,62] [16] 1 0 (by decide)) 81) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1524,(R (zp true [11,55,59] [] 0 0 (by decide)) u56 56),Z1524,Z1524⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u90 90),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3308,(R (zp false [9,20,23] [] 0 0 (by decide)) u85 85),Z3308,Z3308⟩⟩,⟨⟨Z1051,(zp true [7,14,26] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨(R u16 Z1633 16),(zp true [14,31,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [31,37,55] [] 0 0 (by decide)) u56 56),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3569,(R (zp false [17,27,53] [] 0 0 (by decide)) u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z164,(m.conC 3 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u85 85),Z164⟩,⟨Z1246,(zp true [7,38,47] [] 0 0 (by decide)),Z1246,Z1246⟩,⟨bk45.1.2.1.1.1,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u90 90),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2879,(R (zp false [20,30] [40] 1 0 (by decide)) u85 85),Z2879,Z2879⟩⟩,⟨⟨(R Z485 u14 14),(R u81 (zp true [14,59] [16] 1 0 (by decide)) 81),(zp false [29,30,51] [] 0 0 (by decide)),(R Z485 u14 14)⟩,⟨Z1420,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1420,Z1420⟩,⟨Z2085,(R (zp true [22,31,55] [] 0 0 (by decide)) u56 56),Z2085,Z2085⟩,⟨(R u126 Z3191 126),(zp false [3,29,54] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R u81 (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) 81),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1577,(zp true [14,21,37] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3359,(zp false [9,27,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R u70 Z1135 70),(zp true [7,19,41] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1666,(R (zp true [14,55,59] [] 0 0 (by decide)) u56 56),Z1666,Z1666⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3614,(R (zp false [17,57,63] [] 0 0 (by decide)) u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),(m.conC 6 (by decide)),(zp false [23,27,29] [] 0 0 (by decide)),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1309,(zp true [11,14,26] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u70 Z1979 70),(R (zp true [21,35,55] [] 0 0 (by decide)) u56 56),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2960,(R (zp false [24,39] [40] 1 0 (by decide)) u89 89),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z582 16),(R u81 (zp true [21,31] [16] 1 0 (by decide)) 81),(zp false [29,53,63] [] 0 0 (by decide)),(R u16 Z582 16)⟩,⟨Z1445,(zp true [11,28,47] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨Z2102,(zp true [22,47,59] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨Z3236,(R (zp false [6,17,29] [] 0 0 (by decide)) u82 82),Z3236,Z3236⟩⟩,⟨⟨(R Z960 u17 17),(R u81 (R (zp true [37,55] [16] 1 0 (by decide)) u56 56) 81),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1599,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1599,Z1599⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [26,37,55] [] 0 0 (by decide)) u56 56),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3471,(R (R (R (zp false [17,20,24] [] 0 0 (by decide)) u82 82) u85 85) u89 89),Z3471,Z3471⟩⟩,⟨⟨Z1163,(zp true [7,22,26] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R (R Z1778 u97 97) u114 114),(zp true [19,26,28] [] 0 0 (by decide)),(R (R Z1778 u97 97) u114 114),(R (R Z1778 u97 97) u114 114)⟩,⟨Z2672,(R (zp true [37,55,62] [] 0 0 (by decide)) u56 56),Z2672,Z2672⟩,⟨Z3671,(R (R (zp false [18,24,51] [] 0 0 (by decide)) u83 83) u89 89),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R u81 (zp true [7,31] [16] 1 0 (by decide)) 81),(zp false [23,33,63] [] 0 0 (by decide)),(R (R Z352 u67 67) u69 69)⟩,⟨Z1325,(zp true [11,19,38] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2026,(zp true [21,41,59] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z3063,(R (zp false [3,17,29] [] 0 0 (by decide)) u82 82),Z3063,Z3063⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R u81 (zp true [22,41] [16] 1 0 (by decide)) 81),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1468,(R (zp true [11,35,55] [] 0 0 (by decide)) u56 56),Z1468,Z1468⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 Z3291 126),(zp false [6,29,39] [] 0 0 (by decide)),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z1003,(zp true [7,11,21] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1615,(zp true [14,28,31] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [28,37,55] [] 0 0 (by decide)) u56 56),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3522,(R (zp false [17,23,53] [] 0 0 (by decide)) u82 82),Z3522,Z3522⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1849,(zp true [19,35,38] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R Z2759 u62 62),(zp false [3,39] [40] 1 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩,⟨Z3718,(R (zp false [18,51,63] [] 0 0 (by decide)) u83 83),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 1 (by decide)),(R (R (zp false [20,24,63] [] 0 0 (by decide)) u85 85) u89 89),bk1.1.2.1.1.2.1⟩,⟨Z1233,(zp true [7,31,59] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨Z1882,(zp true [21,22,37] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R (R Z2839 u115 115) u117 117),(R (zp false [17,63] [46] 0 1 (by decide)) u82 82),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u70 Z392 70),(R u81 (zp true [11,62] [16] 1 0 (by decide)) 81),(R (zp false [24,33,63] [] 0 0 (by decide)) u89 89),(R u70 Z392 70)⟩,⟨(R (R Z1407 u83 83) u89 89),(zp true [11,22,28] [] 0 0 (by decide)),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2064,(zp true [22,26,47] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z3101,(zp false [3,23,53] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨(R u16 Z783 16),(R u81 (zp true [26,38] [16] 1 0 (by decide)) 81),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u126 Z1549 126),(zp true [14,19,28] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2241 107),(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3320,(R (zp false [9,23,24] [] 0 0 (by decide)) u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z1068 u17 17),(zp true [7,14,37] [] 0 0 (by decide)),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨(R u16 Z1641 16),(zp true [14,35,62] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.1.2.1.2.2,(zp true [31,38,47] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3575,(R (zp false [17,29,33] [] 0 0 (by decide)) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z184,(m.conC 2 (by decide)),(R (zp false [20,39,63] [] 0 0 (by decide)) u85 85),Z184⟩,⟨Z1250,(R (zp true [7,41,55] [] 0 0 (by decide)) u56 56),Z1250,Z1250⟩,⟨Z1944,(zp true [21,26,47] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2883,(R (zp false [20,53] [40] 1 0 (by decide)) u85 85),Z2883,Z2883⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R u81 (zp true [19,25] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,33,39] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1424,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1424,Z1424⟩,⟨Z2090,(R (zp true [22,35,55] [] 0 0 (by decide)) u56 56),Z2090,Z2090⟩,⟨(R u126 Z3199 126),(zp false [3,33,51] [] 0 0 (by decide)),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z897,(R u81 (zp true [31,37] [16] 1 0 (by decide)) 81),Z897,Z897⟩,⟨Z1581,(R (zp true [14,21,55] [] 0 0 (by decide)) u56 56),Z1581,Z1581⟩,⟨bk107.2.1.2.2.2.1,(zp true [26,28,59] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3418,(zp false [9,29,63] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z1148,(zp true [7,21,22] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R Z1674 u80 80),(zp true [19,22,28] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk49.2.1.1.2.2.1,(R (zp true [35,41,55] [] 0 0 (by decide)) u56 56),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3619,(R (R (zp false [18,20,29] [] 0 0 (by decide)) u83 83) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z309,(zb 62 4 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),Z309⟩,⟨Z1313,(zp true [11,14,37] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R Z1990 u110 110),(zp true [21,37,41] [] 0 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2984 126),(zp false [29,54] [40] 1 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z605,(R u81 (zp true [21,41] [16] 1 0 (by decide)) 81),Z605,Z605⟩,⟨Z1449,(zp true [11,31,35] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨Z2175,(zp true [22,59,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3252,(R (zp false [6,18,29] [] 0 0 (by decide)) u83 83),Z3252,Z3252⟩⟩,⟨⟨Z991,(R u81 (zp true [38,59] [16] 1 0 (by decide)) 81),Z991,Z991⟩,⟨Z1603,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1603,Z1603⟩,⟨bk109.2.1.1.1.2,(zp true [26,47,59] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3491,(R (R (zp false [17,20,51] [] 0 0 (by decide)) u82 82) u85 85),Z3491,Z3491⟩⟩,⟨⟨Z1167,(zp true [7,22,47] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),(zp true [19,28,41] [] 0 0 (by decide)),(R (R (R Z1782 u66 66) u97 97) u114 114),(R (R (R Z1782 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (zp true [38,55,62] [] 0 0 (by decide)) u56 56),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3680,(R (zp false [18,27,30] [] 0 0 (by decide)) u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z360,(R u81 (zp true [7,47] [16] 1 0 (by decide)) 81),(R (zp false [24,27,29] [] 0 0 (by decide)) u89 89),Z360⟩,⟨Z1330,(zp true [11,19,59] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2038,(zp true [21,47,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z3075,(R (zp false [3,18,23] [] 0 0 (by decide)) u83 83),Z3075,Z3075⟩⟩,⟨⟨(R u78 Z703 78),(R u81 (zp true [22,62] [16] 1 0 (by decide)) 81),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1488,(R (zp true [11,37,55] [] 0 0 (by decide)) u56 56),Z1488,Z1488⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u90 90),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3295,(zp false [6,29,63] [] 0 0 (by decide)),Z3295,Z3295⟩⟩,⟨⟨Z1008,(zp true [7,11,35] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1619,(zp true [14,28,41] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [28,41,55] [] 0 0 (by decide)) u56 56),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3539,(R (R (zp false [17,24,27] [] 0 0 (by decide)) u82 82) u89 89),Z3539,Z3539⟩⟩,⟨⟨Z1204,(zp true [7,26,59] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1858,(zp true [19,37,47] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u126 Z2780 126),(R (zp false [9,17] [40] 1 0 (by decide)) u82 82),(R u126 Z2780 126),(R u126 Z2780 126)⟩,⟨Z3724,(R (zp false [20,23,30] [] 0 0 (by decide)) u85 85),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.2.2.1,(zb 51 5 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u85 85),bk1.2.1.1.2.2.1⟩,⟨Z1237,(zp true [7,35,47] [] 0 0 (by decide)),Z1237,Z1237⟩,⟨Z1886,(R (zp true [21,22,55] [] 0 0 (by decide)) u56 56),Z1886,Z1886⟩,⟨Z2870,(R (zp false [18,29] [46] 0 1 (by decide)) u83 83),Z2870,Z2870⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R u81 (zp true [14,25] [16] 1 0 (by decide)) 81) u90 90),(zp false [27,29,30] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R (R Z1412 u83 83) u89 89),(R (zp true [11,22,55] [] 0 0 (by decide)) u56 56),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2077,(zp true [22,28,41] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨bk45.2.2.2.2.1.2,(zp false [3,27,29] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z787 16),(R u81 (zp true [26,59] [16] 1 0 (by decide)) 81),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u126 Z1560 126),(R (zp true [14,19,55] [] 0 0 (by decide)) u56 56),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3326,(R (zp false [9,24,29] [] 0 0 (by decide)) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z1099,(R (zp true [7,14,55] [] 0 0 (by decide)) u56 56),Z1099,Z1099⟩,⟨Z1647,(R (zp true [14,38,55] [] 0 0 (by decide)) u56 56),Z1647,Z1647⟩,⟨bk49.1.2.2.1.1,(R (zp true [31,41,55] [] 0 0 (by decide)) u56 56),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3585,(R (zp false [17,29,54] [] 0 0 (by decide)) u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(m.conC 8 (by decide)),(R (zp false [20,57,63] [] 0 0 (by decide)) u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨Z1255,(zp true [7,47,62] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R Z1966 u6 6),(zp true [21,28,38] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2887,(R (zp false [23,24] [40] 1 0 (by decide)) u89 89),Z2887,Z2887⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R u81 (zp true [19,47] [16] 1 0 (by decide)) 81),(zp false [29,39,51] [] 0 0 (by decide)),bk43.1.1.1.2.2.2⟩,⟨Z1428,(R (zp true [11,26,55] [] 0 0 (by decide)) u56 56),Z1428,Z1428⟩,⟨Z2094,(zp true [22,37,62] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨(R u126 (R Z3208 u110 110) 126),(zp false [3,39,54] [] 0 0 (by decide)),(R u126 (R Z3208 u110 110) 126),(R u126 (R Z3208 u110 110) 126)⟩⟩,⟨⟨(R Z906 u17 17),(R u81 (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) 81),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1585,(zp true [14,22,26] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk107.2.1.1.2.2.1,(zp true [26,31,41] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3437,(R (R (R (zp false [17,18,24] [] 0 0 (by decide)) u82 82) u83 83) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1153,(zp true [7,21,35] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,22,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2648,(R (zp true [35,55,59] [] 0 0 (by decide)) u56 56),Z2648,Z2648⟩,⟨Z3639,(R (zp false [18,23,29] [] 0 0 (by decide)) u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z334,(R u81 (zp true [7,14] [16] 1 0 (by decide)) 81),(zp false [23,29,39] [] 0 0 (by decide)),Z334⟩,⟨Z1317,(R (zp true [11,14,55] [] 0 0 (by decide)) u56 56),Z1317,Z1317⟩,⟨Z2003,(zp true [21,37,62] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨bk43.2.2.2.1.2.1,(zp false [29,63] [46] 0 1 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z613 u80 80),(R u81 (zp true [21,62] [16] 1 0 (by decide)) 81),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1459,(zp true [11,31,47] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨Z2179,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z2179,Z2179⟩,⟨Z3261,(R (zp false [6,20,30] [] 0 0 (by decide)) u85 85),Z3261,Z3261⟩⟩,⟨⟨Z995,(R u81 (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) 81),Z995,Z995⟩,⟨Z1607,(zp true [14,26,28] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk109.1.2.1.2.1,(zp true [28,31,37] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3498,(R (R (zp false [17,20,63] [] 0 0 (by decide)) u82 82) u85 85),Z3498,Z3498⟩⟩,⟨⟨Z1174,(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),Z1174,Z1174⟩,⟨bk43.1.1.2.2.1.1,(zp true [19,31,37] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.2.2.1.1.2.2,(R (zp true [41,55,59] [] 0 0 (by decide)) u56 56),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3686,(R (zp false [18,29,33] [] 0 0 (by decide)) u83 83),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u16 Z370 16),(R u81 (zp true [11,14] [16] 1 0 (by decide)) 81),(R (zp false [24,27,57] [] 0 0 (by decide)) u89 89),(R u16 Z370 16)⟩,⟨Z1362,(zp true [11,21,26] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2046,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z2046,Z2046⟩,⟨Z3080,(R (zp false [3,18,39] [] 0 0 (by decide)) u83 83),Z3080,Z3080⟩⟩,⟨⟨Z724,(R (R u81 (zp true [25,35] [16] 1 0 (by decide)) 81) u90 90),Z724,Z724⟩,⟨(R (R Z1514 u85 85) u89 89),(R (zp true [11,38,55] [] 0 0 (by decide)) u56 56),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3300,(R (zp false [9,17,27] [] 0 0 (by decide)) u82 82),Z3300,Z3300⟩⟩,⟨⟨Z1035,(zp true [7,11,47] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1623,(zp true [14,28,62] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨(R u16 Z2455 16),(R (zp true [28,55,59] [] 0 0 (by decide)) u56 56),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3546,(R (R (zp false [17,24,51] [] 0 0 (by decide)) u82 82) u89 89),Z3546,Z3546⟩⟩,⟨⟨Z1212,(zp true [7,28,37] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z1864,(R (zp true [19,38,55] [] 0 0 (by decide)) u56 56),Z1864,Z1864⟩,⟨(R Z2809 u56 56),(R (zp false [9,24] [46] 0 0 (by decide)) u89 89),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3758,(R (zp false [20,23,53] [] 0 0 (by decide)) u85 85),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 10 (by decide)),(R (R (zp false [20,24,29] [] 0 0 (by decide)) u85 85) u89 89),bk1.1.1.2.1.2.1⟩,⟨(R Z1224 u56 56),(zp true [7,28,62] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1873,(zp true [19,47,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2822,(R (R (zp false [17,20] [46] 0 1 (by decide)) u82 82) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R u70 Z380 70),(R u81 (zp true [11,28] [16] 1 0 (by decide)) 81),(R (zp false [24,29,54] [] 0 0 (by decide)) u89 89),(R u70 Z380 70)⟩,⟨Z1381,(zp true [11,21,41] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2051,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z2051,Z2051⟩,⟨Z3092,(R (zp false [3,20,29] [] 0 0 (by decide)) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z767,(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),Z767,Z767⟩,⟨Z1519,(R (zp true [11,47,55] [] 0 0 (by decide)) u56 56),Z1519,Z1519⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u126 Z3305 126),(R (zp false [9,17,57] [] 0 0 (by decide)) u82 82),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z1041 u82 82),(zp true [7,14,21] [] 0 0 (by decide)),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1630,(zp true [14,31,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R (R Z2484 u80 80) u110 110),(zp true [31,35,59] [] 0 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3563,(R (zp false [17,27,30] [] 0 0 (by decide)) u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z161,(zb 54 0 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u85 85),Z161⟩,⟨Z1243,(R (zp true [7,37,55] [] 0 0 (by decide)) u56 56),Z1243,Z1243⟩,⟨bk45.1.1.2.2.1,(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2876,(R (zp false [20,27] [40] 1 0 (by decide)) u85 85),Z2876,Z2876⟩⟩,⟨⟨Z474,(R u81 (zp true [14,41] [16] 1 0 (by decide)) 81),(zp false [27,33,63] [] 0 0 (by decide)),Z474⟩,⟨Z1417,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1417,Z1417⟩,⟨Z2082,(zp true [22,31,35] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u126 Z3186 126),(zp false [3,29,39] [] 0 0 (by decide)),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R u81 (zp true [28,38] [16] 1 0 (by decide)) 81),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1574,(zp true [14,21,26] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3339,(zp false [9,27,29] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z1108,(zp true [7,19,31] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1658,(R (zp true [14,47,55] [] 0 0 (by decide)) u56 56),Z1658,Z1658⟩,⟨bk49.1.2.2.2.2.2,(zp true [31,47,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3596,(R (zp false [17,51,63] [] 0 0 (by decide)) u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(m.conC 1 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u89 89),bk1.2.2.1.2.2.2⟩,⟨(R Z1278 u17 17),(zp true [11,14,21] [] 0 0 (by decide)),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u70 Z1973 70),(zp true [21,35,38] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk49.2.2.2.1.1,(zp false [23,57] [40] 1 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z565,(R (R u81 (zp true [21,25] [16] 1 0 (by decide)) 81) u90 90),(zp false [29,51,54] [] 0 0 (by decide)),Z565⟩,⟨Z1433,(zp true [11,28,37] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨Z2099,(R (zp true [22,41,55] [] 0 0 (by decide)) u56 56),Z2099,Z2099⟩,⟨Z3232,(R (R (zp false [6,17,18] [] 0 0 (by decide)) u82 82) u83 83),Z3232,Z3232⟩⟩,⟨⟨(R Z957 u17 17),(R u81 (R (zp true [35,55] [16] 1 0 (by decide)) u56 56) 81),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1590,(R (zp true [14,22,55] [] 0 0 (by decide)) u56 56),Z1590,Z1590⟩,⟨bk45.2.1.1.1.1,(zp true [26,35,47] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3464,(R (R (zp false [17,18,53] [] 0 0 (by decide)) u82 82) u83 83),Z3464,Z3464⟩⟩,⟨⟨Z1160,(zp true [7,21,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1755,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z1755,Z1755⟩,⟨(R Z2653 u56 56),(zp true [37,47,59] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3653,(R (R (zp false [18,24,29] [] 0 0 (by decide)) u83 83) u89 89),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R u81 (zp true [7,25] [16] 1 0 (by decide)) 81) u90 90),(zp false [23,29,63] [] 0 0 (by decide)),(R (R Z348 u67 67) u69 69)⟩,⟨Z1322,(zp true [11,19,28] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2021,(zp true [21,38,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (zp false [3,17,18] [] 0 0 (by decide)) u82 82) u83 83),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z618,(R u81 (zp true [22,35] [16] 1 0 (by decide)) 81),Z618,Z618⟩,⟨(R Z1465 u90 90),(zp true [11,35,38] [] 0 0 (by decide)),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R Z2204 u110 110),(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u90 90),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3271,(zp false [6,27,29] [] 0 0 (by decide)),Z3271,Z3271⟩⟩,⟨⟨Z1000,(R u81 (zp true [59,62] [16] 1 0 (by decide)) 81),Z1000,Z1000⟩,⟨Z1612,(R (zp true [14,26,55] [] 0 0 (by decide)) u56 56),Z1612,Z1612⟩,⟨bk45.2.2.1.1.1,(zp true [28,35,47] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3517,(R (zp false [17,23,33] [] 0 0 (by decide)) u82 82),Z3517,Z3517⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1840,(zp true [19,31,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R (R Z2755 u56 56) u62 62),(R (zp true [55,59,62] [] 0 0 (by decide)) u56 56),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,⟨Z3713,(R (zp false [18,29,63] [] 0 0 (by decide)) u83 83),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 48 4 (by decide)),(R (R (zp false [20,24,53] [] 0 0 (by decide)) u85 85) u89 89),bk1.1.2.1.2.1.1⟩,⟨Z1229,(zp true [7,31,41] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z1878,(zp true [21,22,26] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R (R Z2835 u115 115) u117 117),(R (zp false [17,29] [40] 1 0 (by decide)) u82 82),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z386,(R u81 (zp true [11,47] [16] 1 0 (by decide)) 81),(R (zp false [24,30,53] [] 0 0 (by decide)) u89 89),Z386⟩,⟨Z1386,(zp true [11,21,62] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨Z2058,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z2058,Z2058⟩,⟨Z3098,(zp false [3,23,29] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨(R Z775 u80 80),(R u81 (zp true [26,28] [16] 1 0 (by decide)) 81),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1530,(R (zp true [11,55,62] [] 0 0 (by decide)) u56 56),Z1530,Z1530⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3309,(R (R (zp false [9,20,24] [] 0 0 (by decide)) u85 85) u89 89),Z3309,Z3309⟩⟩,⟨⟨(R Z1063 u17 17),(zp true [7,14,28] [] 0 0 (by decide)),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u16 Z1635 16),(zp true [14,35,41] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk49.1.1.1.2.1,(zp true [31,37,59] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3570,(R (zp false [17,27,57] [] 0 0 (by decide)) u82 82),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z165,(zb 54 5 (by decide)),(R (zp false [20,33,57] [] 0 0 (by decide)) u85 85),Z165⟩,⟨Z1247,(R (zp true [7,38,55] [] 0 0 (by decide)) u56 56),Z1247,Z1247⟩,⟨bk109.1.1.2.1.1,(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2880,(R (zp false [20,33] [40] 1 0 (by decide)) u85 85),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z498 78),(R u81 (zp true [14,62] [16] 1 0 (by decide)) 81),(zp false [29,30,53] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1421,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1421,Z1421⟩,⟨Z2086,(zp true [22,31,59] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R u126 Z3193 126),(zp false [3,29,63] [] 0 0 (by decide)),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z894,(R u81 (zp true [28,59] [16] 1 0 (by decide)) 81),Z894,Z894⟩,⟨Z1578,(zp true [14,21,38] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3390,(zp false [9,27,63] [] 0 0 (by decide)),Z3390,Z3390⟩⟩,⟨⟨Z1136,(zp true [7,19,47] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨Z1669,(R (zp true [14,55,62] [] 0 0 (by decide)) u56 56),Z1669,Z1669⟩,⟨bk49.2.1.2.1.1,(zp true [35,38,47] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3615,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u83 83) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),(zb 62 1 (by decide)),(zp false [23,27,30] [] 0 0 (by decide)),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1310,(zp true [11,14,28] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R u70 Z1982 70),(zp true [21,35,59] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2962,(R (zp false [24,63] [40] 0 0 (by decide)) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z589,(R u81 (zp true [21,35] [16] 1 0 (by decide)) 81),(zp false [29,54,63] [] 0 0 (by decide)),Z589⟩,⟨Z1446,(R (zp true [11,28,55] [] 0 0 (by decide)) u56 56),Z1446,Z1446⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [22,47,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3237,(R (zp false [6,17,30] [] 0 0 (by decide)) u82 82),Z3237,Z3237⟩⟩,⟨⟨(R Z962 u17 17),(R u81 (zp true [37,62] [16] 1 0 (by decide)) 81),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1600,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1600,Z1600⟩,⟨bk45.2.1.1.2.2.2,(zp true [26,41,47] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3473,(R (R (zp false [17,20,27] [] 0 0 (by decide)) u82 82) u85 85),Z3473,Z3473⟩⟩,⟨⟨Z1164,(zp true [7,22,28] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R (R Z1779 u66 66) u97 97),(zp true [19,26,35] [] 0 0 (by decide)),(R (R Z1779 u66 66) u97 97),(R (R Z1779 u66 66) u97 97)⟩,⟨Z2673,(R (zp true [38,41,55] [] 0 0 (by decide)) u56 56),Z2673,Z2673⟩,⟨Z3672,(R (R (zp false [18,24,53] [] 0 0 (by decide)) u83 83) u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z353,(R u81 (zp true [7,37] [16] 1 0 (by decide)) 81),(zp false [23,51,63] [] 0 0 (by decide)),Z353⟩,⟨Z1326,(zp true [11,19,41] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2029,(zp true [21,41,62] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z3070,(R (zp false [3,17,39] [] 0 0 (by decide)) u82 82),Z3070,Z3070⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R u81 (zp true [22,47] [16] 1 0 (by decide)) 81),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(zp true [11,35,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.1.1.1,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u126 Z3292 126),(zp false [6,29,51] [] 0 0 (by decide)),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z1004,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),Z1004,Z1004⟩,⟨Z1616,(zp true [14,28,35] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [28,37,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3525,(R (zp false [17,23,54] [] 0 0 (by decide)) u82 82),Z3525,Z3525⟩⟩,⟨⟨Z1201,(zp true [7,26,28] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1850,(zp true [19,35,47] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [6,20] [40] 1 0 (by decide)) u85 85),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,⟨Z3719,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u85 85) u89 89),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.2.2,(zb 51 2 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u85 85),bk1.2.1.2.1.2.2⟩,⟨Z1234,(zp true [7,31,62] [] 0 0 (by decide)),Z1234,Z1234⟩,⟨Z1883,(zp true [21,22,38] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2867,(R (R (zp false [18,20] [40] 1 0 (by decide)) u83 83) u85 85),Z2867,Z2867⟩⟩,⟨⟨(R u70 Z395 70),(R u81 (zp true [14,19] [16] 1 0 (by decide)) 81),(R (zp false [24,39,57] [] 0 0 (by decide)) u89 89),(R u70 Z395 70)⟩,⟨(R (R Z1408 u83 83) u89 89),(zp true [11,22,35] [] 0 0 (by decide)),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2067,(zp true [22,26,59] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z3103,(zp false [3,23,63] [] 0 0 (by decide)),Z3103,Z3103⟩⟩,⟨⟨(R u16 Z784 16),(R u81 (zp true [26,41] [16] 1 0 (by decide)) 81),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u126 Z1554 126),(zp true [14,19,35] [] 0 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨Z2242,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u90 90),Z2242,Z2242⟩,⟨Z3321,(zp false [9,23,29] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z1095,(zp true [7,14,38] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u16 Z1642 16),(zp true [14,37,47] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.1.2.2.2.2,(R (zp true [31,38,55] [] 0 0 (by decide)) u56 56),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3577,(R (zp false [17,29,39] [] 0 0 (by decide)) u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z185,(zb 59 0 (by decide)),(R (zp false [20,53,57] [] 0 0 (by decide)) u85 85),Z185⟩,⟨Z1251,(zp true [7,41,62] [] 0 0 (by decide)),Z1251,Z1251⟩,⟨Z1955,(zp true [21,26,59] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2884,(R (zp false [20,54] [40] 1 0 (by decide)) u85 85),Z2884,Z2884⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R u81 (zp true [19,26] [16] 1 0 (by decide)) 81),(zp false [29,33,53] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1425,(zp true [11,26,28] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨Z2091,(zp true [22,35,62] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨(R u126 Z3202 126),(zp false [3,33,63] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z898,(R u81 (zp true [31,38] [16] 1 0 (by decide)) 81),Z898,Z898⟩,⟨Z1582,(zp true [14,21,59] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk107.2.1.2.2.2.2,(zp true [26,28,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3432,(zp false [9,57,63] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z1149,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),Z1149,Z1149⟩,⟨(R Z1675 u80 80),(zp true [19,22,31] [] 0 0 (by decide)),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨bk49.2.1.1.1.1,(R (zp true [35,47,55] [] 0 0 (by decide)) u56 56),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3620,(R (R (zp false [18,20,57] [] 0 0 (by decide)) u83 83) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z310,(zb 62 5 (by decide)),(zp false [23,27,63] [] 0 0 (by decide)),Z310⟩,⟨Z1314,(zp true [11,14,38] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z1996,(zp true [21,37,47] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R (R (R Z2996 u90 90) u114 114) u121 121),(zp false [29,63] [40] 0 0 (by decide)),(R (R (R Z2996 u90 90) u114 114) u121 121),(R (R (R Z2996 u90 90) u114 114) u121 121)⟩⟩,⟨⟨Z607,(R u81 (zp true [21,47] [16] 1 0 (by decide)) 81),Z607,Z607⟩,⟨Z1456,(zp true [11,31,37] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨Z2176,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z2176,Z2176⟩,⟨Z3255,(R (zp false [6,20,23] [] 0 0 (by decide)) u85 85),Z3255,Z3255⟩⟩,⟨⟨Z992,(R u81 (zp true [41,47] [16] 1 0 (by decide)) 81),Z992,Z992⟩,⟨Z1604,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z1604,Z1604⟩,⟨bk109.1.2.1.2.2.2,(zp true [26,47,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3493,(R (R (zp false [17,20,53] [] 0 0 (by decide)) u82 82) u85 85),Z3493,Z3493⟩⟩,⟨⟨Z1169,(R (zp true [7,22,55] [] 0 0 (by decide)) u56 56),Z1169,Z1169⟩,⟨Z1784,(zp true [19,28,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R (R Z2677 u114 114) u115 115),(R (zp true [41,47,55] [] 0 0 (by decide)) u56 56),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3682,(R (zp false [18,27,51] [] 0 0 (by decide)) u83 83),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u16 Z361 16),(R u81 (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) 81),(R (zp false [24,27,30] [] 0 0 (by decide)) u89 89),(R u16 Z361 16)⟩,⟨Z1331,(zp true [11,19,62] [] 0 0 (by decide)),Z1331,Z1331⟩,⟨Z2041,(R (zp true [21,55,59] [] 0 0 (by decide)) u56 56),Z2041,Z2041⟩,⟨Z3076,(R (R (zp false [3,18,24] [] 0 0 (by decide)) u83 83) u89 89),Z3076,Z3076⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R u81 (zp true [25,26] [16] 1 0 (by decide)) 81) u90 90),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1489,(zp true [11,37,59] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3297,(R (R (zp false [9,17,20] [] 0 0 (by decide)) u82 82) u85 85),Z3297,Z3297⟩⟩,⟨⟨Z1032,(zp true [7,11,37] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1620,(zp true [14,28,47] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp true [28,47,55] [] 0 0 (by decide)) u56 56),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3540,(R (R (zp false [17,24,29] [] 0 0 (by decide)) u82 82) u89 89),Z3540,Z3540⟩⟩,⟨⟨Z1206,(zp true [7,26,62] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1859,(R (zp true [19,37,55] [] 0 0 (by decide)) u56 56),Z1859,Z1859⟩,⟨(R (R Z2783 u114 114) u117 117),(R (zp false [9,20] [40] 1 0 (by decide)) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3735,(R (zp false [20,23,33] [] 0 0 (by decide)) u85 85),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(zb 53 0 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u85 85),Z141⟩,⟨Z1238,(R (zp true [7,35,55] [] 0 0 (by decide)) u56 56),Z1238,Z1238⟩,⟨Z1887,(zp true [21,22,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2871,(R (zp false [18,63] [46] 0 1 (by decide)) u83 83),Z2871,Z2871⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R u81 (zp true [14,26] [16] 1 0 (by decide)) 81),(zp false [27,29,51] [] 0 0 (by decide)),bk1.2.2.2.1.2.1⟩,⟨Z1413,(zp true [11,22,59] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2078,(zp true [22,28,47] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [3,27,39] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R u16 Z794 16),(R u81 (zp true [26,62] [16] 1 0 (by decide)) 81),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u126 (R u78 Z1561 78) 126),(zp true [14,19,59] [] 0 0 (by decide)),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨bk43.2.1.2.1.1,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u90 90),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3327,(R (zp false [9,24,30] [] 0 0 (by decide)) u89 89),Z3327,Z3327⟩⟩,⟨⟨Z1100,(zp true [7,14,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1652,(zp true [14,41,47] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨bk49.1.2.1.2.2.1,(zp true [31,41,59] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3589,(R (zp false [17,29,57] [] 0 0 (by decide)) u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(zb 59 3 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨Z1266,(R (zp true [7,55,59] [] 0 0 (by decide)) u56 56),Z1266,Z1266⟩,⟨(R Z1967 u6 6),(zp true [21,28,47] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2888,(zp false [23,29] [40] 1 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨bk107.1.1.1.1.1,(R u81 (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) 81),(zp false [29,39,53] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1429,(zp true [11,26,59] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨Z2095,(zp true [22,38,47] [] 0 0 (by decide)),Z2095,Z2095⟩,⟨(R u126 (R Z3209 u110 110) 126),(zp false [3,39,57] [] 0 0 (by decide)),(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨(R Z907 u17 17),(R (zp true [31,55] [32] 0 0 (by decide)) u56 56),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1586,(zp true [14,22,28] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk107.2.2.1.1.1,(zp true [26,31,47] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3439,(R (R (zp false [17,18,27] [] 0 0 (by decide)) u82 82) u83 83),Z3439,Z3439⟩⟩,⟨⟨Z1154,(zp true [7,21,37] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R Z2649 u56 56),(R (zp true [35,55,62] [] 0 0 (by decide)) u56 56),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3641,(R (zp false [18,23,39] [] 0 0 (by decide)) u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z335,(R u81 (zp true [7,19] [16] 1 0 (by decide)) 81),(zp false [23,29,51] [] 0 0 (by decide)),Z335⟩,⟨Z1318,(zp true [11,14,59] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2006,(zp true [21,38,41] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨bk43.2.2.2.2.2.1,(zp false [33,63] [40] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z614 u80 80),(R (R u81 (zp true [22,25] [16] 1 0 (by decide)) 81) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1460 u90 90),(R (zp true [11,31,55] [] 0 0 (by decide)) u56 56),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2197,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z2197,Z2197⟩,⟨Z3262,(R (zp false [6,20,63] [] 0 0 (by decide)) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z996,(R u81 (zp true [47,59] [16] 1 0 (by decide)) 81),Z996,Z996⟩,⟨Z1608,(zp true [14,26,31] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk109.1.2.1.1.2,(zp true [28,31,41] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3500,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u82 82) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z1182,(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),Z1182,Z1182⟩,⟨Z1807,(zp true [19,31,38] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk49.2.1.2.2.2.2,(R (zp true [41,55,62] [] 0 0 (by decide)) u56 56),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3694,(R (zp false [18,29,39] [] 0 0 (by decide)) u83 83),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u16 Z371 16),(R u81 (zp true [11,21] [16] 1 0 (by decide)) 81),(R (zp false [24,27,63] [] 0 0 (by decide)) u89 89),(R u16 Z371 16)⟩,⟨Z1365,(zp true [11,21,28] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2047,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z2047,Z2047⟩,⟨Z3082,(R (zp false [3,18,51] [] 0 0 (by decide)) u83 83),Z3082,Z3082⟩⟩,⟨⟨(R u16 Z729 16),(R (R u81 (zp true [25,37] [16] 1 0 (by decide)) 81) u90 90),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1515 u89 89),(zp true [11,41,47] [] 0 0 (by decide)),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u126 Z3301 126),(R (zp false [9,17,29] [] 0 0 (by decide)) u82 82),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (zp true [7,11,55] [] 0 0 (by decide)) u56 56),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1624,(zp true [14,31,35] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨Z2456,(R (zp true [28,55,62] [] 0 0 (by decide)) u56 56),Z2456,Z2456⟩,⟨Z3547,(R (R (zp false [17,24,53] [] 0 0 (by decide)) u82 82) u89 89),Z3547,Z3547⟩⟩,⟨⟨Z1213,(zp true [7,28,41] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z1866,(zp true [19,41,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R Z2810 u56 56),(zp false [9,57] [40] 1 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3759,(R (zp false [20,23,54] [] 0 0 (by decide)) u85 85),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
